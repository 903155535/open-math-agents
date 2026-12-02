import OMAStatements.S_mo_365760
import Mathlib.GroupTheory.CoprodI
import Mathlib.Tactic

-- Problem: Natural embeddings of free groups in general linear groups (MathOverflow 365760)
-- Upstream: formal-conjectures statements/mo-365760.lean:0 (declaration OMA.S_mo_365760.main)
-- Credit: @903155535 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Sanov's theorem: `A = [[1, 2], [0, 1]]` and `B = [[1, 0], [2, 1]]` generate a free group.
This is a classical result (I. N. Sanov, 1947), formalized here; it is not a new theorem.

Ping-pong (`FreeGroup.injective_lift_of_ping_pong`) with `SL(2, ℤ)` acting on itself by left
multiplication. (Acting on `ℤ²` does not fit this form of the lemma: the origin is fixed by `A` and
`B`, but a fixed point of a generator must lie in one of its two sets, and the four sets are
disjoint. A matrix of determinant `1` never has first column `(0, 0)`.)

For `M` with first column `(x, y)`, the first column of `A * M` is `(x + 2y, y)` and that of
`B * M` is `(x, y + 2x)`. With `t = x / y`, `A` acts as `t ↦ t + 2` and `B` as `1/t ↦ 1/t + 2`.
The four sets are the half-open arcs `[1, ∞]`, `(-∞, -1)`, `[0, 1)`, `[-1, 0)` of the projective
line, written without division:

* `XA = {y² ≤ x y}`, `YA = {x y < -y²}`,
* `XB = {x = 0 ∨ x² < x y}`, `YB = {x ≠ 0 ∧ x y ≤ -x²}`.
-/

namespace Proof_S_mo_365760

open OMA.S_mo_365760
open scoped Pointwise

private abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ

private theorem val_A : A.1 = !![1, 2; 0, 1] := rfl
private theorem val_B : B.1 = !![1, 0; 2, 1] := rfl
private theorem val_Ainv : (A⁻¹).1 = !![1, -2; 0, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, val_A, Matrix.adjugate_fin_two]
  simp
private theorem val_Binv : (B⁻¹).1 = !![1, 0; -2, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, val_B, Matrix.adjugate_fin_two]
  simp

private theorem col_A (M : SL2) :
    (A * M).1 0 0 = M.1 0 0 + 2 * M.1 1 0 ∧ (A * M).1 1 0 = M.1 1 0 := by
  have h : (A * M).1 = A.1 * M.1 := rfl
  rw [h, val_A]
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem col_B (M : SL2) :
    (B * M).1 0 0 = M.1 0 0 ∧ (B * M).1 1 0 = M.1 1 0 + 2 * M.1 0 0 := by
  have h : (B * M).1 = B.1 * M.1 := rfl
  rw [h, val_B]
  refine ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two], ?_⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private theorem col_Ainv (M : SL2) :
    (A⁻¹ * M).1 0 0 = M.1 0 0 - 2 * M.1 1 0 ∧ (A⁻¹ * M).1 1 0 = M.1 1 0 := by
  have h : (A⁻¹ * M).1 = (A⁻¹).1 * M.1 := rfl
  rw [h, val_Ainv]
  refine ⟨?_, by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private theorem col_Binv (M : SL2) :
    (B⁻¹ * M).1 0 0 = M.1 0 0 ∧ (B⁻¹ * M).1 1 0 = M.1 1 0 - 2 * M.1 0 0 := by
  have h : (B⁻¹ * M).1 = (B⁻¹).1 * M.1 := rfl
  rw [h, val_Binv]
  refine ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two], ?_⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- A matrix of determinant `1` does not have first column `(0, 0)`. -/
private theorem col_ne_zero (M : SL2) (h0 : M.1 0 0 = 0) (h1 : M.1 1 0 = 0) : False := by
  have h := M.2
  rw [Matrix.det_fin_two, h0, h1] at h
  simp at h

/-- With `t = x / y` for the first column `(x, y)`: the arc `1 ≤ t ≤ ∞`. -/
private def XA : Set SL2 := {M | M.1 1 0 ^ 2 ≤ M.1 0 0 * M.1 1 0}
/-- The arc `t < -1`. -/
private def YA : Set SL2 := {M | M.1 0 0 * M.1 1 0 < -(M.1 1 0 ^ 2)}
/-- The arc `0 ≤ t < 1`. -/
private def XB : Set SL2 := {M | M.1 0 0 = 0 ∨ M.1 0 0 ^ 2 < M.1 0 0 * M.1 1 0}
/-- The arc `-1 ≤ t < 0`. -/
private def YB : Set SL2 := {M | M.1 0 0 ≠ 0 ∧ M.1 0 0 * M.1 1 0 ≤ -(M.1 0 0 ^ 2)}

private theorem disj_XA_XB : Disjoint XA XB := by
  rw [Set.disjoint_left]
  intro M h1 h2
  simp only [XA, XB, Set.mem_ofPred_eq] at h1 h2
  rcases h2 with h2 | h2
  · rw [h2, zero_mul] at h1
    exact col_ne_zero M h2 (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _)))
  · nlinarith [sq_nonneg (M.1 0 0 - M.1 1 0)]

private theorem disj_YA_YB : Disjoint YA YB := by
  rw [Set.disjoint_left]
  intro M h1 h2
  simp only [YA, YB, Set.mem_ofPred_eq] at h1 h2
  nlinarith [sq_nonneg (M.1 0 0 + M.1 1 0), h2.2]

private theorem disj_XA_YA : Disjoint XA YA := by
  rw [Set.disjoint_left]
  intro M h1 h2
  simp only [XA, YA, Set.mem_ofPred_eq] at h1 h2
  nlinarith [sq_nonneg (M.1 1 0)]

private theorem disj_XA_YB : Disjoint XA YB := by
  rw [Set.disjoint_left]
  intro M h1 h2
  simp only [XA, YB, Set.mem_ofPred_eq] at h1 h2
  have hx : 0 < M.1 0 0 ^ 2 := by
    have := h2.1
    positivity
  nlinarith [sq_nonneg (M.1 1 0), h2.2]

private theorem disj_XB_YA : Disjoint XB YA := by
  rw [Set.disjoint_left]
  intro M h1 h2
  simp only [XB, YA, Set.mem_ofPred_eq] at h1 h2
  rcases h1 with h1 | h1
  · rw [h1, zero_mul] at h2
    nlinarith [sq_nonneg (M.1 1 0)]
  · nlinarith [sq_nonneg (M.1 1 0), sq_nonneg (M.1 0 0)]

private theorem disj_XB_YB : Disjoint XB YB := by
  rw [Set.disjoint_left]
  intro M h1 h2
  simp only [XB, YB, Set.mem_ofPred_eq] at h1 h2
  rcases h1 with h1 | h1
  · exact h2.1 h1
  · nlinarith [sq_nonneg (M.1 0 0), h2.2]

private theorem map_A : A • YAᶜ ⊆ XA := by
  rintro _ ⟨M, hM, rfl⟩
  simp only [YA, XA, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, smul_eq_mul] at hM ⊢
  obtain ⟨h1, h2⟩ := col_A M
  rw [h1, h2]
  nlinarith [sq_nonneg (M.1 1 0)]

private theorem map_Ainv : A⁻¹ • XAᶜ ⊆ YA := by
  rintro _ ⟨M, hM, rfl⟩
  simp only [YA, XA, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, smul_eq_mul] at hM ⊢
  obtain ⟨h1, h2⟩ := col_Ainv M
  rw [h1, h2]
  nlinarith [sq_nonneg (M.1 1 0)]

private theorem map_B : B • YBᶜ ⊆ XB := by
  rintro _ ⟨M, hM, rfl⟩
  simp only [YB, XB, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le, smul_eq_mul] at hM ⊢
  obtain ⟨h1, h2⟩ := col_B M
  rw [h1, h2]
  by_cases hx : M.1 0 0 = 0
  · exact Or.inl hx
  · right
    have := hM hx
    nlinarith [sq_nonneg (M.1 0 0)]

private theorem map_Binv : B⁻¹ • XBᶜ ⊆ YB := by
  rintro _ ⟨M, hM, rfl⟩
  simp only [YB, XB, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_lt, smul_eq_mul] at hM ⊢
  obtain ⟨h1, h2⟩ := col_Binv M
  rw [h1, h2]
  refine ⟨hM.1, ?_⟩
  nlinarith [sq_nonneg (M.1 0 0), hM.2]

end Proof_S_mo_365760

open Proof_S_mo_365760 OMA.S_mo_365760 in
open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_365760.main := by
  refine FreeGroup.injective_lift_of_ping_pong (α := Matrix.SpecialLinearGroup (Fin 2) ℤ)
    ![A, B] ![XA, XB] ![YA, YB] ?_ ?_ ?_ ?_ ?_ ?_
  · refine Fin.forall_fin_two.mpr ⟨⟨1, ?_⟩, ⟨⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩, ?_⟩⟩
    · show (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈ XA
      simp [XA]
    · exact Or.inl rfl
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disj_XA_XB
    · exact disj_XA_XB.symm
    · exact absurd rfl hij
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disj_YA_YB
    · exact disj_YA_YB.symm
    · exact absurd rfl hij
  · intro i j
    fin_cases i <;> fin_cases j
    · exact disj_XA_YA
    · exact disj_XA_YB
    · exact disj_XB_YA
    · exact disj_XB_YB
  · exact Fin.forall_fin_two.mpr ⟨map_A, map_B⟩
  · exact Fin.forall_fin_two.mpr ⟨map_Ainv, map_Binv⟩
