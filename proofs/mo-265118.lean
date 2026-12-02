import OMAStatements.S_mo_265118

-- Problem: Binary linear codes, juxtaposition and similarity
-- Upstream: formal-conjectures statements/mo-265118.lean:0 (declaration OMA.S_mo_265118.main)
-- Credit: @903155535 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Both directions are direct. The only fact about the field is that every element of `ZMod 2`
is `0` or `1`.

* (→) If the coordinatewise product over a nonempty `T` is `e_i`, then at coordinate `i` every
  factor is `1`, and at each `j ≠ i` some factor is `0`; that word separates `i` from `j`.
* (←) Fix `c₀` with `c₀ i = 1`. For each `j ≠ i` there is a word `e_j` with `e_j i = 1` and
  `e_j j = 0`: from `d` with `d i ≠ d j`, take `d`, or `c₀`, or `d + c₀`. The product over
  `{c₀} ∪ {e_j : j ≠ i}` is `e_i`.
-/

namespace Proof_S_mo_265118

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

/-- From a word `c₀` with `c₀ i = 1` and a word `d` separating `i` from `j`, a word that is `1` at
`i` and `0` at `j`. -/
private theorem separating_word {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i j : Fin n)
    (c₀ : C) (h₀ : c₀.val i = 1) (d : C) (hd : d.val i ≠ d.val j) :
    ∃ e : C, e.val i = 1 ∧ e.val j = 0 := by
  rcases zmod2_cases (d.val i) with hdi | hdi <;> rcases zmod2_cases (d.val j) with hdj | hdj
  · exact absurd (hdi.trans hdj.symm) hd
  · rcases zmod2_cases (c₀.val j) with hcj | hcj
    · exact ⟨c₀, h₀, hcj⟩
    · refine ⟨d + c₀, ?_, ?_⟩
      · have h : (d + c₀).val i = d.val i + c₀.val i := rfl
        rw [h, hdi, h₀, zero_add]
      · have h : (d + c₀).val j = d.val j + c₀.val j := rfl
        rw [h, hdj, hcj]
        decide
  · exact ⟨d, hdi, hdj⟩
  · exact absurd (hdi.trans hdj.symm) hd

end Proof_S_mo_265118

open Proof_S_mo_265118 in
theorem OMA.solution : type_of% @OMA.S_mo_265118.main := by
  intro n C i
  constructor
  · rintro ⟨T, hT, hprod⟩
    have hi : ∏ c ∈ T, c.val i = 1 := by
      have h := congrFun hprod i
      simpa using h
    have hall : ∀ c ∈ T, c.val i = 1 := by
      intro c hc
      rcases zmod2_cases (c.val i) with h0 | h1
      · rw [Finset.prod_eq_zero hc h0] at hi
        exact absurd hi zero_ne_one
      · exact h1
    refine ⟨?_, ?_⟩
    · obtain ⟨c, hc⟩ := hT
      exact ⟨c, hall c hc⟩
    · intro j hj
      have hj0 : ∏ c ∈ T, c.val j = 0 := by
        have h := congrFun hprod j
        simpa [Pi.single_eq_of_ne hj] using h
      obtain ⟨c, hc, hcj⟩ := Finset.prod_eq_zero_iff.mp hj0
      refine ⟨c, ?_⟩
      rw [hall c hc, hcj]
      exact one_ne_zero
  · rintro ⟨⟨c₀, h₀⟩, hsep⟩
    have claim : ∀ j, j ≠ i → ∃ e : C, e.val i = 1 ∧ e.val j = 0 := by
      intro j hj
      obtain ⟨d, hd⟩ := hsep j hj
      exact separating_word C i j c₀ h₀ d hd
    choose! e he using claim
    classical
    refine ⟨insert c₀ ((Finset.univ.filter (· ≠ i)).image e), Finset.insert_nonempty _ _, ?_⟩
    funext j
    by_cases hj : j = i
    · rw [hj, Pi.single_eq_same]
      apply Finset.prod_eq_one
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact h₀
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
        exact (he k (Finset.mem_filter.mp hk).2).1
    · rw [Pi.single_eq_of_ne hj]
      apply Finset.prod_eq_zero (i := e j)
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem e (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
      · exact (he j hj).2
