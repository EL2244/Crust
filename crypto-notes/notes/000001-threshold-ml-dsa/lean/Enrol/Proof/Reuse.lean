import Enrol.Proof.Run
import Enrol.Statement.Reuse

/-! A pad that serves two committees, or two source sharings, shows the dealer's share. -/

namespace Enrol

open Polynomial Finset

variable {F P Q : Type} [Field F] [DecidableEq P] [DecidableEq Q]

/-- Two first sharings that agree at `T - 1` parties differ by a multiple of their vanishing polynomial. -/
theorem first_sub_eq (A : Old F P) {cOld : Finset P} (hC : cOld.card = A.T - 1) {s s' : F}
    {a a' : Fin (A.T - 1) → F}
    (h : ∀ j ∈ cOld, (A.first s a).eval (A.x j) = (A.first s' a').eval (A.x j)) :
    A.first s' a' - A.first s a = C (s' - s) * vanisher cOld A.x := by
  have e := eq_C_mul_vanisher (S := cOld) (pt := A.x) A.x_inj.injOn (fun j _ => A.x_ne j)
    (g := A.first s' a' - A.first s a)
    ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_first _ _ _).trans hC.ge) ((natDegree_first _ _ _).trans hC.ge)))
    (fun j hj => by rw [eval_sub, sub_eq_zero]; exact (h j hj).symm)
  rwa [eval_sub, first_eval_zero, first_eval_zero] at e

omit [DecidableEq P] in
theorem vanisher_at_other (A : Old F P) {cOld : Finset P} {j : P} (hj : j ∉ cOld) :
    (vanisher cOld A.x).eval (A.x j) ≠ 0 :=
  vanisher_eval_ne _ _ (fun c _ => A.x_ne c) (fun c hc h => hj (by rw [A.x_inj h] at hc; exact hc))

theorem oneDealerFixes_holds : OneDealerFixes := by
  intro F P Q _ _ _ A com j cOld cNew k hC hdc hcNew hk _ hV s s' ω ω' hv
  simp only at hv
  have hvi : ∀ i, view A (com i) {j} ⟨cOld, cNew, fun _ => ∅⟩ s ω.1 ω.2
      = view A (com i) {j} ⟨cOld, cNew, fun _ => ∅⟩ s' ω'.1 ω'.2 := fun i => congrFun hv i
  have hD := first_sub_eq A hC (fun j' hj => view_share A (com 0) {j} _ (hvi 0) hj)
  have hWj := vanisher_at_other A hdc
  have key : ∀ i, (s' - s) * (vanisher cOld A.x).eval (A.x j)
      * (vanisher (cNew ∩ (com i).members) (com i).y).eval ((com i).y k) = ω'.2 k j - ω.2 k j := by
    intro i
    have hj : j ∈ ({j} : Finset P) := mem_singleton_self _
    set H := dealOf (com i) A.x (A.first s' ω'.1) ω'.2 j - dealOf (com i) A.x (A.first s ω.1) ω.2 j
      with hHdef
    have hHdeg : H.natDegree ≤ (cNew ∩ (com i).members).card := by
      rw [hcNew i]
      apply natDegree_le_of_degree_lt
      rw [← mem_degreeLT]
      exact Submodule.sub_mem _ (mem_degreeLT.2 ((com i).degree_poly _ _))
        (mem_degreeLT.2 ((com i).degree_poly _ _))
    have hHz : ∀ c ∈ cNew ∩ (com i).members, H.eval ((com i).y c) = 0 := by
      intro c hc
      obtain ⟨hcn, hcm⟩ := mem_inter.1 hc
      rw [hHdef, eval_sub, sub_eq_zero]
      exact (view_deal A (com i) {j} _ (hvi i) hj hcm (Or.inr (Or.inl hcn))).symm
    have hH := eq_C_mul_vanisher ((com i).y_inj.mono inter_subset_right)
      (fun c hc => (com i).y_ne c (mem_inter.1 hc).2) hHdeg hHz
    have hH0 : H.eval 0 = (s' - s) * (vanisher cOld A.x).eval (A.x j) := by
      rw [hHdef, eval_sub]
      simp only [dealOf, (com i).poly_eval_zero]
      rw [← eval_sub, hD, eval_mul, eval_C]
    have h1 : H.eval ((com i).y k) = ω'.2 k j - ω.2 k j := by
      rw [hHdef, eval_sub]
      by_cases hB : k ∈ (com i).B
      · simp only [dealOf, (com i).poly_eval_base _ _ hB]
      · have ho := view_offset A (com i) {j} _ (hvi i) hj (hk i) hB
        simp only [offsetOf] at ho
        simp only [dealOf, (com i).poly_eval, ho]
        ring
    have e := congrArg (eval ((com i).y k)) hH
    rw [eval_mul, eval_C, h1, hH0] at e
    exact e.symm
  have h3 : (s' - s) * ((vanisher cOld A.x).eval (A.x j) *
      ((vanisher (cNew ∩ (com 0).members) (com 0).y).eval ((com 0).y k)
      - (vanisher (cNew ∩ (com 1).members) (com 1).y).eval ((com 1).y k))) = 0 := by
    linear_combination key 0 - key 1
  rcases mul_eq_zero.1 h3 with h | h
  · linear_combination -h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h hWj
    · exact absurd (sub_eq_zero.1 h) hV

/-- With zero pads, a zero offset at a member outside the base means a zero share. -/
theorem share_eq_zero_of_offset (com : Committee F Q) {a : F} {k : Q} (hk : k ∈ com.members)
    (hB : k ∉ com.B) (h : com.offset a 0 k = 0) : a = 0 := by
  have hz : com.poly a 0 = 0 := by
    classical
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero ((insert k com.B).image com.y)
    · rw [card_image_of_injOn (com.y_inj.mono (coe_subset.2 (insert_subset hk com.B_sub))),
        card_insert_of_notMem hB, com.B_card]
      exact com.degree_poly _ _
    · intro z hz
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hz
      rcases mem_insert.1 hb with rfl | hb
      · rw [com.poly_eval, h]; simp
      · rw [com.poly_eval_base _ _ hb]; rfl
  rw [← com.poly_eval_zero a 0, hz, eval_zero]

theorem twoSourcesFix_holds : TwoSourcesFix := by
  intro F P Q _ _ _ A com j cOld g k hC hdc hk hB s s' ω ω' hv
  have h1 : view A com {j} ⟨cOld, ∅, fun _ => ∅⟩ s ω.1 ω.2
      = view A com {j} ⟨cOld, ∅, fun _ => ∅⟩ s' ω'.1 ω'.2 := congrArg Prod.fst hv
  have h2 : runView A com {j} ⟨cOld, ∅, fun _ => ∅⟩ g ω.2
      = runView A com {j} ⟨cOld, ∅, fun _ => ∅⟩ g ω'.2 := congrArg Prod.snd hv
  have hD := first_sub_eq A hC (fun j' hj => view_share A com {j} _ h1 hj)
  have o1 := view_offset A com {j} _ h1 (mem_singleton_self j) hk hB
  have o2 : offsetOf com A.x g ω.2 j k = offsetOf com A.x g ω'.2 j k := by
    have := congrFun (congrFun (congrArg (fun v => v.2.2) h2) j) k
    simpa [runView, hk, hB] using this
  have h0 : com.offset ((A.first s' ω'.1).eval (A.x j) - (A.first s ω.1).eval (A.x j)) 0 k = 0 := by
    simp only [offsetOf, Committee.offset] at o1 o2
    simp only [Committee.offset, Pi.zero_apply, mul_zero, sum_const_zero]
    linear_combination o2 - o1
  have h3 := share_eq_zero_of_offset com hk hB h0
  rw [← eval_sub, hD, eval_mul, eval_C] at h3
  rcases mul_eq_zero.1 h3 with h | h
  · linear_combination -h
  · exact absurd h (vanisher_at_other A hdc)

end Enrol
