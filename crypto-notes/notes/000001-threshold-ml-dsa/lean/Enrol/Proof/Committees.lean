import Enrol.Proof.Run
import Enrol.Statement.Committees

/-! Pads on one polynomial fix the secret across two committees; independent pads hide it. -/

namespace Enrol

open Polynomial Finset

variable {F P Q : Type} [Field F] [DecidableEq P] [DecidableEq Q]

section Pair

variable (A : Old F P) (com : Fin 2 → Committee F Q) (dealer : Fin 2 → P) (cOld : Finset P)
  (cNew : Finset Q)

omit [DecidableEq P] in
theorem dealer_ne (hne : dealer 0 ≠ dealer 1) {i i' : Fin 2} (h : i' ≠ i) : dealer i' ≠ dealer i := by
  fin_cases i <;> fin_cases i' <;> first | exact absurd rfl h | exact hne | exact Ne.symm hne

theorem pairShift_at (hne : dealer 0 ≠ dealer 1) (w : F) (i : Fin 2) {k : Q}
    (hk : k ∈ (com i).members) :
    (pairShift A com dealer cOld cNew w).2 k (dealer i)
      = w * (vanisher cOld A.x).eval (A.x (dealer i))
        * (corruptVanisher (com i) cNew).eval ((com i).y k) := by
  simp only [pairShift]
  rw [Finset.sum_eq_single i (fun i' _ hi' => if_neg (fun hc => dealer_ne dealer hne hi' hc.1))
    (fun h => absurd (mem_univ i) h), if_pos ⟨rfl, hk⟩]

theorem pairShift_known (hdc : ∀ i, dealer i ∉ cOld) (w : F) {k : Q} {j : P}
    (h : j ∈ cOld ∨ k ∈ cNew) : (pairShift A com dealer cOld cNew w).2 k j = 0 := by
  simp only [pairShift]
  refine sum_eq_zero fun i _ => ?_
  split_ifs with hc
  · obtain ⟨rfl, hm⟩ := hc
    rcases h with hj | hk
    · exact absurd hj (hdc i)
    · rw [corruptVanisher, vanisher_eval_root _ _ (mem_inter.2 ⟨hk, hm⟩) ((com i).y_ne k hm),
        mul_zero]
  · rfl

theorem twoViews_shift (hC : cOld.card ≤ A.T - 1) (hdc : ∀ i, dealer i ∉ cOld)
    (hne : dealer 0 ≠ dealer 1) (hcNew : ∀ i, (cNew ∩ (com i).members).card ≤ (com i).T' - 1)
    (w s : F) (ω : Coins A Q) (i : Fin 2) :
    view A (com i) {dealer i} ⟨cOld, cNew, fun _ => ∅⟩ (s + w)
        (ω.1 + higher (A.T - 1) (C w * vanisher cOld A.x)) (ω.2 + (pairShift A com dealer cOld cNew w).2)
      = view A (com i) {dealer i} ⟨cOld, cNew, fun _ => ∅⟩ s ω.1 ω.2 := by
  refine view_shift A (com i) {dealer i} ⟨cOld, cNew, fun _ => ∅⟩ s w ω.1 ω.2 _
    ((natDegree_vanisher_le _ _).trans hC) (vanisher_eval_zero _ _)
    (fun j hj => vanisher_eval_root _ _ hj (A.x_ne j)) ?_ ?_
  · intro k j hk
    rcases (show j ∈ cOld ∨ k ∈ cNew ∨ k ∈ (∅ : Finset Q) from hk) with hj | hk' | he
    · exact pairShift_known A com dealer cOld cNew hdc w (Or.inl hj)
    · exact pairShift_known A com dealer cOld cNew hdc w (Or.inr hk')
    · exact absurd he (notMem_empty k)
  · intro j hj
    rw [mem_singleton] at hj
    subst hj
    have hT' : (com i).T' - 1 + 1 = (com i).T' := by have := (com i).B_card; omega
    refine ⟨C (w * (vanisher cOld A.x).eval (A.x (dealer i))) * corruptVanisher (com i) cNew, ?_, ?_,
      fun k hk => ?_⟩
    · have h1 : (C (w * (vanisher cOld A.x).eval (A.x (dealer i)))
          * corruptVanisher (com i) cNew).natDegree ≤ (com i).T' - 1 :=
        (natDegree_C_mul_le _ _).trans ((natDegree_vanisher_le _ _).trans (hcNew i))
      have h := degree_lt_of_natDegree_le h1
      rwa [hT'] at h
    · rw [eval_mul, eval_C, corruptVanisher, vanisher_eval_zero, mul_one]
    · rw [pairShift_at A com dealer cOld cNew hne w i hk, eval_mul, eval_C]

end Pair

theorem pairPadsHide_holds : PairPadsHide := by
  intro F P Q _ _ _ A com dealer cOld cNew hC hdc hne hcNew w s ω
  funext i
  exact twoViews_shift A com dealer cOld cNew hC hdc hne hcNew w s ω i

theorem pairPadsSameLaw_holds : PairPadsSameLaw := by
  intro F P Q _ _ _ _ _ _ A com dealer cOld cNew hC hdc hne hcNew
  exact sameLaw_of_shift fun w => ⟨Equiv.addRight (pairShift A com dealer cOld cNew w),
    fun s ω => pairPadsHide_holds F P Q A com dealer cOld cNew hC hdc hne hcNew w s ω⟩

theorem polyOneRunHides_holds : PolyOneRunHides := by
  intro F P Q _ _ _ _ _ A com dealers cOld cNew hC hN
  refine sameLaw_of_shift fun w => ?_
  set W := vanisher cOld A.x with hW
  set V := corruptVanisher com cNew with hV
  have hWd : W.natDegree ≤ A.T - 1 := (natDegree_vanisher_le _ _).trans hC
  have hWlt : W.natDegree < A.T := by have := A.one_le; omega
  let d : Q → F := fun k => if k ∈ com.members then w * V.eval (com.y k) else 0
  let δ : (Fin (A.T - 1) → F) × (Q → Fin A.T → F) :=
    (higher (A.T - 1) (C w * W), fun k m => d k * W.coeff m)
  refine ⟨Equiv.addRight δ, fun s ω => ?_⟩
  have hpad : onPoly A (ω.2 + δ.2) = onPoly A ω.2 + fun k j => d k * W.eval (A.x j) := by
    funext k j
    simp only [onPoly, Pi.add_apply, δ, add_mul, sum_add_distrib, eval_eq_sum_range' hWlt, mul_sum]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun m => d k * (W.coeff m * A.x j ^ m)) A.T]
    exact sum_congr rfl fun m _ => by ring
  show view A com dealers _ (s + w) (ω.1 + higher (A.T - 1) (C w * W)) (onPoly A (ω.2 + δ.2)) = _
  rw [hpad]
  refine view_shift A com dealers _ s w ω.1 _ _ hWd (vanisher_eval_zero _ _)
    (fun j hj => vanisher_eval_root _ _ hj (A.x_ne j)) ?_ ?_
  · intro k j hk
    rcases (show j ∈ cOld ∨ k ∈ cNew ∨ k ∈ (∅ : Finset Q) from hk) with hj | hk' | he
    · rw [hW, vanisher_eval_root _ _ hj (A.x_ne j), mul_zero]
    · by_cases hm : k ∈ com.members
      · simp only [d, if_pos hm]
        rw [hV, corruptVanisher, vanisher_eval_root _ _ (mem_inter.2 ⟨hk', hm⟩) (com.y_ne k hm)]
        ring
      · simp [d, hm]
    · exact absurd he (notMem_empty k)
  · intro j _
    have hT' : com.T' - 1 + 1 = com.T' := by have := com.B_card; omega
    refine ⟨C (w * W.eval (A.x j)) * V, ?_, ?_, fun k hk => ?_⟩
    · have h1 : (C (w * W.eval (A.x j)) * V).natDegree ≤ com.T' - 1 :=
        (natDegree_C_mul_le _ _).trans ((natDegree_vanisher_le _ _).trans hN)
      have h := degree_lt_of_natDegree_le h1
      rwa [hT'] at h
    · rw [eval_mul, eval_C, hV, corruptVanisher, vanisher_eval_zero, mul_one]
    · simp only [d, if_pos hk, eval_mul, eval_C]
      ring

theorem polyPadsFix_holds : PolyPadsFix := by
  intro F P Q _ _ _ A com dealer cOld cNew k hC hdc hcNew hk _hkc hV s s' ω ω' hv
  simp only at hv
  have hvi : ∀ i, view A (com i) {dealer i} ⟨cOld, cNew, fun _ => ∅⟩ s ω.1 (onPoly A ω.2)
      = view A (com i) {dealer i} ⟨cOld, cNew, fun _ => ∅⟩ s' ω'.1 (onPoly A ω'.2) :=
    fun i => congrFun hv i
  have hWinj : Set.InjOn A.x cOld := A.x_inj.injOn
  have hWne : ∀ j ∈ cOld, A.x j ≠ 0 := fun j _ => A.x_ne j
  -- the first sharing moves by a multiple of W
  have hD : A.first s' ω'.1 - A.first s ω.1 = C (s' - s) * vanisher cOld A.x := by
    have h := eq_C_mul_vanisher hWinj hWne (g := A.first s' ω'.1 - A.first s ω.1)
      ((natDegree_sub_le _ _).trans
        (max_le ((natDegree_first _ _ _).trans hC.ge) ((natDegree_first _ _ _).trans hC.ge)))
      (fun j hj => by
        rw [eval_sub, sub_eq_zero]
        exact (view_share A (com 0) {dealer 0} _ (hvi 0) hj).symm)
    rwa [eval_sub, first_eval_zero, first_eval_zero] at h
  -- so does the pad polynomial of k
  set ρ : F[X] := ∑ m, C (ω'.2 k m - ω.2 k m) * X ^ (m : ℕ) with hρdef
  have hρx : ∀ j, ρ.eval (A.x j) = onPoly A ω'.2 k j - onPoly A ω.2 k j := by
    intro j
    simp [hρdef, onPoly, eval_finsetSum, sub_mul, sum_sub_distrib]
  have hρ : ρ = C (ρ.eval 0) * vanisher cOld A.x := by
    refine eq_C_mul_vanisher hWinj hWne ?_ fun j hj => ?_
    · refine (natDegree_sum_le_of_forall_le _ _ fun m _ => (natDegree_C_mul_X_pow_le _ _).trans ?_).trans
        hC.ge
      have := m.isLt
      omega
    · rw [hρx, sub_eq_zero]
      exact (view_pad A (com 0) {dealer 0} _ (hvi 0) (Or.inl hj)).symm
  -- in each run, the honest deal moves by a multiple of V_i
  have key : ∀ i, (s' - s) * (vanisher (cNew ∩ (com i).members) (com i).y).eval ((com i).y k)
      = ρ.eval 0 := by
    intro i
    have hj : dealer i ∈ ({dealer i} : Finset P) := mem_singleton_self _
    set H := dealOf (com i) A.x (A.first s' ω'.1) (onPoly A ω'.2) (dealer i)
      - dealOf (com i) A.x (A.first s ω.1) (onPoly A ω.2) (dealer i) with hHdef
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
      exact (view_deal A (com i) {dealer i} _ (hvi i) hj hcm (Or.inr (Or.inl hcn))).symm
    have hH := eq_C_mul_vanisher ((com i).y_inj.mono inter_subset_right)
      (fun c hc => (com i).y_ne c (mem_inter.1 hc).2) hHdeg hHz
    have hH0 : H.eval 0 = (s' - s) * (vanisher cOld A.x).eval (A.x (dealer i)) := by
      rw [hHdef, eval_sub]
      simp only [dealOf, (com i).poly_eval_zero]
      rw [← eval_sub, hD, eval_mul, eval_C]
    have hHk : H.eval ((com i).y k) = ρ.eval 0 * (vanisher cOld A.x).eval (A.x (dealer i)) := by
      have h1 : H.eval ((com i).y k) = onPoly A ω'.2 k (dealer i) - onPoly A ω.2 k (dealer i) := by
        rw [hHdef, eval_sub]
        by_cases hB : k ∈ (com i).B
        · simp only [dealOf, (com i).poly_eval_base _ _ hB]
        · have ho := view_offset A (com i) {dealer i} _ (hvi i) hj (hk i) hB
          simp only [offsetOf] at ho
          simp only [dealOf, (com i).poly_eval, ho]
          ring
      rw [h1, ← hρx]
      conv_lhs => rw [hρ]
      rw [eval_mul, eval_C]
    have hWj : (vanisher cOld A.x).eval (A.x (dealer i)) ≠ 0 :=
      vanisher_eval_ne _ _ hWne (fun c hc h => hdc i (by rw [A.x_inj h] at hc; exact hc))
    have e := congrArg (eval ((com i).y k)) hH
    rw [eval_mul, eval_C, hHk, hH0] at e
    have h2 : ((s' - s) * (vanisher (cNew ∩ (com i).members) (com i).y).eval ((com i).y k)
        - ρ.eval 0) * (vanisher cOld A.x).eval (A.x (dealer i)) = 0 := by
      linear_combination -e
    rcases mul_eq_zero.1 h2 with h | h
    · linear_combination h
    · exact absurd h hWj
  have h3 : (s' - s) * ((vanisher (cNew ∩ (com 0).members) (com 0).y).eval ((com 0).y k)
      - (vanisher (cNew ∩ (com 1).members) (com 1).y).eval ((com 1).y k)) = 0 := by
    linear_combination key 0 - key 1
  rcases mul_eq_zero.1 h3 with h | h
  · linear_combination -h
  · exact absurd (sub_eq_zero.1 h) hV

end Enrol
