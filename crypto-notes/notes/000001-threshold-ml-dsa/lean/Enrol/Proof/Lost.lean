import Enrol.Proof.Run
import Enrol.Statement.Lost

/-! The shift for lost places in one run, and the exact condition. -/

namespace Enrol

open Polynomial Finset

variable {F P Q : Type} [Field F] [DecidableEq P] [DecidableEq Q]

section Parts

variable (A : Old F P) (com : Committee F Q) (dealers : Finset P) (E : Reads P Q)

omit [DecidableEq P] in
theorem mem_known {j : P} {k : Q} :
    k ∈ known com E j ↔ k ∈ com.members ∧ (k ∈ E.new ∨ k ∈ E.opened j) := mem_filter

omit [DecidableEq P] in
theorem known_subset (j : P) : known com E j ⊆ com.members := filter_subset _ _

theorem lostV_root {j : P} (hj : j ∈ lost com dealers E) : (lostV A com dealers E).eval (A.x j) = 0 :=
  vanisher_eval_root _ _ hj (A.x_ne j)

theorem natDegree_lostV (h : (lost com dealers E).card < A.T) :
    (lostV A com dealers E).natDegree ≤ A.T - 1 :=
  (natDegree_vanisher_le _ _).trans (by omega)

theorem lostV_eval_zero : (lostV A com dealers E).eval 0 = 1 := vanisher_eval_zero _ _

theorem lostG_eval_zero {j : P} (hj : j ∈ dealers) :
    (lostG A com dealers E j).eval 0 = (lostV A com dealers E).eval (A.x j) := by
  unfold lostG
  by_cases hl : j ∈ lost com dealers E
  · rw [if_neg (fun h => h.2 hl), lostV_root A com dealers E hl, eval_zero]
  · rw [if_pos ⟨hj, hl⟩, eval_mul, eval_C, vanisher_eval_zero, mul_one]

theorem degree_lostG (j : P) : (lostG A com dealers E j).degree < com.T' := by
  unfold lostG
  split_ifs with h
  · have hk : (known com E j).card < com.T' :=
      not_le.mp fun hc => h.2 (mem_union_right _ (mem_filter.2 ⟨h.1, hc⟩))
    refine lt_of_le_of_lt degree_le_natDegree ?_
    have := (natDegree_C_mul_le ((lostV A com dealers E).eval (A.x j)) _).trans
      (natDegree_vanisher_le (known com E j) com.y)
    exact_mod_cast lt_of_le_of_lt this hk
  · rw [degree_zero]
    exact WithBot.bot_lt_coe _

theorem lostG_known {j : P} {k : Q} (hk : k ∈ com.members) (hkn : k ∈ E.new ∨ k ∈ E.opened j) :
    (lostG A com dealers E j).eval (com.y k) = 0 := by
  unfold lostG
  split_ifs with h
  · rw [eval_mul, vanisher_eval_root _ _ ((mem_known com E).2 ⟨hk, hkn⟩) (com.y_ne k hk), mul_zero]
  · rw [eval_zero]

theorem lostG_old {j : P} (hj : j ∈ E.old) : lostG A com dealers E j = 0 := by
  unfold lostG
  rw [if_neg (fun h => h.2 (mem_union_left _ hj))]

theorem degree_C_mul_lostG (w : F) (j : P) : (C w * lostG A com dealers E j).degree < com.T' := by
  rw [← mem_degreeLT, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (mem_degreeLT.2 (degree_lostG A com dealers E j))

theorem lostShift_view (h : (lost com dealers E).card < A.T) (w s : F) (ω : Coins A Q) :
    view A com dealers E (s + w) (ω + lostShift A com dealers E w).1
        (ω + lostShift A com dealers E w).2 = view A com dealers E s ω.1 ω.2 := by
  simp only [Prod.fst_add, Prod.snd_add, lostShift]
  refine view_shift A com dealers E s w ω.1 ω.2 _ (natDegree_lostV A com dealers E h)
    (lostV_eval_zero A com dealers E) (fun j hj => lostV_root A com dealers E (mem_union_left _ hj))
    ?_ ?_
  · intro k j hk
    split_ifs with hm
    · rcases (show j ∈ E.old ∨ (k ∈ E.new ∨ k ∈ E.opened j) from hk) with hj | hk'
      · rw [lostG_old A com dealers E hj, eval_zero, mul_zero]
      · rw [lostG_known A com dealers E hm hk', mul_zero]
    · rfl
  · intro j hj
    refine ⟨C w * lostG A com dealers E j, degree_C_mul_lostG A com dealers E w j, ?_, fun k hk => ?_⟩
    · rw [eval_mul, eval_C, lostG_eval_zero A com dealers E hj]
    · simp only [if_pos hk, eval_mul, eval_C]

theorem lostShift_newPoly (h : (lost com dealers E).card < A.T) (w s : F) (ω : Coins A Q)
    (S : Finset P) (hS : S ⊆ dealers) :
    newPoly com A.x S (A.first (s + w) (ω + lostShift A com dealers E w).1)
        (ω + lostShift A com dealers E w).2
      = newPoly com A.x S (A.first s ω.1) ω.2 + C w * lostOut A com dealers E S := by
  simp only [Prod.fst_add, Prod.snd_add, lostShift]
  rw [first_shift A s w ω.1 (natDegree_lostV A com dealers E h) (lostV_eval_zero A com dealers E)]
  simp only [newPoly, lostOut, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [deal_shift com A.x _ _ ω.2 _ j (g := C w * lostG A com dealers E j)
    (degree_C_mul_lostG A com dealers E w j)
    (by rw [eval_mul, eval_C, eval_mul, eval_C, lostG_eval_zero A com dealers E (hS hj)])
    (fun k hk => by simp only [if_pos hk, eval_mul, eval_C])]
  ring

theorem degree_lostOut (S : Finset P) : (lostOut A com dealers E S).degree < com.T' := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (mem_degreeLT.2 (degree_lostG A com dealers E j))

theorem lostOut_eval_zero (h : (lost com dealers E).card < A.T) (S : Finset P) (hS : S ⊆ dealers)
    (hT : A.T ≤ S.card) : (lostOut A com dealers E S).eval 0 = 1 := by
  simp only [lostOut, eval_finsetSum, eval_mul, eval_C]
  rw [sum_congr rfl fun j hj => by rw [lostG_eval_zero A com dealers E (hS hj)]]
  have hd : (lostV A com dealers E).degree < S.card :=
    lt_of_le_of_lt degree_le_natDegree
      (by exact_mod_cast (natDegree_vanisher_le _ _).trans_lt (lt_of_lt_of_le h hT))
  rw [sum_lag A.x_inj hd, lostV_eval_zero]

theorem lostOut_exposed (S : Finset P) {k : Q} (hk : k ∈ com.members) (hn : k ∈ E.new) :
    (lostOut A com dealers E S).eval (com.y k) = 0 := by
  simp only [lostOut, eval_finsetSum, eval_mul, eval_C, lostG_known A com dealers E hk (Or.inl hn),
    mul_zero, sum_const_zero]

end Parts

theorem lostShift_holds : LostShift := by
  intro F P Q _ _ _ A com dealers E h w s ω
  exact ⟨lostShift_view A com dealers E h w s ω, fun S hS hT =>
    ⟨lostShift_newPoly A com dealers E h w s ω S hS, degree_lostOut A com dealers E S,
      lostOut_eval_zero A com dealers E h S hS hT,
      fun k hk hn => lostOut_exposed A com dealers E S hk hn⟩⟩

theorem lostExact_holds : LostExact := by
  intro F P Q _ _ _ A com dealers E
  classical
  constructor
  · intro hfix
    by_contra hlt
    have hv := lostShift_view A com dealers E (not_le.mp hlt) 1 0 0
    have := hfix _ _ _ _ hv
    simp at this
  · intro hT s s' ω ω' hv
    simp only at hv
    have hD : A.first s' ω'.1 - A.first s ω.1 = 0 := by
      apply eq_zero_of_degree_lt_of_eval_finset_eq_zero ((lost com dealers E).image A.x)
      · rw [card_image_of_injective _ A.x_inj]
        refine lt_of_le_of_lt degree_le_natDegree ?_
        have h1 : (A.first s' ω'.1 - A.first s ω.1).natDegree ≤ A.T - 1 :=
          (natDegree_sub_le _ _).trans (max_le (natDegree_first _ _ _) (natDegree_first _ _ _))
        have h2 := A.one_le
        exact_mod_cast (show (A.first s' ω'.1 - A.first s ω.1).natDegree < (lost com dealers E).card
          by omega)
      · intro z hz
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
        rw [eval_sub, sub_eq_zero]
        rcases mem_union.1 hj with hold | hdl
        · exact (view_share A com dealers E hv hold).symm
        · obtain ⟨hjd, hcard⟩ := mem_filter.1 hdl
          have hH : dealOf com A.x (A.first s' ω'.1) ω'.2 j - dealOf com A.x (A.first s ω.1) ω.2 j = 0 := by
            apply eq_zero_of_degree_lt_of_eval_finset_eq_zero ((known com E j).image com.y)
            · rw [card_image_of_injOn (com.y_inj.mono (known_subset com E j))]
              have hlt : (dealOf com A.x (A.first s' ω'.1) ω'.2 j
                  - dealOf com A.x (A.first s ω.1) ω.2 j).degree < com.T' := by
                rw [← mem_degreeLT]
                exact Submodule.sub_mem _ (mem_degreeLT.2 (com.degree_poly _ _))
                  (mem_degreeLT.2 (com.degree_poly _ _))
              exact lt_of_lt_of_le hlt (by exact_mod_cast hcard)
            · intro z hz
              obtain ⟨k, hk, rfl⟩ := mem_image.1 hz
              obtain ⟨hkm, hkn⟩ := (mem_known com E).1 hk
              rw [eval_sub, sub_eq_zero]
              exact (view_deal A com dealers E hv hjd hkm (Or.inr hkn)).symm
          have h0 := congrArg (eval 0) hH
          rw [eval_sub, eval_zero, sub_eq_zero] at h0
          simpa [dealOf, com.poly_eval_zero] using h0
    have h0 := congrArg (eval 0) hD
    rw [eval_sub, eval_zero, sub_eq_zero, first_eval_zero, first_eval_zero] at h0
    exact h0.symm

theorem lostHides_holds : LostHides := by
  intro F P Q _ _ _ _ _ _ A com dealers E h
  exact sameLaw_of_shift fun w =>
    ⟨Equiv.addRight (lostShift A com dealers E w), fun s ω => lostShift_view A com dealers E h w s ω⟩

end Enrol
