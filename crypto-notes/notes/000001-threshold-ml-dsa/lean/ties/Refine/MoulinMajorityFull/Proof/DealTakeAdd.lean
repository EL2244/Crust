import Refine.MoulinMajorityFull.Proof.DealTakeHeld
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem pts_filter_range_nodup (D : ℕ) (c : ℕ → Bool) : ((List.range D).filter c).Nodup :=
  (List.nodup_range).filter _

theorem pts_dealAddedAt_row (m : ℕ) (H : Here G) (w : String) (b : Bool) (ps : List (Array Usize 2#usize))
    (me D count : ℕ) (c : ℕ → Bool) (hps : ps.map (fun a => a.val.map (·.val)) = pairsBelow me D c) (adds : Bool)
    {k g : ℕ} (hk : k < D) (hg : g < count) :
    dealAddedAt m H w b ps (startsBelow count D c) count adds (count * k + g) =
      if c k then (if adds then 1 else -1) *
        ((runStream H.l.task H.runs H.l.party w (placeParty H.l.task k H.l.party) (placeParty H.l.task me H.l.party)
          (dealMore b (m == q))).draw m g : ZMod m) else 0 := by
  set L := (List.range D).filter c with hL
  have hnd : L.Nodup := pts_filter_range_nodup D c
  have hlen : ps.length = L.length := by
    have := congrArg List.length hps; simpa [pairsBelow] using this
  have hpsj : ∀ j (hj : j < ps.length), (ps[j].val.map (·.val)) = [L[j]'(hlen ▸ hj), me] := by
    intro j hj
    have hjL : j < L.length := hlen ▸ hj
    have e2 : (pairsBelow me D c)[j]? = some [L[j]'hjL, me] := by
      have : pairsBelow me D c = L.map fun k => [k, me] := rfl
      rw [this, List.getElem?_map, List.getElem?_eq_getElem hjL]; rfl
    have := congrArg (·[j]?) hps
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some] at this
    rw [e2] at this
    exact Option.some.inj this
  have hst : ∀ j (hj : j < ps.length), (startsBelow count D c).getD j 0 = count * L[j]'(hlen ▸ hj) := by
    intro j hj
    simp [startsBelow, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show j < L.length from hlen ▸ hj), ← hL]
  have hcond : ∀ j (hj : j < ps.length), ((startsBelow count D c).getD j 0 ≤ count * k + g ∧
      count * k + g < (startsBelow count D c).getD j 0 + count) ↔ L[j]'(hlen ▸ hj) = k := by
    intro j hj
    rw [hst j hj]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : count * (L[j]'(hlen ▸ hj) + 1) ≤ count * k := Nat.mul_le_mul_left _ h
        rw [Nat.mul_succ] at this; omega
      · have : count * (k + 1) ≤ count * L[j]'(hlen ▸ hj) := Nat.mul_le_mul_left _ h
        rw [Nat.mul_succ] at this; omega
    · rintro e; rw [e]; omega
  have hstream : ∀ j (hj : j < ps.length), dealPairStream H w b m ps j =
      runStream H.l.task H.runs H.l.party w (placeParty H.l.task (L[j]'(hlen ▸ hj)) H.l.party) (placeParty H.l.task me H.l.party)
        (dealMore b (m == q)) := by
    intro j hj
    have e := hpsj j hj
    have e0 := congrArg (·.getD 0 0) e
    have e1 := congrArg (·.getD 1 0) e
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at e0 e1
    simp only [dealPairStream, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    congr 2
    · simpa using e0
    · simpa using e1
  rw [dealAddedAt_eq]
  by_cases hc : c k
  · have hkL : k ∈ L := by simp [hL, hk, hc]
    obtain ⟨j0, hj0, hLj0⟩ := List.getElem_of_mem hkL
    have hj0' : j0 < ps.length := hlen ▸ hj0
    rw [Finset.sum_eq_single_of_mem j0 (by simpa using hj0'), if_pos hc]
    · simp only [dealTerm]
      rw [if_pos ((hcond j0 hj0').2 hLj0), hstream j0 hj0', hst j0 hj0']
      simp only [hLj0, Nat.add_sub_cancel_left]
    · intro j hj hne
      have hj' : j < ps.length := by simpa using hj
      simp only [dealTerm]
      rw [if_neg]
      intro h
      exact hne ((hnd.getElem_inj_iff).1 (((hcond j hj').1 h).trans hLj0.symm))
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : j < ps.length := by simpa using hj
    simp only [dealTerm]
    rw [if_neg]
    intro h
    have e := (hcond j hj').1 h
    have hm : L[j]'(hlen ▸ hj') ∈ L := List.getElem_mem _
    rw [e] at hm
    simp [hL] at hm
    exact hc hm.2

end Refine.MoulinMajorityFull
