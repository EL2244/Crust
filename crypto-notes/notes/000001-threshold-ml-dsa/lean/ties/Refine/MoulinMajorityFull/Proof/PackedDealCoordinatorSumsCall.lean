import Refine.MoulinMajorityFull.Proof.PackedDealCoordinatorSumsP
import Refine.MoulinMajorityFull.Proof.PackedDealCoordinatorSumsParty
open Common Moulin MoulinMajority.Packed
open moulin_majority_full.field.Fp.Insts moulin_majority_full.field.Fq.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {t : MoulinMajority.Task G}

omit X in
theorem told_index_lt (ht : Ok t) (B : Party G → Message G) (x : Bool × Bool × ℕ) {p : ℕ} (hp : p < (holders t x.1).length)
    {i : ℕ} (hi : i < (sPts t).length) {g : ℕ} (hg : g < dealingsN (Packed.width t) x.2.2)
    (htd : G.point ((holders t x.1)[p]) ∈ toldN ((holders t x.1).map G.point) (degree t x.1) ((sPts t).getD i 0) g) :
    (startsN (sPts t) ((holders t x.1).map G.point) (degree t x.1) (dealingsN (Packed.width t) x.2.2)).getD
        ((((holders t x.1).map G.point).length + 1) * i + ((holders t x.1).map G.point).idxOf (G.point ((holders t x.1)[p]))) 0 +
      ((List.range g).filter (fun g' => decide (G.point ((holders t x.1)[p]) ∈
        toldN ((holders t x.1).map G.point) (degree t x.1) ((sPts t).getD i 0) g'))).length <
      (toldValues t (fun i => some (B i)) x).length := by
  have hw := width_pos ht
  have hD : dealingsN (Packed.width t) x.2.2 = Check.ceilDiv x.2.2 (Packed.width t) := dealingsN_pos hw _
  have hsl : (sPts t).length = t.partyList.length := by simp [sPts, holders, Task.partyList]
  have hi' : i < t.partyList.length := by omega
  have hpt : (sPts t).getD i 0 = G.point (t.partyList[i]) := by
    rw [List.getD_eq_getElem _ _ (by omega)]; simp [sPts, holders, Task.partyList]
  have hio : t.partyList[i] ∈ t.parties := (Finset.mem_sort _).1 (List.getElem_mem hi')
  have hjo : (holders t x.1)[p] ∈ t.parties := seats_sub x.1 (List.mem_toFinset.2 (List.getElem_mem hp))
  rw [hpt, toldN_mem t ht x.1 hio hjo] at htd
  simp only [hpt, toldN_mem t ht x.1 hio hjo, coordinatorIdxOf_point t ht x.1 hp, hD]
  have := toldValues_at t ht B x hi' hp (by rw [← hD]; exact hg) htd
  by_contra h
  rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at this
  cases this

omit X in
theorem gotAt_two_le (j : Party G) (x : Bool × Bool × ℕ) : (gotAt t j 2 x).length ≤ x.2.2 := by
  unfold gotAt; simp only [if_true]
  exact (List.length_filter_le _ _).trans (by simp)

theorem coordinator_sums_p (ht : Ok t) (B : Party G → Message G) (e : Bool) {p : ℕ} (hp : p < (holders t e).length)
    {lay : packed.sums.Layout} (hlay : SumsIs lay (sPts t) ((holders t e).map G.point) (degree t e) (Packed.width t) (count t e).1)
    (told_all : Slice U64) (htold : told_all.val.map fpOf = (toldValues t (fun i => some (B i)) (e, false, (count t e).1)).map (·.1))
    (hgood : ∀ a ∈ told_all.val, FpOk a) (seat : U8) (hseat : seat.val = G.point ((holders t e)[p])) :
    packed.sums.Layout.sums field.Fp.Insts.Moulin_majority_fullFieldScalar lay seat told_all ⦃ v => (∀ a ∈ v.val, FpOk a) ∧
      v.val.map fpOf = (gotAt t ((holders t e)[p]) 2 (e, false, (count t e).1)).map
        fun n => (outputs t (fun i => heard t B i e ((holders t e)[p])) n).1 ⦄ := by
  have hc := counts_le ht
  have hb := bounds ht
  have hsc := seat_counts ht
  have hct : (count t e).1 ≤ 2 ^ 26 := by cases e; exact hc.1; exact hc.2.1
  have hdg : degree t e ≤ 255 := by
    cases e <;> simp only [degree, if_true, if_false, Bool.false_eq_true] <;> (try unfold deg) <;> omega
  have hjo : (holders t e)[p] ∈ t.parties := seats_sub e (List.mem_toFinset.2 (List.getElem_mem hp))
  have hlen : told_all.val.length = (toldValues t (fun i => some (B i)) (e, false, (count t e).1)).length := by
    have := congrArg List.length htold; simpa using this
  refine spec_mono (layout_sums_spec fpLaws hlay (fits_of ht e hct) (distinct_sPts ht Moulin.P (by norm_num [Moulin.P])) hdg hb.1
    seat told_all hgood ?hl ?hout) fun v ⟨hv1, hv2⟩ => ⟨hv1, ?_⟩
  case hl =>
    intro i hi g hg htd
    rw [hlen]
    rw [hseat] at htd ⊢
    exact told_index_lt ht B (e, false, (count t e).1) hp hi hg htd
  case hout =>
    rw [hseat]
    have := openD_count ht e hjo false (count t e).1
    have hpt : G.point ((holders t e)[p]) = G.point ((holders t e)[p]) := rfl
    rw [this]
    have := gotAt_two_le (t := t) ((holders t e)[p]) (e, false, (count t e).1)
    simp only at this; omega
  · simp only [hseat] at hv2
    change v.val.map fpOf = _ at hv2
    rw [hv2]
    exact sums_vals_p t ht B e hp (told_all.val.map fpOf) htold
theorem coordinator_sums_q (ht : Ok t) (B : Party G → Message G) {p : ℕ} (hp : p < (holders t true).length)
    {lay : packed.sums.Layout} (hlay : SumsIs lay (sPts t) ((holders t true).map G.point) (degree t true) (Packed.width t) (count t true).2)
    (told_all : Slice U32) (htold : told_all.val.map fqOf = (toldValues t (fun i => some (B i)) (true, true, (count t true).2)).map (·.2))
    (hgood : ∀ a ∈ told_all.val, FqOk a) (seat : U8) (hseat : seat.val = G.point ((holders t true)[p])) :
    packed.sums.Layout.sums field.Fq.Insts.Moulin_majority_fullFieldScalar lay seat told_all ⦃ v => (∀ a ∈ v.val, FqOk a) ∧
      v.val.map fqOf = (gotAt t ((holders t true)[p]) 2 (true, true, (count t true).2)).map
        fun n => (outputs t (fun i => heard t B i true ((holders t true)[p])) n).2 ⦄ := by
  have hc := counts_le ht
  have hb := bounds ht
  have hsc := seat_counts ht
  have hct : (count t true).2 ≤ 2 ^ 26 := hc.2.2.1
  have hdg : degree t true ≤ 255 := by
    simp only [degree, if_true]; omega
  have hjo : (holders t true)[p] ∈ t.parties := seats_sub true (List.mem_toFinset.2 (List.getElem_mem hp))
  have hlen : told_all.val.length = (toldValues t (fun i => some (B i)) (true, true, (count t true).2)).length := by
    have := congrArg List.length htold; simpa using this
  refine spec_mono (layout_sums_spec fqLaws hlay (fits_of ht true hct) (distinct_sPts ht q (by norm_num [q])) hdg hb.1
    seat told_all hgood ?hl ?hout) fun v ⟨hv1, hv2⟩ => ⟨hv1, ?_⟩
  case hl =>
    intro i hi g hg htd
    rw [hlen]
    rw [hseat] at htd ⊢
    exact told_index_lt ht B (true, true, (count t true).2) hp hi hg htd
  case hout =>
    rw [hseat]
    have := openD_count ht true hjo true (count t true).2
    have hpt : G.point ((holders t true)[p]) = G.point ((holders t true)[p]) := rfl
    rw [this]
    have := gotAt_two_le (t := t) ((holders t true)[p]) (true, true, (count t true).2)
    simp only at this; omega
  · simp only [hseat] at hv2
    change v.val.map fqOf = _ at hv2
    rw [hv2]
    exact sums_vals_q t ht B true hp (told_all.val.map fqOf) htold

theorem coordinator_sums_off_p (ht : Ok t) (B : Party G → Message G) (e : Bool) {j : Party G} (hj : j ∈ t.parties) (hn : j ∉ holders t e)
    {lay : packed.sums.Layout} (hlay : SumsIs lay (sPts t) ((holders t e).map G.point) (degree t e) (Packed.width t) (count t e).1)
    (hct : (count t e).1 ≤ 2 ^ 26) (told_all : Slice U64) (hgood : ∀ a ∈ told_all.val, FpOk a) (seat : U8) (hseat : seat.val = G.point j) :
    packed.sums.Layout.sums field.Fp.Insts.Moulin_majority_fullFieldScalar lay seat told_all ⦃ v => (∀ a ∈ v.val, FpOk a) ∧
      v.val.map fpOf = (gotAt t j 2 (e, false, (count t e).1)).map fun n => (outputs t (fun i => heard t B i e j) n).1 ⦄ := by
  have hb := bounds ht
  have hsc := seat_counts ht
  have hdg : degree t e ≤ 255 := by
    cases e <;> simp only [degree, if_true, if_false, Bool.false_eq_true] <;> (try unfold deg) <;> omega
  have hpm : G.point j ∉ (holders t e).map G.point := by
    intro h; obtain ⟨y, hy, hye⟩ := List.mem_map.1 h
    exact hn (point_injOn_old ht (seats_sub e (List.mem_toFinset.2 hy)) hj hye ▸ hy)
  have hoff : openD ((holders t e).map G.point) (degree t e) (dealingsN (Packed.width t) (count t e).1) (G.point j) = [] := by
    unfold openD; rw [if_neg hpm]
  refine spec_mono (layout_sums_spec fpLaws hlay (fits_of ht e hct) (distinct_sPts ht Moulin.P (by norm_num [Moulin.P])) hdg hb.1
    seat told_all hgood ?hl ?hout) fun v ⟨hv1, hv2⟩ => ⟨hv1, ?_⟩
  case hl =>
    intro i hi g _ htd
    exfalso
    have hsl : (sPts t).length = t.partyList.length := by simp [sPts, holders, Task.partyList]
    have hi' : i < t.partyList.length := by omega
    have hpt : (sPts t).getD i 0 = G.point (t.partyList[i]) := by
      rw [List.getD_eq_getElem _ _ (by omega)]; simp [sPts, holders, Task.partyList]
    have hio : t.partyList[i] ∈ t.parties := (Finset.mem_sort _).1 (List.getElem_mem hi')
    rw [hseat, hpt, toldN_mem t ht e hio hj] at htd
    exact hn (List.mem_rotate.1 (List.mem_of_mem_take (told_sub e _ g htd)))
  case hout => rw [hseat, hoff]; simp
  · simp only [hseat] at hv2
    change v.val.map fpOf = _ at hv2
    rw [hv2, hoff, gotAt_two_off hn]; rfl

theorem coordinator_sums_off_q (ht : Ok t) (B : Party G → Message G) (e : Bool) {j : Party G} (hj : j ∈ t.parties) (hn : j ∉ holders t e)
    {lay : packed.sums.Layout} (hlay : SumsIs lay (sPts t) ((holders t e).map G.point) (degree t e) (Packed.width t) (count t e).2)
    (hct : (count t e).2 ≤ 2 ^ 26) (told_all : Slice U32) (hgood : ∀ a ∈ told_all.val, FqOk a) (seat : U8) (hseat : seat.val = G.point j) :
    packed.sums.Layout.sums field.Fq.Insts.Moulin_majority_fullFieldScalar lay seat told_all ⦃ v => (∀ a ∈ v.val, FqOk a) ∧
      v.val.map fqOf = (gotAt t j 2 (e, true, (count t e).2)).map fun n => (outputs t (fun i => heard t B i e j) n).2 ⦄ := by
  have hb := bounds ht
  have hsc := seat_counts ht
  have hdg : degree t e ≤ 255 := by
    cases e <;> simp only [degree, if_true, if_false, Bool.false_eq_true] <;> (try unfold deg) <;> omega
  have hpm : G.point j ∉ (holders t e).map G.point := by
    intro h; obtain ⟨y, hy, hye⟩ := List.mem_map.1 h
    exact hn (point_injOn_old ht (seats_sub e (List.mem_toFinset.2 hy)) hj hye ▸ hy)
  have hoff : openD ((holders t e).map G.point) (degree t e) (dealingsN (Packed.width t) (count t e).2) (G.point j) = [] := by
    unfold openD; rw [if_neg hpm]
  refine spec_mono (layout_sums_spec fqLaws hlay (fits_of ht e hct) (distinct_sPts ht q (by norm_num [q])) hdg hb.1
    seat told_all hgood ?hl ?hout) fun v ⟨hv1, hv2⟩ => ⟨hv1, ?_⟩
  case hl =>
    intro i hi g _ htd
    exfalso
    have hsl : (sPts t).length = t.partyList.length := by simp [sPts, holders, Task.partyList]
    have hi' : i < t.partyList.length := by omega
    have hpt : (sPts t).getD i 0 = G.point (t.partyList[i]) := by
      rw [List.getD_eq_getElem _ _ (by omega)]; simp [sPts, holders, Task.partyList]
    have hio : t.partyList[i] ∈ t.parties := (Finset.mem_sort _).1 (List.getElem_mem hi')
    rw [hseat, hpt, toldN_mem t ht e hio hj] at htd
    exact hn (List.mem_rotate.1 (List.mem_of_mem_take (told_sub e _ g htd)))
  case hout => rw [hseat, hoff]; simp
  · simp only [hseat] at hv2
    change v.val.map fqOf = _ at hv2
    rw [hv2, hoff, gotAt_two_off hn]; rfl

theorem coordinator_sums_pj (ht : Ok t) (B : Party G → Message G) (e : Bool) {j : Party G} (hj : j ∈ t.parties)
    {lay : packed.sums.Layout} (hlay : SumsIs lay (sPts t) ((holders t e).map G.point) (degree t e) (Packed.width t) (count t e).1)
    (hct : (count t e).1 ≤ 2 ^ 26) (told_all : Slice U64)
    (htold : told_all.val.map fpOf = (toldValues t (fun i => some (B i)) (e, false, (count t e).1)).map (·.1))
    (hgood : ∀ a ∈ told_all.val, FpOk a) (seat : U8) (hseat : seat.val = G.point j) :
    packed.sums.Layout.sums field.Fp.Insts.Moulin_majority_fullFieldScalar lay seat told_all ⦃ v => (∀ a ∈ v.val, FpOk a) ∧
      v.val.map fpOf = (gotAt t j 2 (e, false, (count t e).1)).map fun n => (outputs t (fun i => heard t B i e j) n).1 ⦄ := by
  by_cases hm : j ∈ holders t e
  · obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hm
    exact coordinator_sums_p ht B e hp hlay told_all htold hgood seat hseat
  · exact coordinator_sums_off_p ht B e hj hm hlay hct told_all hgood seat hseat

theorem coordinator_sums_qj (ht : Ok t) (B : Party G → Message G) {j : Party G} (hj : j ∈ t.parties)
    {lay : packed.sums.Layout} (hlay : SumsIs lay (sPts t) ((holders t true).map G.point) (degree t true) (Packed.width t) (count t true).2)
    (hct : (count t true).2 ≤ 2 ^ 26) (told_all : Slice U32)
    (htold : told_all.val.map fqOf = (toldValues t (fun i => some (B i)) (true, true, (count t true).2)).map (·.2))
    (hgood : ∀ a ∈ told_all.val, FqOk a) (seat : U8) (hseat : seat.val = G.point j) :
    packed.sums.Layout.sums field.Fq.Insts.Moulin_majority_fullFieldScalar lay seat told_all ⦃ v => (∀ a ∈ v.val, FqOk a) ∧
      v.val.map fqOf = (gotAt t j 2 (true, true, (count t true).2)).map fun n => (outputs t (fun i => heard t B i true j) n).2 ⦄ := by
  by_cases hm : j ∈ holders t true
  · obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hm
    exact coordinator_sums_q ht B hp hlay told_all htold hgood seat hseat
  · exact coordinator_sums_off_q ht B true hj hm hlay hct told_all hgood seat hseat
end Refine.MoulinMajorityFull.Packed
