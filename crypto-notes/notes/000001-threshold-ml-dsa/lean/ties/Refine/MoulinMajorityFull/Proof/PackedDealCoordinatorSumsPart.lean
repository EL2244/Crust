import Refine.MoulinMajorityFull.Proof.PackedDealCoordinatorSumsLoop
open Moulin MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
variable {G : Setup} {t : MoulinMajority.Task G}

theorem toldCover_at (B : Party G → Message G) {a : ℕ} (ha : a < t.partyList.length) {m : ℕ} (hm : m < (t.slots - 1) * coverDealings t) :
    (toldCoverValues t (fun i => some (B i))).getD ((t.slots - 1) * coverDealings t * a + m) 0 = ((B (t.partyList[a])).toCoordinator m).1 := by
  unfold toldCoverValues
  have := flatMap_at t.partyList (fun i => (List.range ((t.slots - 1) * coverDealings t)).map fun n => (some (B i)).elim 0 fun b => (b.toCoordinator n).1) ha (k := m)
  simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul, List.length_take,
    Nat.min_eq_left ha.le, if_pos hm] at this
  rw [List.getD_eq_getElem?_getD, show (t.slots - 1) * coverDealings t * a + m = a * ((t.slots - 1) * coverDealings t) + m by ring, this]
  simp [hm]

variable [X : MoulinMajority.Rust.Ext]

set_option maxHeartbeats 1000000 in
theorem sums_part_proof (hw64 : System.Platform.numBits = 64) (ht : Ok t) {x : packed.deal.PackedDeals} (hx : DealsIs x t)
    {B : Party G → Message G} {d : packed.deal.Decoded} (hd : DecodedIs d t (fun i => some (B i))) (part parts : Usize)
    (hp : part.val < parts.val) :
    packed.deal.sums_part x d part parts ⦃ r => r.1.val.length = t.partyList.length ∧
      (∀ p (h : p < t.partyList.length), (r.1.val[p]?).map (fun v => Rust.bytes v.val) = some (if p % parts.val = part.val then
        (Byte.givenParts t (t.partyList[p]) 2 fun e => outputs t fun i => heard t B i e (t.partyList[p])).flatten else [])) ∧
      wordsP r.2 = coverSums t B part.val parts.val ∧ OkP r.2 ⦄ := by
  have hb := bounds ht
  have hc := counts_le ht
  have hsl : x.parties.val.length = t.partyList.length := by
    have := congrArg List.length hx.parties; simpa [sPts, holders, Task.partyList] using this
  have hdr : ∀ {α : Type} (v : alloc.vec.Vec α), (alloc.vec.Vec.deref v).val = v.val := fun v => by simp [alloc.vec.Vec.deref]
  unfold packed.deal.sums_part
  have hpriv : PrivIs t B part.val parts.val 0 (alloc.vec.Vec.with_capacity (alloc.vec.Vec U8) (alloc.vec.Vec.len x.parties)).val :=
    ⟨rfl, fun q _ h => absurd h (Nat.not_lt_zero _)⟩
  step with sums_loop_spec hw64 ht hx hd part parts hp { start := 0#usize, «end» := alloc.vec.Vec.len x.parties } (by simp [hsl])
    (by simp) _ hpriv as ⟨dl, pv, hdl, hpv⟩
  subst hdl
  step with layout_count_spec hx.covers as ⟨cnt, hcnt⟩
  have hcov : dealingsN (Packed.width t) (coverCount t) = coverDealings t := by
    rw [dealingsN, if_neg (by omega), coverings_eq t hb.1]; rfl
  have hk2 : 2 ≤ x.k.val := by rw [hx.k]; exact hb.2.2.2.2.1
  have hk64 : x.k.val ≤ 64 := by rw [hx.k]; have := hb.2.2.2.2.2.1; omega
  have hne : x.parties.val ≠ [] := fun e => by
    have h1 := hsl; rw [e, List.length_nil] at h1; have := (seat_counts ht).2.2.2.1
    simp only [Task.partyList, Finset.length_sort] at h1; omega
  have htl : (alloc.vec.Vec.deref dl.told).val.map fpOf = toldCoverValues t (fun i => some (B i)) := by rw [hdr]; exact hd.told
  have htlen : (alloc.vec.Vec.deref dl.told).val.length = t.partyList.length * ((t.slots - 1) * coverDealings t) := by
    have := congrArg List.length htl; simp [-Rust.deref_val, toldCoverValues, List.length_flatMap] at this; rw [← this]
  step with cover_sums_part_spec hw64 fpLaws (alloc.vec.Vec.deref x.parties) x.width cnt x.k (alloc.vec.Vec.deref dl.told) part parts
    (by rw [hdr, hx.parties, hx.width, hcnt]; exact fits_of ht false hc.2.2.2) (by rw [hdr]; exact hne) (by rw [hx.width]; exact hb.1)
    (by rw [hcnt]; unfold coverCount; rw [start_twelve]
        have : 0 < polysPerVector t := Nat.mul_pos (Nat.mul_pos (by norm_num) hb.2.2.2.2.2.2.1) (by omega)
        omega) hk2 hk64 hp (by rw [hdr]; exact hd.ok.2.2.2)
    (by rw [hdr, htlen, hsl, hx.width, hcnt, hcov, hx.k]) as ⟨v, hvg, hvl, hv⟩
  refine ⟨hpv.1, fun q hq => ?_, ?_, hvg⟩
  · exact hpv.2 q hq hq
  · have hvl' : (v.val.map fpOf).length = t.slots * coverCount t := by rw [List.length_map, hvl, hx.k, hcnt]
    unfold wordsP coverSums
    apply List.ext_getElem (by rw [hvl']; simp)
    intro e h1 h2
    have he : e < x.k.val * cnt.val := by rw [hx.k, hcnt]; rw [hvl'] at h1; exact h1
    have hve := hv e he
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; rw [List.length_map] at h1; exact h1)] at hve
    change (v.val.map fpOf)[e] = _ at hve
    rw [hve]
    simp only [List.getElem_map, List.getElem_range, hx.k, hx.width, hcnt]
    by_cases hs0 : e % t.slots = 0
    · simp [hs0]
    · rw [if_neg hs0, if_neg hs0, outputs_fst, list_sum_index t.partyList (t.partyList[0]'(by rw [← hsl]; exact List.length_pos_of_ne_nil hne))]
      have hsl' : ((alloc.vec.Vec.deref x.parties).val.map (fun x => ((x.val : ℕ) : ZMod P))).length = t.partyList.length := by
        rw [hdr, List.length_map, hsl]
      rw [hsl', Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a ha
      have ha' : a < t.partyList.length := Finset.mem_range.1 ha
      have hpt : ((alloc.vec.Vec.deref x.parties).val.map (fun x => ((x.val : ℕ) : ZMod P))).getD a 0 =
          ((G.point (t.partyList[a]) : ℕ) : ZMod P) := by
        have e := congrArg (fun l => l[a]?) hx.parties
        simp only [List.getElem?_map, sPts] at e
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simpa [holders, Task.partyList] using ha')] at e
        simp only [Option.map_some, Option.some.injEq] at e
        rw [hdr, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, e]; rfl
      have hidx : t.partyList.idxOf (t.partyList[a]) = a := by
        have hq := List.idxOf_lt_length_of_mem (List.getElem_mem ha')
        have e : t.partyList[t.partyList.idxOf (t.partyList[a])] = t.partyList[a] := List.getElem_idxOf hq
        exact (olds_nodup' t).getElem_inj_iff.1 e
      rw [hpt, List.getD_eq_getElem _ _ ha', hidx]
      have hN : e / t.slots < coverCount t := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.mul_comm]; rw [hvl'] at h1; exact h1
      have hND : e / t.slots / Packed.width t < coverDealings t := by
        have hcc : 1 ≤ coverCount t := by
          unfold coverCount; rw [start_twelve]
          have : 0 < polysPerVector t := Nat.mul_pos (Nat.mul_pos (by norm_num) hb.2.2.2.2.2.2.1) (by omega)
          omega
        rw [← hcov, dealingsN_pos hb.1, per_def]
        have h1 : e / t.slots / Packed.width t ≤ (coverCount t - 1) / Packed.width t := Nat.div_le_div_right (by omega)
        have h2 : (coverCount t - 1) / Packed.width t < (coverCount t + Packed.width t - 1) / Packed.width t := by
          rw [show coverCount t + Packed.width t - 1 = (coverCount t - 1) + Packed.width t * 1 by rw [Nat.mul_one]; omega,
            Nat.add_mul_div_left _ _ hb.1]; omega
        omega
      have hs1 : 1 ≤ e % t.slots := by omega
      have hsk : e % t.slots < t.slots := Nat.mod_lt _ (by omega)
      have hm : (t.slots - 1) * (e / t.slots / Packed.width t) + e % t.slots - 1 < (t.slots - 1) * coverDealings t := by
        have : (t.slots - 1) * (e / t.slots / Packed.width t + 1) ≤ (t.slots - 1) * coverDealings t := Nat.mul_le_mul_left _ hND
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      split_ifs with hpa
      · rw [show (t.slots - 1) * dealingsN (Packed.width t) (coverCount t) * a + (t.slots - 1) * (e / t.slots / Packed.width t) + e % t.slots - 1 =
            (t.slots - 1) * coverDealings t * a + ((t.slots - 1) * (e / t.slots / Packed.width t) + e % t.slots - 1) by rw [hcov]; omega]
        rw [show (List.map fpLaws.val (alloc.vec.Vec.deref dl.told).val) = toldCoverValues t (fun i => some (B i)) from htl,
          toldCover_at B ha' hm]
        simp
      · simp
end Refine.MoulinMajorityFull.Packed
