import Refine.MoulinMajorityFull.Proof.PackedCoverGame
import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.PackedDealRunDefs
import Refine.MoulinMajorityFull.Proof.PackedDealRunRowKeys
import Refine.MoulinMajorityFull.Proof.PackedDealRunTell
import Refine.MoulinMajorityFull.Proof.PackedShapeSlots
import Refine.MoulinMajorityFull.Proof.PackedShapeUnits
import Moulin.Proof.Chain.GateInst
open Common Moulin MoulinMajority MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem distinct_pts {t : MoulinMajority.Task G} (ht : Ok t) (b : Bool) {m : ℕ} (hm : 256 < m) :
    Distinct m ((holders t b).map G.point) := by
  unfold Distinct
  have hle : ∀ y ∈ (0 :: (holders t b).map G.point), y < m := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · omega
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; have := point_le ht.setup j; omega
  have hnd : (0 :: (holders t b).map G.point).Nodup := by
    refine List.nodup_cons.2 ⟨fun h => ?_, pts_nodup ht b⟩
    obtain ⟨j, -, e⟩ := List.mem_map.1 h; have := point_le ht.setup j; omega
  refine hnd.map_on fun a ha c hc e => ?_
  have h1 := hle a ha; have h2 := hle c hc
  have := congrArg ZMod.val e
  rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this

omit X in
theorem party_old {x : link.Link} {H : Here G} {s : Stage} (ht : Ok H.l.task) (hx : LinkIs x H s) :
    H.l.party ∈ H.l.task.parties ∧ ∃ h : x.place.val < H.l.task.partyList.length, H.l.task.partyList[x.place.val] = H.l.party := by
  obtain ⟨hpl, hseat⟩ := place_of hx
  have hall := packed_allParties ht
  have hpl' : x.place.val < H.l.task.partyList.length := by rw [← hall]; exact hpl
  refine ⟨?_, hpl', by simpa [hall] using hseat⟩
  have : H.l.task.partyList[x.place.val] ∈ H.l.task.partyList := List.getElem_mem _
  rw [show H.l.task.partyList[x.place.val] = H.l.party by simpa [hall] using hseat] at this
  simpa [Task.partyList] using this

omit X in
theorem flatMap_blocks_length {α β : Type} (L : List α) (F : ℕ → α → β) (D : ℕ) :
    ((List.range D).flatMap (fun g => L.map (F g))).length = L.length * D := by
  induction D with
  | zero => simp
  | succ D ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [Nat.mul_succ]

omit X in
theorem flatMap_blocks_getD {α β : Type} (L : List α) (F : ℕ → α → β) (d : β) :
    ∀ (D g s : ℕ), g < D → (hs : s < L.length) →
      ((List.range D).flatMap (fun g => L.map (F g))).getD (L.length * g + s) d = F g L[s] := by
  have hlen : ∀ D, ((List.range D).flatMap (fun g => L.map (F g))).length = L.length * D := by
    intro D; induction D with
    | zero => simp
    | succ D ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [Nat.mul_succ]
  intro D
  induction D with
  | zero => intro g s hg; omega
  | succ D ih =>
    intro g s hg hs
    rw [List.range_succ, List.flatMap_append]
    by_cases hgD : g < D
    · have hi : L.length * g + s < ((List.range D).flatMap (fun g => L.map (F g))).length := by
        rw [hlen]; have := Nat.mul_le_mul_left L.length (show g + 1 ≤ D by omega); rw [Nat.mul_add, Nat.mul_one] at this; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD, ih g s hgD hs]
    · have e : g = D := by omega
      subst e
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]
      simp [List.getElem?_eq_getElem hs]

omit X in
theorem othersS_erase {t : MoulinMajority.Task G} (b : Bool) (i : Party G) : othersS t b i = (holders t b).erase i := by
  rw [(Packed.seats_nodup (t := t) b).erase_eq_filter i]
  unfold othersS; apply List.filter_congr; intro y _; by_cases h : y = i <;> simp [h]

omit X in
theorem othersS_length {t : MoulinMajority.Task G} (b : Bool) {i : Party G} (hmem : i ∈ holders t b) :
    (othersS t b i).length = (holders t b).length - 1 := by
  have e := (Packed.seats_nodup (t := t) b).erase_eq_filter i
  have e2 : (holders t b).filter (fun y => y != i) = othersS t b i := by
    unfold othersS; apply List.filter_congr; intro y _; by_cases h : y = i <;> simp [h]
  rw [← e2, ← e, List.length_erase_of_mem hmem]

omit X in
theorem toldAt_le_count {t : MoulinMajority.Task G} (ht : Ok t) (i : Party G) (b q : Bool) (c : ℕ) :
    (MoulinMajority.toldAt t i (b, q, c)).length ≤ c + Packed.width t := by
  have hw := (bounds ht).1
  rw [toldAt_length]
  have hg : ∀ g ∈ range (ceilDiv c (Packed.width t)), (toldParties t b i g).length ≤ Packed.width t := by
    intro g _
    rw [told_length]
    have : (openParties t b g).length ≤ Packed.width t := by
      unfold openParties
      rw [List.length_take]
      have hs := seat_counts ht
      have : (holders t b).length - degree t b - 1 ≤ Packed.width t := by
        rw [seats_length]; unfold degree Packed.width deg
        have := hs.2.2.2.2.2.2.1
        cases b <;> simp <;> omega
      omega
    omega
  calc ∑ g ∈ range (ceilDiv c (Packed.width t)), (toldParties t b i g).length
      ≤ ∑ g ∈ range (ceilDiv c (Packed.width t)), Packed.width t := Finset.sum_le_sum hg
    _ = ceilDiv c (Packed.width t) * Packed.width t := by simp
    _ ≤ c + Packed.width t := by rw [Nat.mul_comm]; exact width_per_le _ _ hw

omit X in
theorem coverings_le' {t : MoulinMajority.Task G} (ht : Ok t) : coverDealings t ≤ 1300000 := by
  have hb := bounds ht
  have hB : polysPerVector t ≤ 11 * 128 * 32 := by
    show 11 * polysPerUnit t * t.attempts ≤ 11 * 128 * 32
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hb.2.2.2.2.2.2.2.1) hb.2.2.2.2.2.2.2.2.2.2.1
  have := per_le_self (start t 12) (Packed.width t) hb.1
  have := mixing_le ht
  have := tied_le ht
  have := hb.2.2.2.2.2.2.2.2.2.2.2
  unfold coverDealings; rw [start_twelve] at *; omega

omit X in
theorem ties_words {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} (ties : alloc.vec.Vec field.Fp) (hk : 0 < t.slots)
    (h1 : ties.val.length = t.slots * coverDealings t)
    (h3 : ∀ g < coverDealings t, ∀ s < t.slots, fpAt ties.val (t.slots * g + s) = tie t i o g s) :
    wordsP ties = (List.range (t.slots * coverDealings t)).map (fun e => tie t i o (e / t.slots) (e % t.slots)) := by
  apply List.ext_getElem (by simp [wordsP, h1])
  intro e _ h2
  simp only [List.length_map, List.length_range] at h2
  have hq : e / t.slots < coverDealings t := Nat.div_lt_of_lt_mul h2
  have := h3 (e / t.slots) hq (e % t.slots) (Nat.mod_lt _ hk)
  rw [Nat.div_add_mod] at this
  unfold fpAt at this
  rw [List.getD_eq_getElem _ _ (by simp [h1]; exact h2)] at this
  simp only [wordsP, List.getElem_map, List.getElem_range]
  rw [← this]; simp

omit X in
theorem residues_fp {α : Type} (v : alloc.vec.Vec field.Fp) (L : List α) (f : α → Fp) (h : v.val.map fpOf = L.map f) :
    Bits.residues fpLaws (alloc.vec.Vec.deref v).val = L.map (fun y => (f y).val) := by
  rw [show (alloc.vec.Vec.deref v).val = v.val by simp [alloc.vec.Vec.deref]]; unfold Bits.residues
  rw [show (fun a => (fpLaws.val a).val) = ZMod.val ∘ fpOf from rfl, ← List.map_map, h, List.map_map]; rfl

omit X in
theorem residues_fq {α : Type} (v : alloc.vec.Vec field.Fq) (L : List α) (f : α → Fq) (h : v.val.map fqOf = L.map f) :
    Bits.residues fqLaws (alloc.vec.Vec.deref v).val = L.map (fun y => (f y).val) := by
  rw [show (alloc.vec.Vec.deref v).val = v.val by simp [alloc.vec.Vec.deref]]; unfold Bits.residues
  rw [show (fun a => (fqLaws.val a).val) = ZMod.val ∘ fqOf from rfl, ← List.map_map, h, List.map_map]; rfl

omit X in
theorem own_poly_fst {t : MoulinMajority.Task G} (ht : Ok t) (b : Bool) {i : Party G} (hi : i ∈ t.parties) (o : PartyState G)
    (own : alloc.vec.Vec field.Fp) (rows : ℕ → ℕ → ZMod Moulin.P)
    (hrows : ∀ k (hk : k < (othersS t b i).length), ∀ g < ceilDiv (count t b).1 (Packed.width t),
      rows k g = (nth ((o.streams ((othersS t b i)[k])).1 (.point b)) g).1)
    (h : own.val.map fpLaws.val = (List.range (ceilDiv (count t b).1 (Packed.width t))).map fun g =>
      polyZ ((holders t b).map G.point) (degree t b) (G.point i) rows g
        (if G.point i ∈ (holders t b).map G.point then (G.point i : ZMod Moulin.P) else 0)) :
    wordsP own = (List.range (dealingsN (Packed.width t) (count t b).1)).map fun g => (Packed.poly t i o b (dealOwnAt t i b) g).1 := by
  rw [dealingsN_pos (bounds ht).1]
  show own.val.map fpLaws.val = _
  rw [h]
  refine List.map_congr_left fun g hg => ?_
  rw [own_point_cast ht b hi]
  exact tell_poly_fst ht b hi o _ _ hrows (List.mem_range.1 hg) _

omit X in
theorem own_poly_snd {t : MoulinMajority.Task G} (ht : Ok t) (b : Bool) {i : Party G} (hi : i ∈ t.parties) (o : PartyState G)
    (own : alloc.vec.Vec field.Fq) (rows : ℕ → ℕ → ZMod q)
    (hrows : ∀ k (hk : k < (othersS t b i).length), ∀ g < ceilDiv (count t b).2 (Packed.width t),
      rows k g = (nth ((o.streams ((othersS t b i)[k])).1 (.point b)) g).2)
    (h : own.val.map fqLaws.val = (List.range (ceilDiv (count t b).2 (Packed.width t))).map fun g =>
      polyZ ((holders t b).map G.point) (degree t b) (G.point i) rows g
        (if G.point i ∈ (holders t b).map G.point then (G.point i : ZMod q) else 0)) :
    wordsQ own = (List.range (dealingsN (Packed.width t) (count t b).2)).map fun g => (Packed.poly t i o b (dealOwnAt t i b) g).2 := by
  rw [dealingsN_pos (bounds ht).1]
  show own.val.map fqLaws.val = _
  rw [h]
  refine List.map_congr_left fun g hg => ?_
  rw [own_point_cast ht b hi]
  exact tell_poly_snd ht b hi o _ _ hrows (List.mem_range.1 hg) _

omit X in
theorem cover_in {t : MoulinMajority.Task G} (_ht : Ok t) {i : Party G} (hi : i ∈ t.parties) (o : PartyState G) (zc ties slots : alloc.vec.Vec field.Fp)
    (hzc1 : zc.val.length = coverDealings t * (othersS t false i).length)
    (hzc3 : ∀ k (hk : k < (othersS t false i).length), ∀ g < coverDealings t,
      (zc.val.map fpOf).getD (coverDealings t * k + g) 0 = (nth (arcOf o true ((othersS t false i)[k]) (.deal false)) g).1)
    (ht3 : ∀ g < coverDealings t, ∀ s < t.slots, fpAt ties.val (t.slots * g + s) = tie t i o g s)
    (hsl2 : slots.val.map fpOf = slotPtsM Moulin.P t.slots) :
    CoverIn t i o (coverDealings t) (zc.val.map fpLaws.val) (ties.val.map fpLaws.val) (slots.val.map fpLaws.val) := by
  have hothl := othersS_length (t := t) false (show i ∈ holders t false by simp [holders, hi])
  refine ⟨fun a ha g hg => ?_, ?_, fun g hg s hs => ?_, ?_⟩
  · have ha' : a < (othersS t false i).length := by rw [hothl]; exact ha
    show (zc.val.map fpOf).getD _ 0 = _
    rw [hzc3 a ha' g hg, ← othersS_erase, List.getD_eq_getElem _ _ ha']
    rfl
  · rw [List.length_map, hzc1, hothl, Nat.mul_comm]
  · have := ht3 g hg s hs; unfold fpAt at this; exact this
  · rw [show slots.val.map fpLaws.val = slots.val.map fpOf from rfl, hsl2]; rfl

omit X in
theorem res_fp (l : List field.Fp) : ∀ y ∈ Bits.residues fpLaws l, y < 2 ^ 44 := by
  intro y hy; simp only [Bits.residues, List.mem_map] at hy; obtain ⟨a, -, rfl⟩ := hy
  exact (ZMod.val_lt _).trans (by norm_num [Moulin.P])
omit X in
theorem res_fq (l : List field.Fq) : ∀ y ∈ Bits.residues fqLaws l, y < 2 ^ 23 := by
  intro y hy; simp only [Bits.residues, List.mem_map] at hy; obtain ⟨a, -, rfl⟩ := hy
  exact (ZMod.val_lt _).trans (by norm_num [q])

omit X in
theorem entry_forms_fit {t : MoulinMajority.Task G} (ht : Ok t) (i : Party G) {f0 f1 f2 f3 : wire.Vector}
    (q0 : VecIs f0 (false, (MoulinMajority.toldAt t i (false, false, (count t false).1)).length))
    (q1 : VecIs f1 (false, (MoulinMajority.toldAt t i (true, false, (count t true).1)).length))
    (q2 : VecIs f2 (true, (MoulinMajority.toldAt t i (true, true, (count t true).2)).length))
    (q3 : VecIs f3 (false, (t.slots - 1) * coverDealings t)) :
    ∀ v ∈ [f0, f1, f2, f3], v.count.val ≤ 62 * 1300000 ∧ v.bits.val ≤ 44 := by
  have hb := bounds ht
  have hcn := counts_le ht
  have hx0 := toldAt_le_count ht i false false (count t false).1
  have hx1 := toldAt_le_count ht i true false (count t true).1
  have hx2 := toldAt_le_count ht i true true (count t true).2
  have hc3 : (t.slots - 1) * coverDealings t ≤ 62 * 1300000 := Nat.mul_le_mul (by have := hb.2.2.2.2.2.1; omega) (coverings_le' ht)
  have hw := hb.2.1
  intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨by rw [q0.1]; omega, by rw [q0.2.1]; simp [MoulinMajority.width]⟩
  · exact ⟨by rw [q1.1]; omega, by rw [q1.2.1]; simp [MoulinMajority.width]⟩
  · exact ⟨by rw [q2.1]; omega, by rw [q2.2.1]; simp [MoulinMajority.width]⟩
  · exact ⟨by rw [q3.1]; exact hc3, by rw [q3.2.1]; simp [MoulinMajority.width]⟩

omit X in
theorem pairs_len_le {t : MoulinMajority.Task G} (ht : Ok t) (side : quorum.Side) (hs : side = .Old ∨ side = .Signers) (me : ℕ)
    (p : List (Array Usize 2#usize)) (hp : p.map pairOf = pairsN (placesOf t side).1 (placesOf t side).2 me true) :
    p.length ≤ 128 := by
  have := congrArg List.length hp; simp only [List.length_map, pairsN] at this
  rw [this]
  have hb := (bounds ht).2.2.1
  have := signers_le t
  have hol : t.partyList.length = #t.parties := by simp [Task.partyList]
  refine (List.length_filter_le _ _).trans ?_
  rcases hs with rfl | rfl <;> simp [placesOf, Task.partyList] at this ⊢ <;> omega

omit X in
theorem degrees_le {t : MoulinMajority.Task G} (ht : Ok t) : deg t ≤ 255 ∧ t.f ≤ 255 := by
  have := seat_counts ht; exact ⟨by show t.f + t.slots - 1 ≤ 255; omega, by omega⟩
end Refine.MoulinMajorityFull.Packed
