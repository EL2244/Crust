import Refine.MoulinMajorityFull.Proof.PackedDealCoordinatorDecode
import Refine.MoulinMajorityFull.Proof.PackedDealCoordinatorDefs
import Refine.MoulinMajorityFull.Proof.PackedDealCoordinatorList
import Refine.MoulinMajorityFull.Proof.PackedDealCoordinatorLoop
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
variable {G : Setup} {t : MoulinMajority.Task G}

def entryVals (t : MoulinMajority.Task G) (i : Party G) (b : Message G) (v : ℕ) : Vals := ((packing t i 2 b).getD v ((false, 0), 0)).2

theorem packing_length (i : Party G) (b : Message G) : (packing t i 2 b).length = 4 := by
  have := congrArg List.length (packing_two_forms t i b); simpa using this

theorem entryBytes_eq (i : Party G) (b : Message G) : entryBytes t i b =
    ((List.range 4).map fun v => MoulinMajority.pack [((packing t i 2 {}).map (·.1)).getD v (false, 0)] (entryVals t i b v)).flatten := by
  unfold entryBytes
  congr 1

theorem countsUpTo_mono (p q : ℕ) (h : p ≤ q) (v : ℕ) : (countsUpTo t p).getD v 0 ≤ (countsUpTo t q).getD v 0 := by
  by_cases hv : v < 4
  · rw [countsUpTo, countsUpTo, List.getD_eq_getElem _ _ (by simpa using hv), List.getD_eq_getElem _ _ (by simpa using hv),
      List.getElem_map, List.getElem_map, List.getElem_range]
    have e : t.partyList.take q = (t.partyList.take q).take p ++ (t.partyList.take q).drop p := (List.take_append_drop _ _).symm
    rw [e, List.take_take, Nat.min_eq_left h, List.map_append, List.sum_append]
    omega
  · rw [List.getD_eq_default _ _ (by simp [countsUpTo]; omega), List.getD_eq_default _ _ (by simp [countsUpTo]; omega)]

theorem toldValues_len (B : Party G → Option (Message G)) (x : Bool × Bool × ℕ) :
    (toldValues t B x).length = (t.partyList.map fun i => (toldAt t i x).length).sum := by
  simp [toldValues, List.length_flatMap]

theorem countsUpTo_v (p v : ℕ) (hv : v < 4) : (countsUpTo t p).getD v 0 = ((t.partyList.take p).map fun i => (packCounts t i).getD v 0).sum := by
  rw [countsUpTo, List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_range]

theorem range_elim_map {γ} {β : Type} (l : List β) (h : β → Twin) (proj : Twin → γ) :
    (List.range l.length).map (fun e => proj (l[e]?.elim 0 h)) = l.map (fun y => proj (h y)) := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem (by simpa using h1), Option.elim_some]

theorem toldValues_update (B : Party G → Option (Message G)) {p : ℕ} (hp : p < t.partyList.length) (b : Message G) (x : Bool × Bool × ℕ) :
    toldValues t (Function.update B (t.partyList[p]) (some b)) x = (toldValues t B x).setSlice!
      (((t.partyList.take p).map fun i => (toldAt t i x).length).sum) ((toldAt t (t.partyList[p]) x).map fun y => b.deal x.1 y.1 y.2) := by
  unfold toldValues
  have := flatMap_update t.partyList (olds_nodup' t) (fun i => (toldAt t i x).map fun y => (B i).elim 0 fun b => b.deal x.1 y.1 y.2)
    (fun i => (toldAt t i x).map fun y => (Function.update B (t.partyList[p]) (some b) i).elim 0 fun b => b.deal x.1 y.1 y.2) hp
    (fun a _ ha => by simp [Function.update, ha]) (by simp)
  rw [this]
  simp [List.length_flatMap, Function.update]

theorem toldCover_update (B : Party G → Option (Message G)) {p : ℕ} (hp : p < t.partyList.length) (b : Message G) :
    toldCoverValues t (Function.update B (t.partyList[p]) (some b)) = (toldCoverValues t B).setSlice!
      (p * ((t.slots - 1) * coverDealings t)) ((List.range ((t.slots - 1) * coverDealings t)).map fun n => (b.toCoordinator n).1) := by
  unfold toldCoverValues
  have := flatMap_update t.partyList (olds_nodup' t) (fun i => (List.range ((t.slots - 1) * coverDealings t)).map fun n => (B i).elim 0 fun b => (b.toCoordinator n).1)
    (fun i => (List.range ((t.slots - 1) * coverDealings t)).map fun n => (Function.update B (t.partyList[p]) (some b) i).elim 0 fun b => (b.toCoordinator n).1) hp
    (fun a _ ha => by simp [Function.update, ha]) (by simp)
  rw [this]
  simp [List.length_flatMap, Function.update, Nat.min_eq_left hp.le]

variable [X : MoulinMajority.Rust.Ext]

theorem decode_entry_proof (hw64 : System.Platform.numBits = 64) (ht : Ok t) {x : packed.deal.PackedDeals} (hx : DealsIs x t)
    {B : Party G → Option (Message G)} {d : packed.deal.Decoded} (hd : DecodedIs d t B) (p : Usize) (hp : p.val < t.partyList.length)
    (b : Message G) (bytes : Slice U8) (hb : Rust.bytes bytes.val = entryBytes t (t.partyList[p.val]) b) :
    packed.deal.decode_entry x p bytes d ⦃ d' => DecodedIs d' t (Function.update B (t.partyList[p.val]) (some b)) ⦄ := by
  have hmax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw64]
  have hsl : x.parties.val.length = t.partyList.length := by
    have := congrArg List.length hx.parties; simpa [sPts, holders, Task.partyList] using this
  unfold packed.deal.decode_entry
  have h0 : (Array.repeat 4#usize 0#usize).val.map (·.val) = countsUpTo t 0 := by simp [countsUpTo, Array.repeat]
  step with decode_outer_spec hw64 ht hx { start := 0#usize, «end» := p } (by simp; omega) (by simp) _ h0 as ⟨dl, starts1, hdl, hst1⟩
  subst hdl
  step as ⟨s8, hs8⟩
  have hseat : s8.val = G.point (t.partyList[p.val]) := by
    have e := congrArg (fun l => l[p.val]?) hx.parties
    simp only [List.getElem?_map, sPts] at e
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simpa [holders, Task.partyList] using hp)] at e
    simp only [Option.map_some, Option.some.injEq] at e
    rw [hs8, e]; rfl
  have hmem : t.partyList[p.val] ∈ t.parties := (Finset.mem_sort _).1 (List.getElem_mem hp)
  step with entries_form_spec ht hx hmem s8 hseat as ⟨form, hform⟩
  have hfl : form.val.length = 4 := by have := hform.length_eq; rw [this, packing_two_forms]; rfl
  have hc := counts_le ht
  have hroom : ∀ v < 4, (countsUpTo t p.val).getD v 0 + (packCounts t (t.partyList[p.val])).getD v 0 ≤
      (countsUpTo t t.partyList.length).getD v 0 := by
    intro v hv
    have := countsUpTo_mono (t := t) (p.val + 1) t.partyList.length (by omega) v
    rw [countsUpTo_succ t hp, List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_range] at this
    exact this
  have hall : ∀ x : Bool × Bool × ℕ, (t.partyList.map fun i => (toldAt t i x).length).sum =
      ((t.partyList.take t.partyList.length).map fun i => (toldAt t i x).length).sum := by intro x; rw [List.take_length]
  have hpc : ∀ v < 4, (packCounts t (t.partyList[p.val])).getD v 0 = (((packing t (t.partyList[p.val]) 2 {}).map (·.1)).getD v (false, 0)).2 := by
    intro v hv; unfold packCounts
    rw [List.getD_eq_getElem _ _ (by simp [packing_length]; omega), List.getD_eq_getElem _ _ (by simp [packing_length]; omega)]
    simp
  have hE : EntryAt form bytes starts1 d ((packing t (t.partyList[p.val]) 2 {}).map (·.1)) (entryVals t (t.partyList[p.val]) b)
      (countsUpTo t p.val) := by
    refine ⟨hform, by rw [packing_two_forms]; rfl, hb.trans (entryBytes_eq _ b), hst1, ?_, ?_⟩
    · have l0 := congrArg List.length hd.plain; have l1 := congrArg List.length hd.kept
      have l2 := congrArg List.length hd.kept_q; have l3 := congrArg List.length hd.told
      simp only [wordsP, wordsQ, List.length_map, toldValues_len, toldCoverValues, List.length_flatMap, List.length_range] at l0 l1 l2 l3
      have r0 := hroom 0 (by norm_num); have r1 := hroom 1 (by norm_num); have r2 := hroom 2 (by norm_num); have r3 := hroom 3 (by norm_num)
      rw [← hpc 0 (by norm_num), ← hpc 1 (by norm_num), ← hpc 2 (by norm_num), ← hpc 3 (by norm_num)]
      simp only [countsUpTo_v _ _ (show 0 < 4 by norm_num), countsUpTo_v _ _ (show 1 < 4 by norm_num),
        countsUpTo_v _ _ (show 2 < 4 by norm_num), countsUpTo_v _ _ (show 3 < 4 by norm_num), packCounts_eq, List.take_length,
        List.getD_cons_zero, List.getD_cons_succ] at r0 r1 r2 r3 ⊢
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp_all
    · have e := congrArg List.length hb
      rw [bytes_length, entryBytes, List.length_flatten, List.map_map] at e
      rw [e]
      have hb' := bounds ht
      have pl (c : ℕ) (hcc : c ≤ 2 ^ 26) (y1 y2 : Bool) : (toldAt t (t.partyList[p.val]) (y1, y2, c)).length ≤ 128 * 2 ^ 26 :=
        (toldAt_len_le ht _ _).trans (Nat.mul_le_mul_left _ ((per_le_self _ _ hb'.1).trans hcc))
      have h3 : (t.slots - 1) * coverDealings t ≤ 62 * 2 ^ 21 := Nat.mul_le_mul (by have := hb'.2.2.2.2.2.1; omega) (coverings_le ht)
      have := pl _ hc.1 false false; have := pl _ hc.2.1 true false; have := pl _ hc.2.2.1 true true
      rw [show (packing t (t.partyList[p.val]) 2 b).map (List.length ∘ fun z => MoulinMajority.pack [z.1] z.2) =
        ((packing t (t.partyList[p.val]) 2 b).map (·.1)).map (fun f => Form.size [f]) by
          simp only [List.map_map]; apply List.map_congr_left; intro z _; exact Byte.pack_length _ _, packing_two_forms]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Form.size, MoulinMajority.width, Bool.false_eq_true, if_false, if_true]
      omega
  step with decode_loop1_spec hw64 hE { start := 0#usize, «end» := alloc.vec.Vec.len form } (by simp [hfl]) (by simp) d 0#usize
    (by simp [LoopInv, PartsInv]) as ⟨d', hd'⟩
  simp only [PartsInv] at hd'
  norm_num at hd'
  obtain ⟨⟨W0, e0, o0, q0⟩, ⟨W1, e1, o1, q1⟩, ⟨W2, e2, o2, q2⟩, ⟨W3, e3, o3, q3⟩⟩ := hd'
  have hs0 := countsUpTo_v (t := t) p.val 0 (by norm_num)
  have hs1 := countsUpTo_v (t := t) p.val 1 (by norm_num)
  have hs2 := countsUpTo_v (t := t) p.val 2 (by norm_num)
  have hs3 := countsUpTo_v (t := t) p.val 3 (by norm_num)
  simp only [packCounts_eq, List.getD_cons_zero, List.getD_cons_succ] at hs0 hs1 hs2 hs3
  rw [List.getD_eq_getElem?_getD] at hs0 hs1 hs2 hs3
  have hv : ∀ (x : Bool × Bool × ℕ) (v : ℕ) (hx : (packing t (t.partyList[p.val]) 2 b).getD v ((false, 0), 0) =
      ((x.2.1, (toldAt t (t.partyList[p.val]) x).length), fun e => (toldAt t (t.partyList[p.val]) x)[e]?.elim 0 fun y => b.deal x.1 y.1 y.2)),
      entryVals t (t.partyList[p.val]) b v = fun e => (toldAt t (t.partyList[p.val]) x)[e]?.elim 0 fun y => b.deal x.1 y.1 y.2 := by
    intro x v hx; unfold entryVals; rw [hx]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show d'.plain.val.map fpOf = _
    rw [q0, List.map_setSlice!, toldValues_update B hp b, List.map_setSlice!]
    have := hd.plain; unfold wordsP at this; rw [this, e0, hs0]
    congr 1
    unfold valsP; rw [hv (false, false, (count t false).1) 0 (by simp [packing, vectors_two])]
    simp only [packing_two_forms, List.getD_cons_zero, List.map_map]
    exact range_elim_map _ _ (·.1)
  · show d'.kept.val.map fpOf = _
    rw [q1, List.map_setSlice!, toldValues_update B hp b, List.map_setSlice!]
    have := hd.kept; unfold wordsP at this; rw [this, e1, hs1]
    congr 1
    unfold valsP; rw [hv (true, false, (count t true).1) 1 (by simp [packing, vectors_two])]
    simp only [packing_two_forms, List.getD_cons_succ, List.getD_cons_zero, List.map_map]
    exact range_elim_map _ _ (·.1)
  · show d'.kept_q.val.map fqOf = _
    rw [q2, List.map_setSlice!, toldValues_update B hp b, List.map_setSlice!]
    have := hd.kept_q; unfold wordsQ at this; rw [this, e2, hs2]
    congr 1
    unfold valsQ; rw [hv (true, true, (count t true).2) 2 (by simp [packing, vectors_two])]
    simp only [packing_two_forms, List.getD_cons_succ, List.getD_cons_zero, List.map_map]
    exact range_elim_map _ _ (·.2)
  · show d'.told.val.map fpOf = _
    rw [q3, List.map_setSlice!, toldCover_update B hp b]
    have := hd.told; unfold wordsP at this; rw [this, e3, hs3]
    congr 1
    simp only [List.map_const', List.sum_replicate, List.length_take, smul_eq_mul]
    first | (simp; left; omega) | (simp; omega) | omega
  · have mem : ∀ {α : Type} {l s : List α} {i : ℕ} {a : α}, a ∈ l.setSlice! i s → a ∈ l ∨ a ∈ s := by
      intro α l s i a h
      simp only [List.setSlice!, List.mem_append] at h
      rcases h with (h | h) | h
      · exact .inl (List.mem_of_mem_take h)
      · exact .inr (List.mem_of_mem_take h)
      · exact .inl (List.mem_of_mem_drop h)
    obtain ⟨k0, k1, k2, k3⟩ := hd.ok
    refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · rw [q0] at hw; rcases mem hw with h | h; exacts [k0 w h, o0 w h]
    · rw [q1] at hw; rcases mem hw with h | h; exacts [k1 w h, o1 w h]
    · rw [q2] at hw; rcases mem hw with h | h; exacts [k2 w h, o2 w h]
    · rw [q3] at hw; rcases mem hw with h | h; exacts [k3 w h, o3 w h]
end Refine.MoulinMajorityFull.Packed
