import Refine.MoulinMajorityFull.Proof.PackedDealCoordinatorEntry
import Refine.MoulinMajorityFull.Proof.PackedDealCoordinatorSumsPart
open Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {t : MoulinMajority.Task G}

@[step] theorem decoded_room_spec (hw64 : System.Platform.numBits = 64) (ht : Ok t) {x : packed.deal.PackedDeals}
    (hx : DealsIs x t) :
    packed.deal.Decoded.room x ⦃ deg => DecodedIs deg t (fun _ => none) ⦄ := by
  have hsl : x.parties.val.length = t.partyList.length := by
    have := congrArg List.length hx.parties; simpa [sPts, holders, Task.partyList] using this
  unfold packed.deal.Decoded.room
  have h0 : (Array.repeat 4#usize 0#usize).val.map (·.val) = countsUpTo t 0 := by simp [countsUpTo, Array.repeat]
  step with room_outer_spec hw64 ht hx { start := 0#usize, «end» := alloc.vec.Vec.len x.parties } (by simp [hsl]) (by simp)
    _ h0 as ⟨cs, hcs⟩
  have hcl : cs.val.length = 4 := by
    have h := congrArg List.length hcs; rw [List.length_map] at h; rw [h]; simp [countsUpTo]
  step with Array.index_usize_spec cs 0#usize (by simp [hcl]) as ⟨c0, hc0⟩
  step with Array.index_usize_spec cs 1#usize (by simp [hcl]) as ⟨c1, hc1⟩
  step with Array.index_usize_spec cs 2#usize (by simp [hcl]) as ⟨c2, hc2⟩
  step with Array.index_usize_spec cs 3#usize (by simp [hcl]) as ⟨c3, hc3⟩
  step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO c0 rfl as ⟨v0, ev0, _⟩
  step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO c1 rfl as ⟨v1, ev1, _⟩
  step with alloc.vec.from_elem_spec field.Fq.Insts.CoreCloneClone field.Fq.ZERO c2 rfl as ⟨v2, ev2, _⟩
  step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO c3 rfl as ⟨v3, ev3, _⟩
  have e (v : ℕ) (hv : v < 4) (c : Usize) (hc : c = cs.val[v]'(by omega)) : c.val = (t.partyList.map fun i => (packCounts t i).getD v 0).sum := by
    rw [← countsUpTo_all t v hv, ← hcs, hc, List.getD_eq_getElem _ _ (by simp [hcl, hv]), List.getElem_map]
  have e0 := e 0 (by omega) c0 hc0
  have e1 := e 1 (by omega) c1 hc1
  have e2 := e 2 (by omega) c2 hc2
  have e3 := e 3 (by omega) c3 hc3
  simp only [packCounts_eq, List.getD_cons_zero, List.getD_cons_succ] at e0 e1 e2 e3
  have hz : fpOf field.Fp.ZERO = 0 ∧ FpOk field.Fp.ZERO := by
    simp [fpOf, FpOk, field.Fp.ZERO]
  have hzq : fqOf field.Fq.ZERO = 0 ∧ FqOk field.Fq.ZERO := by
    simp [fqOf, FqOk, field.Fq.ZERO]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [wordsP, ev0, toldValues_none, e0]; simp [hz.1]
  · rw [wordsP, ev1, toldValues_none, e1]; simp [hz.1]
  · rw [wordsQ, ev2, toldValues_none, e2]; simp [hzq.1]
  · rw [wordsP, ev3, toldCover_none, e3]; simp [hz.1]
  · refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · change w ∈ v0.val at hw; rw [ev0] at hw; rw [List.eq_of_mem_replicate hw]; exact hz.2
    · change w ∈ v1.val at hw; rw [ev1] at hw; rw [List.eq_of_mem_replicate hw]; exact hz.2
    · change w ∈ v2.val at hw; rw [ev2] at hw; rw [List.eq_of_mem_replicate hw]; exact hzq.2
    · change w ∈ v3.val at hw; rw [ev3] at hw; rw [List.eq_of_mem_replicate hw]; exact hz.2

@[step] theorem decode_entry_spec (hw64 : System.Platform.numBits = 64) (ht : Ok t) {x : packed.deal.PackedDeals} (hx : DealsIs x t)
    {B : Party G → Option (Message G)} {d : packed.deal.Decoded} (hd : DecodedIs d t B) (p : Usize) (hp : p.val < t.partyList.length)
    (b : Message G) (bytes : Slice U8) (hb : Rust.bytes bytes.val = entryBytes t (t.partyList[p.val]) b) :
    packed.deal.decode_entry x p bytes d ⦃ d' => DecodedIs d' t (Function.update B (t.partyList[p.val]) (some b)) ⦄ := by
  exact decode_entry_proof hw64 ht hx hd p hp b bytes hb

@[step] theorem sums_part_spec (hw64 : System.Platform.numBits = 64) (ht : Ok t) {x : packed.deal.PackedDeals} (hx : DealsIs x t) {B : Party G → Message G}
    {d : packed.deal.Decoded} (hd : DecodedIs d t (fun i => some (B i))) (part parts : Usize) (hp : part.val < parts.val) :
    packed.deal.sums_part x d part parts ⦃ r => r.1.val.length = t.partyList.length ∧
      (∀ p (h : p < t.partyList.length), (r.1.val[p]?).map (fun v => Rust.bytes v.val) = some (if p % parts.val = part.val then
        (Byte.givenParts t (t.partyList[p]) 2 fun e => outputs t fun i => heard t B i e (t.partyList[p])).flatten else [])) ∧
      wordsP r.2 = coverSums t B part.val parts.val ∧ OkP r.2 ⦄ := by
  exact sums_part_proof hw64 ht hx hd part parts hp
end Refine.MoulinMajorityFull.Packed
