import Refine.GlazeLevers.Proof.Late.Base
/-! # The loops over the partners -/
noncomputable section
namespace Refine.GlazeLevers.Late
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite frame Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Late
open Common (Bytes)
open Glaze (F Four Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs two)
open GlazeJoined (Words Fours Digest Key cut packF unpackF keyOf setting Setting)
open GlazeJoined.Sign (rb slice_range slice_from slice_to vec_range vec_full array_to vec_at vec_mut vec_at' at_map HEAD_val LINK_val le_two two_at four_list four_val
  mapM_snoc mapM_none branch_ok branch_err gd kd zd zn)
open glaze_proof.field (Fp)
open _root_.Refine.GlazeLevers.Sign
open GlazeLasting.Sign (View Asked Taken Run Premises orElse after keep readCall)
open glaze_lasting.error (Abort)
open _root_.Refine.GlazeLasting.Relation (Short)
open GlazeSamples.Score (input InputOk)
open Strings (front)
open MoulinUnaided.Wire (Holding)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false

theorem PROOF_val : sign.PROOF.val = 13 := by simp [sign.PROOF]

variable [Ext]
theorem toward_spec (set : Slice Usize) (place party count : Usize) (h : 0 < set.val.length ∧ place.val < 2 ^ 20 ∧ count.val < 2 ^ 20) :
    sign.steps.toward set place party count ⦃ v => v.val.map (fun y => (y.val[0]!.val, y.val[1]!.val)) = (List.range count.val).map fun i =>
      let j := (nats set.val)[(place.val + 1 + i) % set.val.length]!; (j, if party.val < j then j - 1 else j) ⦄ := by
  have := usize_big
  unfold sign.steps.toward sign.steps.toward_loop
  refine index_loop _ (fun k (v : Vec (Std.Array Usize 2#usize)) => v.val.map (fun y => (y.val[0]!.val, y.val[1]!.val)) = (List.range k).map fun i =>
    let j := (nats set.val)[(place.val + 1 + i) % set.val.length]!; (j, if party.val < j then j - 1 else j)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi nx hv
    have lv : v.val.length = i.val := by simpa using congrArg List.length hv
    simp only [sign.steps.toward_loop.body, nx, bind_tc_ok, lift]
    refine spec_bind (Usize.add_spec (by scalar_tac)) fun a ea => spec_bind (Usize.add_spec (by scalar_tac)) fun c ec =>
      spec_bind (Usize.rem_spec _ (by scalar_tac)) fun d ed => ?_
    have ed : d.val = (place.val + 1 + i.val) % set.val.length := by rw [ed, ec, ea]; simp
    have ld : d.val < set.val.length := ed ▸ Nat.mod_lt _ h.1
    refine spec_bind (Slice.index_usize_spec set d (by simpa using ld)) fun j ej => spec_bind (Usize.sub_spec (by rw [above]; split <;> omega)) fun u eu =>
      spec_bind (alloc.vec.Vec.push_spec v _ (by omega)) fun v' ev => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have ej' : (nats set.val)[(place.val + 1 + i.val) % set.val.length]! = j.val := by rw [← ed, ej]; exact at_map _ _ ld
    have eu : u.val = if party.val < j.val then j.val - 1 else j.val := by rw [above] at eu; split <;> simp_all only [if_true, if_false] <;> omega
    rw [ev, List.map_append, hv, List.range_succ, List.map_append, List.map_singleton, List.map_singleton]
    simp only [ej', ← eu]
    simp
  · intro it it' v nx hv
    simp only [sign.steps.toward_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem add_handed_spec [Streams.Laws] [Beside.Laws] (out : Vec U8) {p π} (hp : PairsIs p π) (place size : Usize) (cx : Digest) (x : Slice (Vec U8))
    (h : size.val = π.set.length ∧ 0 < size.val ∧ place.val < 2 ^ 20 ∧ out.val.length < 2 ^ 17 ∧ x.val.length < 32 ∧ ∀ m ∈ owned x.val, m.length < 2 ^ 15) :
    sign.steps.add_handed out p place size cx x ⦃ r => r.val.length < 2 ^ 22 ∧ text r = text out ++
      (((List.range x.val.length).map fun i => (place.val + 1 + i) % size.val).zip (owned x.val)).flatMap fun (j, m) => frame (π.hand j 13 (bytes cx.val) m) ⦄ := by
  have := usize_big
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  generalize hz : ((List.range x.val.length).map fun i => (place.val + 1 + i) % size.val).zip (owned x.val) = z
  have lz : z.length = x.val.length := by simp [← hz, owned]
  unfold sign.steps.add_handed sign.steps.add_handed_loop
  refine index_loop _ (fun k (r : Vec U8) => r.val.length ≤ 2 ^ 17 + k * 2 ^ 16 ∧ text r = text out ++
    (z.take k).flatMap fun (j, m) => frame (π.hand j 13 (bytes cx.val) m)) _ _ _ _ (by simp) ⟨by simp; omega, by simp⟩ ?_ ?_
  · rintro i it it' v hi nx ⟨lv, hv⟩
    have hi : i.val < x.val.length := by simpa using hi
    simp only [sign.steps.add_handed_loop.body, nx, bind_tc_ok, lift]
    refine spec_bind (Usize.add_spec (by scalar_tac)) fun a ea => spec_bind (Usize.add_spec (by scalar_tac)) fun c ec =>
      spec_bind (Usize.rem_spec _ (by scalar_tac)) fun d ed => spec_bind (Slice.index_usize_spec x i (by simpa using hi)) fun m em => ?_
    have ed : d.val = (place.val + 1 + i.val) % size.val := by rw [ed, ec, ea]; simp
    have lm : m.val.length < 2 ^ 15 := by rw [← bytes_length]; exact h6 _ (List.mem_map_of_mem (em ▸ List.getElem_mem _))
    refine spec_bind (Streams.Laws.hand d sign.PROOF cx.to_slice m.deref _ hp (by rw [ed, ← h1]; exact Nat.mod_lt _ h2) (by simp) (by simp; omega) (by simp))
      fun t et => ?_
    rw [PROOF_val, to_slice_val, deref_val, show text (alloc.vec.Vec.new U8) = [] from rfl, List.nil_append] at et
    have lt : t.val.length = m.val.length + 32 := by rw [← bytes_length, ← text, et]; simp [Pairs.hand, Pairs.tag, Mldsa.read]
    refine spec_bind (Beside.Laws.put t.deref v (by simp; omega)) fun r er => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · have := congrArg List.length er
      simp [two] at this; omega
    · rw [List.take_succ_eq_append_getElem (by omega), List.flatMap_append, ← List.append_assoc, ← hv,
        show z[i.val]'(by omega) = (d.val, bytes m.val) by simp [← hz, owned, ed, em], List.flatMap_singleton, ← et, text, er, frame]
      simp [text]
  · rintro it it' v nx ⟨lv, hv⟩
    simp only [sign.steps.add_handed_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simp at lv; omega, by rw [hv, List.take_of_length_le (by simp [lz])]⟩

end Refine.GlazeLevers.Late
