import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PackedProgSendBoardM
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
import Rust.MoulinMajorityFull.Funs.PackedProgram
open moulin_majority_full moulin_majority_full.packed.program moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority

theorem land_loop1_spec (n : Usize) (v : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp)))
    (hb : v.val.length + n.val ≤ Usize.max) :
    Packed.receive_loop1 { start := 0#usize, «end» := n } v ⦃ r =>
      r.val = v.val ++ List.replicate n.val (alloc.vec.Vec.new field.Fp) ⦄ := by
  unfold Packed.receive_loop1
  refine Loop.range_loop _ n.val (fun j (w : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))) =>
      w.val = v.val ++ List.replicate j (alloc.vec.Vec.new field.Fp)) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · rintro i it it' w hi e hI
    dsimp only
    simp only [Packed.receive_loop1.body, e, bind_tc_ok]
    have hl : w.val.length < Usize.max := by rw [hI]; simp; omega
    simp only [secret.Secret.Insts.CoreDefaultDefault.default, bind_tc_ok]
    step*
    refine ⟨v1, rfl, ?_⟩
    have hx : x = alloc.vec.Vec.new field.Fp := (alloc.vec.Vec.eq_iff _ _).mpr (by rw [x_post]; rfl)
    rw [v1_post, hI, hx, List.replicate_succ', List.append_assoc]
  · rintro it w e hI
    dsimp only
    simp only [Packed.receive_loop1.body, e, bind_tc_ok]
    exact ⟨w, rfl, hI⟩

theorem land_loop3_spec (flying : alloc.vec.Vec (Usize × Reveal × packed.program.Ends))
    (v : alloc.vec.Vec Reveal) (hb : v.val.length + flying.val.length ≤ Usize.max) :
    Packed.receive_loop3 { start := 0#usize, «end» := alloc.vec.Vec.len flying } v flying ⦃ r =>
      r.val = v.val ++ flying.val.map (·.2.1) ⦄ := by
  unfold Packed.receive_loop3
  refine Loop.range_loop _ flying.val.length (fun j (w : alloc.vec.Vec Reveal) =>
      w.val = v.val ++ (flying.val.take j).map (·.2.1)) _ _ _ (by simp) (by simp) (by simp) ?_ ?_
  · rintro i it it' w hi e hI
    dsimp only
    simp only [Packed.receive_loop3.body, e, bind_tc_ok]
    have hl : w.val.length < Usize.max := by rw [hI]; simp; omega
    step as ⟨x, sh, en, hx⟩
    rw [show_clone]
    simp only [bind_tc_ok]
    step as ⟨w1, hw1⟩
    refine ⟨w1, rfl, ?_⟩
    rw [hw1, hI, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, ← hx]
    simp
  · rintro it w e hI
    dsimp only
    simp only [Packed.receive_loop3.body, e, bind_tc_ok]
    refine ⟨w, rfl, ?_⟩
    rw [hI, List.take_length]
end Refine.MoulinMajorityFull.Packed
