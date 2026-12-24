import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.ProgramNodeMake
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Rust.MoulinMajorityFull.Funs.PackedProgram
import MoulinMajority.Proof.Packed.SizeForms
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority

theorem slice_from_spec {T : Type} (s : Slice T) (i : Usize) (h : i.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s { start := i } ⦃ r =>
      r.val = s.val.drop i.val ⦄ := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  rw [if_pos (by simpa using h)]
  simp
theorem slice_to_spec {T : Type} (s : Slice T) (i : Usize) (h : i.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := i } ⦃ r =>
      r.val = s.val.take i.val ⦄ := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [if_pos (by simpa using h)]
  simp

theorem from_index_spec {T : Type} (s : Slice T) (i : Usize) (h : i.val ≤ s.val.length) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := i } s ⦃ r => r.val = s.val.drop i.val ⦄ := by
  have := slice_from_spec s i h
  simpa only [core.slice.index.Slice.index] using this
theorem to_index_spec {T : Type} (s : Slice T) (i : Usize) (h : i.val ≤ s.val.length) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := i } s ⦃ r => r.val = s.val.take i.val ⦄ := by
  have := slice_to_spec s i h
  simpa only [core.slice.index.Slice.index] using this

theorem last_first_spec (values : Slice field.Fp) (first : Usize) (h : first.val ≤ values.val.length) :
    packed.program.last_first values first ⦃ r => (r : alloc.vec.Vec field.Fp).val =
      values.val.drop first.val ++ values.val.take first.val ⦄ := by
  unfold packed.program.last_first secret.SecretVec.extend_from_slice
  have hlen : values.val.length ≤ Usize.max := by scalar_tac
  have hcl := Prog.Node.fp_clone
  simp only [secret.Secret.new, secret.SecretVec.room, bind_tc_ok]
  step with from_index_spec values first h as ⟨s1, hs1⟩
  step with Prog.Vec.extend_spec field.Fp.Insts.CoreCloneClone hcl (alloc.vec.Vec.with_capacity field.Fp (Slice.len values)) s1
    (by simp [alloc.vec.Vec.with_capacity, hs1]; omega) as ⟨o1, ho1⟩
  step with to_index_spec values first h as ⟨s2, hs2⟩
  step with Prog.Vec.extend_spec field.Fp.Insts.CoreCloneClone hcl o1 s2 (by
    rw [ho1, hs1, hs2]; simp [alloc.vec.Vec.with_capacity]; omega) as ⟨o2, ho2⟩
  rw [ho2, ho1, hs1, hs2]
  simp [alloc.vec.Vec.with_capacity]

theorem start_congr (f : Bool) {pts pts' : Bool → ℕ → Moulin.Fp} (s : ℕ) (d : Bool → ℕ)
    (h : ∀ w, Prog.dealtVal d pts w = Prog.dealtVal d pts' w) : Prog.start f pts s d = Prog.start f pts' s d := by
  unfold Prog.start
  congr 1
  funext _ w
  exact h w
end Refine.MoulinMajorityFull.Packed
