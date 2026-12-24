import Rust.NunatakStatelessKeygen.Funs.KeygenSeeds
import Refine.StatelessKeygen.Proof.Base
/-! # Copies and constants that the steps of part A read -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives branch_ok branch_err try_err)

namespace Lists
theorem vec_copy {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) (fun x _ => h x))
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem array_copy {T : Type} {N : Usize} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (a : Std.Array T N) :
    core.array.CloneArray.clone inst a = ok a := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a (fun x _ => h x))
  rw [e, h]
theorem header_copy (h : keygen.seeds.Header) : keygen.seeds.Header.Insts.CoreCloneClone.clone h = ok h := by
  unfold keygen.seeds.Header.Insts.CoreCloneClone.clone
  rw [array_copy _ (fun x => array_clone x), vec_copy _ (fun x => array_clone x), vec_clone]
  simp [lift, core.clone.impls.CloneUsize.clone, core.clone.impls.CloneU8.clone]
theorem hello_copy (h : keygen.seeds.Hello) : keygen.seeds.Hello.Insts.CoreCloneClone.clone h = ok h := by
  unfold keygen.seeds.Hello.Insts.CoreCloneClone.clone
  rw [array_copy _ (fun x => vec_clone x), vec_clone]
  simp [lift, core.clone.impls.CloneUsize.clone, core.clone.impls.CloneU8.clone]
theorem sigs_copy (v : alloc.vec.Vec (Usize × alloc.vec.Vec U8)) : alloc.vec.CloneVec.clone (BuiltinClone _) v = ok v :=
  vec_copy _ (fun _ => rfl) v
theorem list_copy (v) : alloc.vec.CloneVec.clone keygen.seeds.Header.Insts.CoreCloneClone v = ok v := vec_copy _ header_copy v
theorem certificate_copy (c) : keygen.seeds.Certificate.Insts.CoreCloneClone.clone c = ok c := by
  unfold keygen.seeds.Certificate.Insts.CoreCloneClone.clone
  rw [sigs_copy, vec_clone, vec_clone]; simp
theorem bytes_copy (b) : keygen.seeds.Bytes.Insts.CoreCloneClone.clone b = ok b := by
  unfold keygen.seeds.Bytes.Insts.CoreCloneClone.clone
  rw [array_copy _ (fun x => array_copy _ (fun y => array_clone y) x), array_copy _ (fun x => array_copy _ (fun _ => rfl) x)]; simp
theorem replies_copy (v) : alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU32) v = ok v :=
  vec_copy _ (fun x => vec_copy _ (fun _ => rfl) x) v
theorem deal_body : keygen.seeds.DEAL_BODY = ok 96#usize := by
  unfold keygen.seeds.DEAL_BODY
  obtain ⟨r, e, h⟩ := spec_imp_exists (Usize.mul_spec (x := 3#usize) (y := 32#usize) (by scalar_tac))
  rw [e]; congr 1; scalar_tac
theorem faults : keygen.seeds.FAULTS = 1#usize := by unfold keygen.seeds.FAULTS; rfl
theorem quorum : keygen.seeds.QUORUM ⦃ r => r.val = 3 ⦄ := by
  unfold keygen.seeds.QUORUM; rw [faults]; step*
theorem commits : keygen.seeds.COMMITS ⦃ r => r.val = 3 ⦄ := by
  unfold keygen.seeds.COMMITS; rw [faults, parties_eq]; step*
theorem draws : params.DRAWS = 4#u8 := by unfold params.DRAWS; rfl
end Lists

end Refine.StatelessKeygen
