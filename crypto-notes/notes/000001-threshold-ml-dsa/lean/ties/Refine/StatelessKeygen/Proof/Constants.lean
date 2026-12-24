import Rust.NunatakStatelessKeygen.Funs.KeygenDisk
import Refine.StatelessKeygen.Proof.Copies
/-! # The constants of key.rs, wire.rs and disk.rs -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives)

@[simp] theorem values_eq : keygen.key.VALUES = 5635#usize := by unfold keygen.key.VALUES; rfl
@[simp] theorem trits_eq : keygen.key.TRITS = 5632#usize := by unfold keygen.key.TRITS; rfl
@[simp] theorem coeffs_eq : keygen.key.COEFFS = ok 2816#usize := by
  unfold keygen.key.COEFFS; rw [trits_eq]; exact eq_ok_of_spec (by step*)
@[simp] theorem rho_values_eq : keygen.key.RHO_VALUES = 20#usize := by unfold keygen.key.RHO_VALUES; rfl
@[simp] theorem step_cubes_eq : keygen.key.STEP_CUBES = 3#u8 := by unfold keygen.key.STEP_CUBES; rfl
@[simp] theorem step_key_eq : keygen.key.STEP_KEY = 4#u8 := by unfold keygen.key.STEP_KEY; rfl
@[simp] theorem values_cap_eq : keygen.wire.VALUES_CAP = ok 16384#usize := by
  unfold keygen.wire.VALUES_CAP; exact one_shl _ 14 _ rfl (by norm_num) rfl
@[simp] theorem given_cap_eq : keygen.wire.GIVEN_CAP = ok 131072#usize := by
  unfold keygen.wire.GIVEN_CAP; exact one_shl _ 17 _ rfl (by norm_num) rfl
@[simp] theorem step_cap_eq : keygen.wire.STEP_CAP = ok 262144#usize := by
  unfold keygen.wire.STEP_CAP; exact one_shl _ 18 _ rfl (by norm_num) rfl
@[simp] theorem deals_cap_eq : keygen.wire.DEALS_CAP = ok 6#usize := by
  unfold keygen.wire.DEALS_CAP; rw [parties_eq]; exact eq_ok_of_spec (by step*)
@[simp] theorem tag_eq : keygen.wire.TAG = 32#usize := by unfold keygen.wire.TAG; rfl
@[simp] theorem windows_cap_eq : keygen.wire.WINDOWS_CAP = 64#usize := by unfold keygen.wire.WINDOWS_CAP; rfl
@[simp] theorem levels_cap_eq : keygen.wire.LEVELS_CAP = 24#usize := by unfold keygen.wire.LEVELS_CAP; rfl
@[simp] theorem steps_cap_eq : keygen.wire.STEPS_CAP = 7#usize := by unfold keygen.wire.STEPS_CAP; rfl
@[simp] theorem named_eq : keygen.disk.NAMED = 64#usize := by unfold keygen.disk.NAMED; rfl
@[simp] theorem head_fields_eq : keygen.disk.HEAD_FIELDS = ok 135#usize := by
  unfold keygen.disk.HEAD_FIELDS; exact eq_ok_of_spec (by step*)
@[simp] theorem head_eq : keygen.disk.HEAD = ok 199#usize := by
  unfold keygen.disk.HEAD; rw [head_fields_eq, bind_tc_ok]; exact eq_ok_of_spec (by step*)
@[simp] theorem room_eq : keygen.disk.ROOM = ok 262144#usize := by
  unfold keygen.disk.ROOM; exact one_shl _ 18 _ rfl (by norm_num) rfl
@[simp] theorem given_copy (x) : keygen.wire.Given.Insts.CoreCloneClone.clone x = ok x := by
  simp [keygen.wire.Given.Insts.CoreCloneClone.clone, lift]
instance : Copies keygen.wire.Given.Insts.CoreCloneClone := ⟨given_copy⟩
@[step] theorem given_copy_spec (x) : keygen.wire.Given.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by simp

end Refine.StatelessKeygen
