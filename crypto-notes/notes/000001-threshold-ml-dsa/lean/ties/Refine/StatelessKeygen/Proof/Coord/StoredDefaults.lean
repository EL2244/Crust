import Refine.StatelessKeygen.Proof.Coord.CircuitPoints
/-! # The empty parts of a coordinator -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP

theorem array_default {T : Type} (N : Usize) (inst : core.default.Default T) {x : T} (h : inst.default = ok x) :
    core.default.DefaultArray.default N inst = ok (Array.repeat N x) := by
  simp [core.default.DefaultArray.default, h]
theorem dealt_default : Dealt.Insts.CoreDefaultDefault.default ⦃ d => GoodDealt 0 d ⦄ := by
  unfold Dealt.Insts.CoreDefaultDefault.default
  simp only [core.default.DefaultBool.default, bind_tc_ok]
  repeat (rw [array_default _ _ (by first | rfl | exact array_default _ _ rfl)]; simp only [bind_tc_ok])
  refine (spec_ok _).2 ⟨all_repeat (by simp), all_repeat (by simp), all_repeat le_rfl, all_repeat (all_repeat (by simp))⟩
theorem chosen_default : Chosen.Insts.CoreDefaultDefault.default ⦃ d => GoodChosen 0 d ∧ d.certificate = none ∧
    d.bound = false ∧ d.list.val = [] ⦄ := by
  unfold Chosen.Insts.CoreDefaultDefault.default
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, core.option.Option.Insts.CoreDefaultDefault.default,
    core.default.DefaultBool.default, bind_tc_ok]
  repeat (rw [array_default _ _ (by first | rfl | exact array_default _ _ rfl)]; simp only [bind_tc_ok])
  refine (spec_ok _).2 ⟨⟨by simp [toList, Listed.Fits], ⟨all_repeat (by simp), all_repeat (by simp)⟩, by simp, all_repeat (by simp),
    all_repeat (by simp)⟩, rfl, rfl, by simp⟩
theorem circuit_default [Outside] : Circuit.Insts.CoreDefaultDefault.default ⦃ d => GoodCircuit d ⦄ := by
  have v : GoodVector (alloc.vec.Vec.new U32) := by simp [GoodVector, Low]
  obtain ⟨k, ek, hk⟩ := spec_imp_exists check_default
  unfold Circuit.Insts.CoreDefaultDefault.default
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, core.default.DefaultBool.default, ek, bind_tc_ok]
  repeat (rw [array_default _ _ (by first | rfl | exact array_default _ _ rfl)]; simp only [bind_tc_ok])
  refine (spec_ok _).2 ⟨all_repeat (by simp [Cut]), fun r hr j hj p hp => ?_, ⟨all_repeat v, v, v⟩, hk,
    ⟨all_repeat (by simp), all_repeat (by simp)⟩, all_repeat (by simp)⟩
  interval_cases r <;> interval_cases j <;> simp at hp
theorem ending_default : Ending.Insts.CoreDefaultDefault.default ⦃ d => GoodEnding 0 d ⦄ := by
  unfold Ending.Insts.CoreDefaultDefault.default
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, core.option.Option.Insts.CoreDefaultDefault.default,
    core.default.DefaultBool.default, bind_tc_ok]
  repeat (rw [array_default _ _ (by first | rfl | exact array_default _ _ rfl)]; simp only [bind_tc_ok])
  refine (spec_ok _).2 ⟨by simp, by simp, all_repeat le_rfl, by simp, le_rfl⟩

end Refine.StatelessKeygen.Coord
