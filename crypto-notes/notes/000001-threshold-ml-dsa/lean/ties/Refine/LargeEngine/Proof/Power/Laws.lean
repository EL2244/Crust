import Refine.LargeEngine.Proof.Power.Ones
import Refine.LargeEngine.Proof.Power.Runs
/-! # The instance meets the laws -/
noncomputable section
namespace Refine.LargeEngine.Power
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Polys
open Refine.LargeEngine.Poly Refine.LargeEngine.Proof
open large_engine.base (Ring)
variable {Self : Type} {ty : UScalarTy} {ρ : Ring} {P : Parts Self ty}

theorem power_laws (K : Kind P ρ) : CheckLaws (power P) ρ (readPower ρ ty) where
  toHeldLaws := K.held
  computes := K.notHuge
  ten_congr := K.ten_congr
  sum_congr := K.sum_congr'
  group_congr := K.group_congr
  turns_congr := K.turns_congr
  group_count _ _ h := K.degree ▸ h.1
  copies := ⟨clone_array K.onR.clone, clone_array (clone_lanes K.onR)⟩
  wipes := ⟨K.onR.wipes.arrays _, (wipes_lanes K.onR).arrays _, fun a => (spec_imp_exists (((wipes_lanes K.onR).arrays _).vec a)).imp fun _ h => h.1,
    fun a => (spec_imp_exists ((wipes_lanes K.onR).vec a)).imp fun _ h => h.1, fun a => (spec_imp_exists ((wipes_lanes K.onR).vec a)).imp fun _ h => h.1⟩
  zero_one := (spec_ok _).2 K.zero_spec
  none := (spec_ok _).2 K.none_spec
  room := K.room_spec
  plus := K.plus_spec
  times := K.times_spec
  add_value := K.add_value_spec
  invert a x h u _ := K.invert_spec a x h u
  draw_one := K.draw_one_spec
  node := K.node_spec
  is_node := K.is_node_spec
  read p a h _ _ := K.read_spec p a h
  write p a b y h h' _ := K.write_spec p a b y h h'
  powers := K.powers_spec
  lane := K.lane_spec
  set_lane := K.set_lane_spec
  add_to := K.add_to_spec
  shift := K.shift_spec
  sum := K.sum_spec
  add_lanewise := K.add_lanewise_spec
  add_scaled_by := K.add_scaled_by_spec
  take := K.take_spec
  total := K.total_spec
  add_outer := K.add_outer_spec
  group := K.group_spec
  whole := K.whole_spec
  point := K.point_spec
  turns := K.turns_spec
  product := K.product_spec
  add_group := K.add_group_spec
  run _ := K.run_spec
  add_run _ := K.add_run_spec
  run_at _ := K.run_at_spec

open Refine.SeedEngine.Proof (redL unit_L unit_K redL_digits root_L two_pow_L)
/-- An element meets a node exactly if its residue does. -/
theorem meets_iff {n : ℕ} (h : 1 ≤ n) (y : Lam n) :
    MeetsNode .Bit (redL h y) ↔ ∃ m < 16, ¬ IsUnit (y - digits (genL n) m) :=
  exists_congr fun m => and_congr_right fun hm => not_congr (by
    rw [unit_L h, map_sub, redL_digits]
    exact unit_K)
theorem repeat_zero {N : Usize} {z : UScalar ty} (h : z.val = 0) : ∀ a ∈ (Array.repeat N z).val, a.val = 0 := fun a ha => by
  rw [Array.repeat_val] at ha
  rw [List.eq_of_mem_replicate ha, h]
theorem repeat_none {N : Usize} {w : Ln ty} (h : ∀ b ∈ w.val, b.val = 0) : ∀ a ∈ (Array.repeat N w).val, ∀ b ∈ a.val, b.val = 0 := fun a ha => by
  rw [Array.repeat_val] at ha
  rw [List.eq_of_mem_replicate ha]; exact h

theorem kindSmall (W : Words64) (H : HeldLaws onSmall .Small) : Kind partsSmall .Small where
  per := rfl
  coords := rfl
  degree := rfl
  size := rfl
  lane _ _ := rfl
  notQ := nofun
  notHuge := nofun
  root := root_L 32
  two := two_pow_L (n := 32) le_rfl
  knot _ := rfl
  width := ⟨by decide, by decide⟩
  held := H
  plain := plain32
  ring := by unfold partsSmall base.Small.Insts.Large_engineBaseBaseU32.RING; rfl
  four := by decide
  one := rfl
  zero := by
    unfold partsSmall base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.ZERO
    exact repeat_zero rfl
  none := by
    unfold partsSmall base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.NONE
    exact repeat_none (repeat_zero rfl)
  inverse a u := inverse_spec plain32 W a 32#usize (by simp) (by simp) (by simp) u
  powers e he := Polys.powers_spec plain32 W e he 32#usize (by simp) (by simp) (by simp)
  low a := spec_mono (low_spec plain32 a) fun _ h => by rw [h 32 (by norm_num)]; exact meets_iff _ _
theorem kindWide (W : Words64) (H : HeldLaws onWide .Wide) : Kind partsWide .Wide where
  per := rfl
  coords := rfl
  degree := rfl
  size := rfl
  lane _ _ := rfl
  notQ := nofun
  notHuge := nofun
  root := root_L 64
  two := two_pow_L (n := 64) le_rfl
  knot _ := rfl
  width := ⟨by decide, by decide⟩
  held := H
  plain := plain64
  ring := by unfold partsWide base.Wide.Insts.Large_engineBaseBaseU64.RING; rfl
  four := by decide
  one := rfl
  zero := by
    unfold partsWide base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.ZERO
    exact repeat_zero rfl
  none := by
    unfold partsWide base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.NONE
    exact repeat_none (repeat_zero rfl)
  inverse a u := inverse_spec plain64 W a 64#usize (by simp) (by simp) (by simp) u
  powers e he := Polys.powers_spec plain64 W e he 64#usize (by simp) (by simp) (by simp)
  low a := spec_mono (low_spec plain64 a) fun _ h => by rw [h 64 (by norm_num)]; exact meets_iff _ _

end Refine.LargeEngine.Power
