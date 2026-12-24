import Refine.Maps.Key
import Rust.Std.Extra.TimeMore
import Rust.Std.Extra.NonZeroMore
/-! # Duration read as a count of nanoseconds, and NonZero read as its number -/
open Aeneas Aeneas.Std Result Aeneas.Std.WP
namespace Refine.Maps
open core.time core.time.Duration

theorem most_eq : most = 18446744073709551615999999999 := by decide
@[simp] theorem capped_nanos (n : ℕ) : (capped n).nanos = min n most := rfl
theorem nanos_le (a : Duration) : a.nanos ≤ most := by have := a.fits; unfold most; omega
theorem time_ext {a b : Duration} (h : a.nanos = b.nanos) : a = b := key_inj.1 h
theorem ofNanos_spec (n : ℕ) (h : n ≤ most) : ofNanos n ⦃ r => r.nanos = n ⦄ := by
  rw [ofNanos, dif_pos (by unfold most at h; omega)]; exact (spec_ok _).2 rfl

variable (a b : Duration)
@[step] theorem zero_spec : Duration.ZERO ⦃ r => r.nanos = 0 ⦄ := (spec_ok _).2 (by simp)
@[step] theorem time_max_spec : Duration.MAX ⦃ r => r.nanos = most ⦄ := (spec_ok _).2 (by simp)
@[step] theorem time_default_spec : Insts.CoreDefaultDefault.default ⦃ r => r.nanos = 0 ⦄ := (spec_ok _).2 (by simp)
@[step] theorem time_clone_spec : Insts.CoreCloneClone.clone a ⦃ r => r = a ⦄ := (spec_ok _).2 rfl
@[step] theorem from_secs_spec (s : U64) : from_secs s ⦃ r => r.nanos = s.val * 10 ^ 9 ⦄ :=
  (spec_ok _).2 (by rw [capped_nanos, most_eq]; scalar_tac)
@[step] theorem from_millis_spec (s : U64) : from_millis s ⦃ r => r.nanos = s.val * 10 ^ 6 ⦄ :=
  (spec_ok _).2 (by rw [capped_nanos, most_eq]; scalar_tac)
@[step] theorem from_micros_spec (s : U64) : from_micros s ⦃ r => r.nanos = s.val * 10 ^ 3 ⦄ :=
  (spec_ok _).2 (by rw [capped_nanos, most_eq]; scalar_tac)
@[step] theorem from_nanos_spec (s : U64) : from_nanos s ⦃ r => r.nanos = s.val ⦄ :=
  (spec_ok _).2 (by rw [capped_nanos, most_eq]; scalar_tac)
@[step] theorem as_nanos_spec : as_nanos a ⦃ r => r.val = a.nanos ⦄ := (spec_ok _).2 (by
  have := a.fits; show a.nanos % 2 ^ 128 = _; omega)
@[step] theorem as_micros_spec : as_micros a ⦃ r => r.val = a.nanos / 10 ^ 3 ⦄ := (spec_ok _).2 (by
  have := a.fits; show a.nanos / 10 ^ 3 % 2 ^ 128 = _; omega)
@[step] theorem as_millis_spec : as_millis a ⦃ r => r.val = a.nanos / 10 ^ 6 ⦄ := (spec_ok _).2 (by
  have := a.fits; show a.nanos / 10 ^ 6 % 2 ^ 128 = _; omega)
@[step] theorem as_secs_spec : as_secs a ⦃ r => r.val = a.nanos / 10 ^ 9 ⦄ := (spec_ok _).2 (by
  have := a.fits; show a.nanos / 10 ^ 9 % 2 ^ 64 = _; omega)
@[step] theorem saturating_add_spec : saturating_add a b ⦃ r => r.nanos = min (a.nanos + b.nanos) most ⦄ :=
  (spec_ok _).2 rfl
@[step] theorem saturating_sub_spec : saturating_sub a b ⦃ r => r.nanos = a.nanos - b.nanos ⦄ :=
  (spec_ok _).2 (by have := nanos_le a; rw [capped_nanos]; omega)
@[step] theorem saturating_mul_spec (n : U32) : saturating_mul a n ⦃ r => r.nanos = min (a.nanos * n.val) most ⦄ :=
  (spec_ok _).2 rfl
@[step] theorem time_add_spec (h : a.nanos + b.nanos ≤ most) :
    Insts.CoreOpsArithAddDurationDuration.add a b ⦃ r => r.nanos = a.nanos + b.nanos ⦄ := ofNanos_spec _ h
@[step] theorem time_add_assign_spec (h : a.nanos + b.nanos ≤ most) :
    Insts.CoreOpsArithAddAssignDuration.add_assign a b ⦃ r => r.nanos = a.nanos + b.nanos ⦄ := ofNanos_spec _ h
@[step] theorem time_mul_spec (n : U32) (h : a.nanos * n.val ≤ most) :
    Insts.CoreOpsArithMulU32Duration.mul a n ⦃ r => r.nanos = a.nanos * n.val ⦄ := ofNanos_spec _ h
@[step] theorem time_sub_spec (h : b.nanos ≤ a.nanos) :
    Insts.CoreOpsArithSubDurationDuration.sub a b ⦃ r => r.nanos = a.nanos - b.nanos ⦄ := by
  rw [Insts.CoreOpsArithSubDurationDuration.sub, if_neg (by omega)]
  exact (spec_ok _).2 (by have := nanos_le a; rw [capped_nanos]; omega)
@[step] theorem time_div_spec (n : U32) (h : n.val ≠ 0) :
    Insts.CoreOpsArithDivU32Duration.div a n ⦃ r => r.nanos = a.nanos / n.val ⦄ := by
  rw [Insts.CoreOpsArithDivU32Duration.div, if_neg h]
  exact (spec_ok _).2 (min_eq_left ((Nat.div_le_self ..).trans (nanos_le a)))
@[step] theorem checked_add_spec : checked_add a b ⦃ r =>
    r.map (·.nanos) = if a.nanos + b.nanos ≤ most then some (a.nanos + b.nanos) else none ⦄ := by
  refine (spec_ok _).2 ?_
  unfold fitted most; split_ifs <;> first | rfl | omega
@[step] theorem checked_sub_spec : checked_sub a b ⦃ r =>
    r.map (·.nanos) = if b.nanos ≤ a.nanos then some (a.nanos - b.nanos) else none ⦄ := by
  refine (spec_ok _).2 ?_
  split_ifs <;> rfl
@[step] theorem time_eq_spec : Insts.CoreCmpPartialEqDuration.eq a b ⦃ r => r = decide (a.nanos = b.nanos) ⦄ :=
  (spec_ok _).2 rfl
theorem time_partial_cmp : Insts.CoreCmpPartialOrdDuration.partial_cmp a b = ok (some (rank (key a) (key b))) :=
  congrArg (fun c => ok (some c)) (compare_nat _ _)

/-! ## The provided methods of PartialOrd and Ord, for any instance that compares in the order of keys

An instance such as that of Duration or Option sets lt to PartialOrd.lt.trait_default of itself. After the equation
of its field (by rfl or simp), these lemmas give the value. -/
section provided
variable {K κ : Type} [Keyed K κ] [LinearOrder κ]
theorem lt_default (o : core.cmp.PartialOrd K K) [PCmp o] (x y : K) :
    core.cmp.PartialOrd.lt.trait_default o x y = ok (decide (key x < key y)) := by
  simp [core.cmp.PartialOrd.lt.trait_default, core.cmp.PartialOrd.lt.default, core.cmp.PartialOrd.lt_body, partial_cmp_eq o]
theorem gt_default (o : core.cmp.PartialOrd K K) [PCmp o] (x y : K) :
    core.cmp.PartialOrd.gt.trait_default o x y = ok (decide (key y < key x)) := by
  simp [core.cmp.PartialOrd.gt.trait_default, core.cmp.PartialOrd.gt.default, core.cmp.PartialOrd.gt_body, partial_cmp_eq o]
theorem le_default (o : core.cmp.PartialOrd K K) [PCmp o] (x y : K) :
    core.cmp.PartialOrd.le.trait_default o x y = ok (decide (key x ≤ key y)) := by
  simp [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default, core.cmp.PartialOrd.le_body,
    partial_cmp_eq o, le_iff_lt_or_eq]
theorem ge_default (o : core.cmp.PartialOrd K K) [PCmp o] (x y : K) :
    core.cmp.PartialOrd.ge.trait_default o x y = ok (decide (key y ≤ key x)) := by
  simp [core.cmp.PartialOrd.ge.trait_default, core.cmp.PartialOrd.ge.default, core.cmp.PartialOrd.ge_body,
    partial_cmp_eq o, le_iff_lt_or_eq, @eq_comm _ (key y)]
@[step] theorem lt_default_spec (o : core.cmp.PartialOrd K K) [PCmp o] (x y : K) :
    core.cmp.PartialOrd.lt.trait_default o x y ⦃ r => r = decide (key x < key y) ⦄ := by simp [lt_default]
@[step] theorem le_default_spec (o : core.cmp.PartialOrd K K) [PCmp o] (x y : K) :
    core.cmp.PartialOrd.le.trait_default o x y ⦃ r => r = decide (key x ≤ key y) ⦄ := by simp [le_default]
@[step] theorem gt_default_spec (o : core.cmp.PartialOrd K K) [PCmp o] (x y : K) :
    core.cmp.PartialOrd.gt.trait_default o x y ⦃ r => r = decide (key y < key x) ⦄ := by simp [gt_default]
@[step] theorem ge_default_spec (o : core.cmp.PartialOrd K K) [PCmp o] (x y : K) :
    core.cmp.PartialOrd.ge.trait_default o x y ⦃ r => r = decide (key y ≤ key x) ⦄ := by simp [ge_default]
theorem max_default_spec (o : core.cmp.Ord K) (h : ∀ x y, o.partialOrdInst.lt x y = ok (decide (key x < key y)))
    (x y : K) : core.cmp.Ord.max.trait_default o x y ⦃ r => r = if key y < key x then x else y ⦄ := by
  simp only [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body, h, bind_tc_ok]
  split_ifs <;> simp_all
theorem min_default_spec (o : core.cmp.Ord K) (h : ∀ x y, o.partialOrdInst.lt x y = ok (decide (key x < key y)))
    (x y : K) : core.cmp.Ord.min.trait_default o x y ⦃ r => r = if key y < key x then y else x ⦄ := by
  simp only [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body, h, bind_tc_ok]
  split_ifs <;> simp_all
end provided

/-! ## NonZero -/
@[step] theorem nonZero_get_spec {T I : Type} (i : core.num.nonzero.ZeroablePrimitive T I) (x : I) :
    core.num.nonzero.NonZero.get i x ⦃ r => r = i.read x ⦄ := (spec_ok _).2 rfl
@[simp] theorem read_u64 (x : core.num.niche_types.NonZeroU64Inner) :
    U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner.read x = x.val := rfl
@[simp] theorem read_u32 (x : core.num.niche_types.NonZeroU32Inner) :
    U32.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU32Inner.read x = x.val := rfl
@[simp] theorem read_usize (x : core.num.niche_types.NonZeroUsizeInner) :
    Usize.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroUsizeInner.read x = x.val := rfl
@[step] theorem nonZero_new_spec {T I : Type} (i : core.num.nonzero.ZeroablePrimitive T I) (x : T) :
    core.num.nonzero.NonZero.new i x ⦃ r => r = i.make x ⦄ := (spec_ok _).2 rfl
@[step] theorem div_nonZero_spec (x : U64) (y : core.num.niche_types.NonZeroU64Inner) :
    U64.Insts.CoreOpsArithDivNonZeroU64NonZeroU64InnerU64.div x y ⦃ r => r.val = x.val / y.val.val ⦄ := by
  have := y.property
  unfold U64.Insts.CoreOpsArithDivNonZeroU64NonZeroU64InnerU64.div
  step*

end Refine.Maps
