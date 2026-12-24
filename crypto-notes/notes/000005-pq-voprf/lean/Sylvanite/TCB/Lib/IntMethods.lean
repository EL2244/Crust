import Sylvanite.TCB.Lib.Ints
/-! The library's integer methods do what TCB/Lib/Rust says. TCB/Lib/IntNames ties each type's method to the generic one. -/
open Aeneas Aeneas.Std Result Rust

namespace Lib
variable {t s : UScalarTy} {u v : IScalarTy}

theorem uwrapping (x y : UScalar t) : uval (x.wrapping_add y) = (uty t).wrap (uval x + uval y) ∧
    uval (x.wrapping_sub y) = (uty t).wrap (uval x - uval y) ∧
    uval (x.wrapping_mul y) = (uty t).wrap (uval x * uval y) := by
  simp only [uwrap, UScalar.wrapping_add, UScalar.wrapping_sub, UScalar.wrapping_mul, uval_mk]
  refine ⟨by simp [uval], ?_, by simp [uval]⟩
  have hy := ((ufits _).1 (uval_fits y)).2
  have : y.bv.toNat ≤ 2 ^ t.numBits := y.bv.isLt.le
  rw [BitVec.toNat_sub]; push_cast [this]
  show (_ - uval y + uval x) % _ = _
  rw [show 2 ^ t.numBits - uval y + uval x = uval x - uval y + 2 ^ t.numBits by ring, Int.add_emod_right]
theorem iwrapping (x y : IScalar u) : (x.wrapping_add y).val = (ity u).wrap (x.val + y.val) ∧
    (x.wrapping_sub y).val = (ity u).wrap (x.val - y.val) ∧
    (x.wrapping_mul y).val = (ity u).wrap (x.val * y.val) := by
  simp only [iwrap]
  exact ⟨BitVec.toInt_add .., BitVec.toInt_sub, BitVec.toInt_mul ..⟩

/-- wrapping_shl and wrapping_shr shift by the amount modulo the width. -/
theorem uwrapping_shift (x : UScalar t) (a : U32) :
    some (uval (x.wrapping_shl a)) = (uty t).shl (uval x) (uval a % t.numBits) ∧
    some (uval (x.wrapping_shr a)) = (uty t).shr (uval x) (uval a % t.numBits) := by
  have h := Nat.mod_lt a.val (ubits_pos t)
  have l := ushl_nat x (a.val % t.numBits)
  have r := ushr_nat x (a.val % t.numBits)
  simp only [UScalar.shiftLeft, UScalar.shiftRight, h, if_true] at l r
  push_cast at l r
  exact ⟨does_ok l, does_ok r⟩
theorem iwrapping_shift (x : IScalar u) (a : U32) :
    some (x.wrapping_shl a).val = (ity u).shl x.val (uval a % u.numBits) ∧
    some (x.wrapping_shr a).val = (ity u).shr x.val (uval a % u.numBits) := by
  have h := Nat.mod_lt a.val (ibits_pos u)
  have l := ishl_nat x (a.val % u.numBits)
  have r := ishr_nat x (a.val % u.numBits)
  simp only [IScalar.shiftLeft, IScalar.shiftRight, h, if_true] at l r
  push_cast at l r
  exact ⟨does_ok l, does_ok r⟩

theorem rotl_bit {w : Nat} (x : BitVec w) (a : Nat) {i : Nat} (h : i < w) :
    x.getLsbD i = (x.rotateLeft a).getLsbD ((i + a) % w) := by
  have := Nat.mod_lt a (show 0 < w by omega)
  rw [BitVec.getLsbD_rotateLeft, Nat.add_mod i, Nat.mod_eq_of_lt h]
  by_cases c : i + a % w < w
  · rw [Nat.mod_eq_of_lt c]; simp [c]
  · rw [show i + a % w = i + a % w - w + w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (a := _ - w) (by omega),
      if_pos (by omega : i + a % w - w < a % w)]
    congr 1; omega
theorem rotr_bit {w : Nat} (x : BitVec w) (a : Nat) {i : Nat} (h : i < w) :
    (x.rotateRight a).getLsbD i = x.getLsbD ((i + a) % w) := by
  have := Nat.mod_lt a (show 0 < w by omega)
  rw [BitVec.getLsbD_rotateRight, Nat.add_mod, Nat.mod_eq_of_lt h]
  by_cases c : i < w - a % w
  · rw [if_pos c, Nat.mod_eq_of_lt (a := i + _) (by omega), Nat.add_comm]
  · simp only [c, h, if_false, decide_true, Bool.true_and]
    rw [show i + a % w = i - (w - a % w) + w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (a := i - _) (by omega)]
theorem urotate (x : UScalar t) (a : U32) : (uty t).RotatedRight (uval (x.rotate_left a)) a.val (uval x) ∧
    (uty t).RotatedRight (uval x) a.val (uval (x.rotate_right a)) := by
  constructor <;> intro i (h : i < t.numBits) <;> simp only [ubit]
  exacts [rotl_bit _ _ h, rotr_bit _ _ h]
theorem irotate (x : IScalar u) (a : U32) : (ity u).RotatedRight (x.rotate_left a).val a.val x.val ∧
    (ity u).RotatedRight x.val a.val (x.rotate_right a).val := by
  constructor <;> intro i (h : i < u.numBits) <;> simp only [ity, ibit _ h, ibit _ (Nat.mod_lt _ (ibits_pos u))]
  exacts [rotl_bit _ _ h, rotr_bit _ _ h]

theorem ofResult_eq {α β : Type} {r : Result α} {read : α → β} {o : Option β} (h : Does r read o) :
    (Option.ofResult r).map read = o := by
  cases o with
  | none => obtain ⟨e, rfl⟩ := h; simp [Option.ofResult]
  | some v => obtain ⟨a, rfl, rfl⟩ := h; simp [Option.ofResult]
/-- The checked methods return `None` where the operator panics. -/
theorem uchecked (x y : UScalar t) :
    (core.num.checked_add_UScalar x y).map uval = (uty t).add (uval x) (uval y) ∧
    (core.num.checked_sub_UScalar x y).map uval = (uty t).sub (uval x) (uval y) ∧
    (core.num.checked_mul_UScalar x y).map uval = (uty t).mul (uval x) (uval y) ∧
    (core.num.checked_div_UScalar x y).map uval = (uty t).div (uval x) (uval y) ∧
    (core.num.checked_rem_UScalar x y).map uval = (uty t).rem (uval x) (uval y) :=
  ⟨ofResult_eq (uadd x y), ofResult_eq (usub x y), ofResult_eq (umul x y), ofResult_eq (udiv x y), ofResult_eq (urem x y)⟩
theorem ichecked (x y : IScalar u) :
    (core.num.checked_add_IScalar x y).map IScalar.val = (ity u).add x.val y.val ∧
    (core.num.checked_sub_IScalar x y).map IScalar.val = (ity u).sub x.val y.val ∧
    (core.num.checked_mul_IScalar x y).map IScalar.val = (ity u).mul x.val y.val ∧
    (core.num.checked_div_IScalar x y).map IScalar.val = (ity u).div x.val y.val :=
  ⟨ofResult_eq (iadd x y), ofResult_eq (isub x y), ofResult_eq (imul x y), ofResult_eq (idiv x y)⟩

theorem umax : (UScalar.max t : Int) = (uty t).max := by
  have : 0 < 2 ^ t.numBits := by positivity
  simp only [UScalar.max, Ty.max, uty]; push_cast [this]; simp
theorem imin : IScalar.min u = (ity u).min := by simp [IScalar.min, Ty.min, ity]
theorem imax : IScalar.max u = (ity u).max := by simp [IScalar.max, Ty.max, ity]

theorem usaturating (x y : UScalar t) : uval (x.saturating_add y) = (uty t).clamp (uval x + uval y) ∧
    uval (x.saturating_sub y) = (uty t).clamp (uval x - uval y) := by
  have hx := (ufits _).1 (uval_fits x)
  have hy := (ufits _).1 (uval_fits y)
  have m := umax (t := t)
  have p := fun n => (patterns (t := t) (u := .I8) n 0).1
  simp only [UScalar.saturating_add, UScalar.saturating_sub, p, uwrap]
  simp only [Ty.clamp, Ty.min, Ty.max, uty, uval] at *
  simp only [Bool.false_eq_true, if_false] at *
  constructor <;> rw [Int.emod_eq_of_lt (by omega) (by omega)] <;> omega
theorem isaturating (x y : IScalar u) : (x.saturating_add y).val = (ity u).clamp (x.val + y.val) ∧
    (x.saturating_sub y).val = (ity u).clamp (x.val - y.val) := by
  have p := fun z => (patterns (t := .U8) (u := u) 0 z).2
  have h := two_pow_succ (ibits_pos u)
  have hp : (0 : Int) < 2 ^ (u.numBits - 1) := by positivity
  simp only [IScalar.saturating_add, IScalar.saturating_sub, p, imin, imax, Ty.clamp, Ty.wrap, Ty.min, Ty.max, ity, if_true]
  constructor <;> rw [Int.emod_eq_of_lt (by omega) (by omega)] <;> omega

theorem uoverflowing (x y : UScalar t) :
    (x.overflowing_add y).map uval id = (uty t).overflowing (uval x + uval y) ∧
    (x.overflowing_sub y).map uval id = (uty t).overflowing (uval x - uval y) ∧
    (x.overflowing_mul y).map uval id = (uty t).overflowing (uval x * uval y) := by
  obtain ⟨a, b, c⟩ := uwrapping x y
  have hx := (ufits _).1 (uval_fits x)
  have hy := (ufits _).1 (uval_fits y)
  have hm := mul_nonneg hx.1 hy.1
  refine ⟨Prod.ext a ?_, Prod.ext b ?_, Prod.ext c ?_⟩ <;> rw [Bool.eq_iff_iff] <;>
    simp only [Ty.overflowing, Bool.not_eq_true', ← Bool.not_eq_true, ufits, Prod.map_snd, id,
      UScalar.overflowing_add, UScalar.overflowing_sub, UScalar.overflowing_mul, BitVec.uaddOverflow,
      BitVec.usubOverflow, BitVec.umulOverflow, decide_eq_true_eq, UScalar.bv_toNat] <;>
    simp only [uval] at * <;> zify <;> omega
theorem ioverflowing (x y : IScalar u) :
    (x.overflowing_add y).map IScalar.val id = (ity u).overflowing (x.val + y.val) ∧
    (x.overflowing_sub y).map IScalar.val id = (ity u).overflowing (x.val - y.val) ∧
    (x.overflowing_mul y).map IScalar.val id = (ity u).overflowing (x.val * y.val) := by
  obtain ⟨a, b, c⟩ := iwrapping x y
  refine ⟨Prod.ext a ?_, Prod.ext b ?_, Prod.ext c ?_⟩ <;> rw [Bool.eq_iff_iff] <;>
    simp only [Ty.overflowing, Bool.not_eq_true', ← Bool.not_eq_true, ifits, Prod.map_snd, id,
      IScalar.overflowing_add, IScalar.overflowing_sub, IScalar.overflowing_mul, BitVec.saddOverflow,
      BitVec.ssubOverflow, BitVec.smulOverflow, decide_eq_true_eq, Bool.or_eq_true, IScalar.bv_toInt_eq] <;> omega

/-- a.is_multiple_of(0) holds for a = 0 only. -/
theorem is_multiple_of (x y : UScalar t) : Does (x.is_multiple_of y) id (some (decide (uval y ∣ uval x))) :=
  ⟨_, rfl, by rw [Bool.eq_iff_iff]; simp [uval, Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]⟩
theorem is_power_of_two (x : Usize) :
    ∃ b, core.num.Usize.is_power_of_two x = ok b ∧ (b = true ↔ ∃ k : Nat, uval x = 2 ^ k) :=
  ⟨_, rfl, by rw [decide_eq_true_eq]; simp only [Nat.isPowerOfTwo, uval]; norm_cast⟩
theorem try_from (x : UScalar s) : Does (core.num.tryFromUScalar t x)
    (fun r => match r with | .Ok y => some (uval y) | .Err _ => none) (some ((uty t).checked (uval x))) := by
  have hx := (ufits _).1 (uval_fits x)
  have m := umax (t := t)
  simp only [Ty.max, uty, Bool.false_eq_true, if_false] at m
  unfold core.num.tryFromUScalar Ty.checked
  by_cases h : x.val ≤ UScalar.max t
  · have l : uval x < 2 ^ t.numBits := by simp only [uval]; omega
    rw [if_pos h, if_pos ((ufits _).2 ⟨hx.1, l⟩)]
    exact ⟨_, rfl, by simp only [ucast, uwrap, Int.emod_eq_of_lt hx.1 l]⟩
  · rw [if_neg h, if_neg fun c => h (by have := ((ufits _).1 c).2; simp only [uval] at this; omega)]
    exact ⟨_, rfl, rfl⟩
theorem try_from_names :
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from = core.num.tryFromUScalar .U32 := rfl

set_option linter.unusedSimpArgs false in
theorem constants :
    uval core.num.U8.MIN = (uty .U8).min ∧ uval core.num.U8.MAX = (uty .U8).max ∧ uval core.num.U8.BITS = (uty .U8).bits ∧
    uval core.num.U16.MIN = (uty .U16).min ∧ uval core.num.U16.MAX = (uty .U16).max ∧ uval core.num.U16.BITS = (uty .U16).bits ∧
    uval core.num.U32.MIN = (uty .U32).min ∧ uval core.num.U32.MAX = (uty .U32).max ∧ uval core.num.U32.BITS = (uty .U32).bits ∧
    uval core.num.U64.MIN = (uty .U64).min ∧ uval core.num.U64.MAX = (uty .U64).max ∧ uval core.num.U64.BITS = (uty .U64).bits ∧
    uval core.num.U128.MIN = (uty .U128).min ∧ uval core.num.U128.MAX = (uty .U128).max ∧ uval core.num.U128.BITS = (uty .U128).bits ∧
    uval core.num.Usize.MIN = (uty .Usize).min ∧ uval core.num.Usize.MAX = (uty .Usize).max ∧ uval core.num.Usize.BITS = (uty .Usize).bits ∧
    core.num.I8.MIN.val = (ity .I8).min ∧ core.num.I8.MAX.val = (ity .I8).max ∧ uval core.num.I8.BITS = (ity .I8).bits ∧
    core.num.I16.MIN.val = (ity .I16).min ∧ core.num.I16.MAX.val = (ity .I16).max ∧ uval core.num.I16.BITS = (ity .I16).bits ∧
    core.num.I32.MIN.val = (ity .I32).min ∧ core.num.I32.MAX.val = (ity .I32).max ∧ uval core.num.I32.BITS = (ity .I32).bits ∧
    core.num.I64.MIN.val = (ity .I64).min ∧ core.num.I64.MAX.val = (ity .I64).max ∧ uval core.num.I64.BITS = (ity .I64).bits ∧
    core.num.I128.MIN.val = (ity .I128).min ∧ core.num.I128.MAX.val = (ity .I128).max ∧ uval core.num.I128.BITS = (ity .I128).bits ∧
    core.num.Isize.MIN.val = (ity .Isize).min ∧ core.num.Isize.MAX.val = (ity .Isize).max ∧ uval core.num.Isize.BITS = (ity .Isize).bits := by
  simp only [← umax, ← imin, ← imax]
  and_intros <;> first
    | rfl
    | (simp [uval]; done)
    | (simp [uval, UScalar.max, IScalar.min, IScalar.max, Usize.max, Usize.numBits, Isize.min, Isize.max, Isize.numBits]; done)
    | (simp [uval, U8.rMax, U8.max, U8.numBits, U16.rMax, U16.max, U16.numBits, U32.rMax, U32.max, U32.numBits, U64.rMax, U64.max, U64.numBits, U128.rMax, U128.max, U128.numBits,
        I8.rMin, I8.rMax, I8.min, I8.max, I8.numBits, I16.rMin, I16.rMax, I16.min, I16.max, I16.numBits, I32.rMin, I32.rMax, I32.min, I32.max, I32.numBits, I64.rMin, I64.rMax, I64.min, I64.max, I64.numBits, I128.rMin, I128.rMax, I128.min, I128.max, I128.numBits])

end Lib
