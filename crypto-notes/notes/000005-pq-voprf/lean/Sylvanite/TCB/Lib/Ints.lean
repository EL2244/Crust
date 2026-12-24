import Sylvanite.TCB.Lib.View
/-! The library's integer operators and casts do what TCB/Lib/Rust says, for every type and either width of usize. -/
open Aeneas Aeneas.Std Result Rust

namespace Lib
variable {t s : UScalarTy} {u v : IScalarTy}

theorem does_ok {α β : Type} {a : α} {read : α → β} {o : Option β} (h : Does (ok a) read o) : some (read a) = o := by
  cases o with
  | none => obtain ⟨e, h⟩ := h; simp at h
  | some v => obtain ⟨b, h, rfl⟩ := h; simp_all

/-! ## Values and ranges -/

theorem ubits_pos (t : UScalarTy) : 0 < t.numBits := by
  have := t.numBits_nonzero; omega
theorem ibits_pos (u : IScalarTy) : 0 < u.numBits := by
  have := u.numBits_nonzero; omega

/-- The widths of the types. -/
theorem widths : (UScalarTy.U8.numBits, UScalarTy.U16.numBits, UScalarTy.U32.numBits, UScalarTy.U64.numBits,
      UScalarTy.U128.numBits) = (8, 16, 32, 64, 128) ∧
    (IScalarTy.I8.numBits, IScalarTy.I16.numBits, IScalarTy.I32.numBits, IScalarTy.I64.numBits,
      IScalarTy.I128.numBits) = (8, 16, 32, 64, 128) ∧
    (UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64) ∧
    IScalarTy.Isize.numBits = UScalarTy.Usize.numBits :=
  ⟨rfl, rfl, System.Platform.numBits_eq, rfl⟩

theorem ufits (x : Int) : (uty t).fits x = true ↔ 0 ≤ x ∧ x < 2 ^ t.numBits := by
  simp [Ty.fits, Ty.min, Ty.max, uty]; omega
theorem ifits (x : Int) : (ity u).fits x = true ↔ -2 ^ (u.numBits - 1) ≤ x ∧ x < 2 ^ (u.numBits - 1) := by
  simp [Ty.fits, Ty.min, Ty.max, ity]; omega
theorem uwrap (x : Int) : (uty t).wrap x = x % 2 ^ t.numBits := by simp [Ty.wrap, Ty.min, uty]
theorem two_pow_succ {n : Nat} (h : 0 < n) : (2 : Int) ^ n = 2 * 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ n => simp [pow_succ, mul_comm]
theorem iwrap (x : Int) : (ity u).wrap x = x.bmod (2 ^ u.numBits) := by
  have h := two_pow_succ (ibits_pos u)
  have hp : (0 : Int) < 2 ^ (u.numBits - 1) := by positivity
  simp only [Ty.wrap, Ty.min, ity, if_true]
  symm
  rw [Int.bmod_eq_iff (by positivity)]
  push_cast
  generalize (2 : Int) ^ (u.numBits - 1) = m at *
  rw [h]
  have h1 := Int.emod_nonneg (x - -m) (b := 2 * m) (by omega)
  have h2 := Int.emod_lt_of_pos (x - -m) (b := 2 * m) (by omega)
  refine ⟨by omega, by omega, ?_⟩
  have := Int.emod_add_mul_ediv (x - -m) (2 * m)
  exact ⟨-((x - -m) / (2 * m)), by linarith⟩

theorem uval_fits (x : UScalar t) : (uty t).fits (uval x) := by
  rw [ufits]; have := x.bv.isLt; simp only [uval, UScalar.val]; constructor <;> [omega; exact_mod_cast this]
theorem ival_fits (x : IScalar u) : (ity u).fits x.val := by
  rw [ifits]; exact ⟨x.bv.le_toInt, BitVec.toInt_lt⟩
theorem uval_inj {x y : UScalar t} (h : uval x = uval y) : x = y :=
  UScalar.eq_of_val_eq (by simpa [uval] using h)
theorem ival_inj {x y : IScalar u} (h : x.val = y.val) : x = y := IScalar.eq_of_val_eq h
theorem uval_mk (b : BitVec t.numBits) : uval (⟨b⟩ : UScalar t) = b.toNat := rfl
theorem ival_mk (b : BitVec u.numBits) : IScalar.val (⟨b⟩ : IScalar u) = b.toInt := rfl

theorem utryMk (n : Nat) : Does (UScalar.tryMk t n) uval ((uty t).checked n) := by
  unfold UScalar.tryMk UScalar.tryMkOpt Ty.checked
  by_cases h : n < 2 ^ t.numBits
  · have : (uty t).fits n := (ufits _).2 ⟨by omega, by exact_mod_cast h⟩
    simp [h, this, Does, uval]
  · have : ¬ (uty t).fits n := fun c => h (by exact_mod_cast ((ufits _).1 c).2)
    simp [h, this, Does]
theorem itryMk (n : Int) : Does (IScalar.tryMk u n) IScalar.val ((ity u).checked n) := by
  unfold IScalar.tryMk IScalar.tryMkOpt Ty.checked
  by_cases h : -2 ^ (u.numBits - 1) ≤ n ∧ n < 2 ^ (u.numBits - 1)
  · simp [h, (ifits _).2 h, Does]
  · have : ¬ (ity u).fits n := fun c => h ((ifits _).1 c)
    simp [h, this, Does]

/-- Every integer in the range of a type is the value of a scalar. -/
theorem uval_onto (n : Int) (h : (uty t).fits n) : ∃ x : UScalar t, uval x = n := by
  have := utryMk (t := t) n.toNat
  rw [Int.toNat_of_nonneg ((ufits _).1 h).1] at this
  simp only [Ty.checked, h, if_true] at this
  obtain ⟨a, -, e⟩ := this; exact ⟨a, e⟩
theorem ival_onto (n : Int) (h : (ity u).fits n) : ∃ x : IScalar u, x.val = n := by
  have := itryMk (u := u) n
  simp only [Ty.checked, h, if_true] at this
  obtain ⟨a, -, e⟩ := this; exact ⟨a, e⟩

/-! ## Arithmetic -/

theorem uadd (x y : UScalar t) : Does (x + y) uval ((uty t).add (uval x) (uval y)) := by
  have := utryMk (t := t) (x.val + y.val); push_cast at this; exact this
theorem umul (x y : UScalar t) : Does (x * y) uval ((uty t).mul (uval x) (uval y)) := by
  have := utryMk (t := t) (x.val * y.val); push_cast at this; exact this
theorem usub (x y : UScalar t) : Does (x - y) uval ((uty t).sub (uval x) (uval y)) := by
  have hx := (ufits _).1 (uval_fits x)
  have hy := (ufits _).1 (uval_fits y)
  show Does (UScalar.sub x y) _ _
  unfold UScalar.sub Ty.sub Ty.checked
  simp only [uval] at *
  by_cases h : x.val < y.val
  · have : ¬ (uty t).fits ((x.val : Int) - y.val) := fun c => by have := ((ufits _).1 c).1; omega
    simp [h, this, Does]
  · have : (uty t).fits ((x.val : Int) - y.val) := (ufits _).2 ⟨by omega, by omega⟩
    simp only [h, this, if_true, if_false, Does]
    refine ⟨_, rfl, ?_⟩
    have hl : x.val - y.val < 2 ^ t.numBits := by have := x.bv.isLt; simp only [UScalar.val] at *; omega
    rw [uval_mk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]; omega
theorem udiv_fits (x y : UScalar t) : (uty t).fits ((uval x).tdiv (uval y)) := by
  have hx := (ufits _).1 (uval_fits x)
  rw [ufits, uval, uval, ← Int.ofNat_tdiv]
  have := Nat.div_le_self x.val y.val
  simp only [uval] at hx
  generalize x.val / y.val = q at *
  omega
theorem udiv (x y : UScalar t) : Does (x / y) uval ((uty t).div (uval x) (uval y)) := by
  show Does (UScalar.div x y) _ _
  unfold UScalar.div Ty.div Ty.checked
  by_cases h : y.bv = 0
  · have : uval y = 0 := by simp [uval, UScalar.val, h]
    simp [h, this, Does]
  · have : uval y ≠ 0 := fun c => h (BitVec.eq_of_toNat_eq (by
      have : y.bv.toNat = 0 := Int.ofNat_inj.1 c
      rw [this]; rfl))
    simp only [this, udiv_fits, if_true, if_false, bne_iff_ne, ne_eq, h, not_false_eq_true, Does]
    exact ⟨_, rfl, by rw [uval_mk, uval, uval, ← Int.ofNat_tdiv]; rfl⟩
theorem urem (x y : UScalar t) : Does (x % y) uval ((uty t).rem (uval x) (uval y)) := by
  show Does (UScalar.rem x y) _ _
  unfold UScalar.rem Ty.rem Ty.div Ty.checked
  by_cases h : y.val = 0
  · simp [h, uval, Does]
  · have : uval y ≠ 0 := by simpa [uval] using h
    simp only [this, udiv_fits, if_true, if_false, bne_iff_ne, ne_eq, h, not_false_eq_true, Does, Option.map]
    refine ⟨_, rfl, ?_⟩
    rw [uval_mk, uval, uval, ← Int.ofNat_tdiv]
    have := Nat.mod_add_div x.val y.val
    show ((x.val % y.val : Nat) : Int) = _
    rw [mul_comm]; zify at this; push_cast; linarith

theorem idiv (x y : IScalar u) : Does (x / y) IScalar.val ((ity u).div x.val y.val) := by
  have hx := (ifits _).1 (ival_fits x)
  have hm : IScalar.min u = -2 ^ (u.numBits - 1) := by simp [IScalar.min]
  unfold Ty.div Ty.checked
  by_cases h : y.val = 0
  · show Does (IScalar.div x y) _ _
    simp [h, Does, IScalar.div]
  by_cases o : x.val = IScalar.min u ∧ y.val = -1
  · have : ¬ (ity u).fits (x.val.tdiv y.val) := by rw [ifits, o.1, o.2, hm]; simp
    show Does (IScalar.div x y) _ _
    rw [if_neg h, if_neg this]; simp [o, Does, IScalar.div]
  · obtain ⟨z, hz, e⟩ := IScalar.div_spec h o
    have := ival_fits z
    simp only [h, ← e, this, if_true, if_false, Does]
    exact ⟨z, hz, rfl⟩
theorem iadd (x y : IScalar u) : Does (x + y) IScalar.val ((ity u).add x.val y.val) := itryMk _
theorem isub (x y : IScalar u) : Does (x - y) IScalar.val ((ity u).sub x.val y.val) := itryMk _
theorem imul (x y : IScalar u) : Does (x * y) IScalar.val ((ity u).mul x.val y.val) := itryMk _
theorem ineg (x : IScalar u) : Does (HNeg.hNeg x) IScalar.val ((ity u).neg x.val) := itryMk _

/-! ## Comparisons, as `decide` and `!=` -/

theorem ucmp (x y : UScalar t) : (decide (x < y) = decide (uval x < uval y)) ∧ (decide (x ≤ y) = decide (uval x ≤ uval y)) ∧
    (decide (x > y) = decide (uval x > uval y)) ∧ (decide (x ≥ y) = decide (uval x ≥ uval y)) ∧
    (decide (x = y) = decide (uval x = uval y)) ∧ (x != y) = decide (uval x ≠ uval y) := by
  have e : x = y ↔ uval x = uval y := ⟨congrArg _, uval_inj⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Bool.eq_iff_iff] <;> simp only [decide_eq_true_eq, bne_iff_ne, ne_eq, e]
  all_goals simp [uval]
theorem icmp (x y : IScalar u) : (decide (x < y) = decide (x.val < y.val)) ∧ (decide (x ≤ y) = decide (x.val ≤ y.val)) ∧
    (decide (x > y) = decide (x.val > y.val)) ∧ (decide (x ≥ y) = decide (x.val ≥ y.val)) ∧
    (decide (x = y) = decide (x.val = y.val)) ∧ (x != y) = decide (x.val ≠ y.val) := by
  have e : x = y ↔ x.val = y.val := ⟨congrArg _, ival_inj⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Bool.eq_iff_iff] <;> simp only [decide_eq_true_eq, bne_iff_ne, ne_eq, e]
  all_goals rfl

/-! ## Casts -/

theorem ucast (x : UScalar s) : uval (UScalar.cast t x) = (uty t).wrap (uval x) := by
  rw [uwrap, uval, UScalar.cast_val_eq]; simp [uval]
theorem uhcast (x : UScalar s) : (UScalar.hcast u x).val = (ity u).wrap (uval x) := by
  rw [iwrap, UScalar.hcast_val_eq]; rfl
theorem icast (x : IScalar v) : (IScalar.cast u x).val = (ity u).wrap x.val := by
  rw [iwrap]; exact BitVec.toInt_ofInt ..
theorem ihcast (x : IScalar v) : uval (IScalar.hcast t x) = (uty t).wrap x.val := by
  rw [uwrap, uval, IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
theorem cast_bool (b : Bool) : uval (UScalar.cast_fromBool t b) = (if b then 1 else 0) ∧
    (IScalar.cast_fromBool u b).val = if b then 1 else 0 := by
  cases b <;> simp [uval]

/-! ## Literals and constants -/

theorem uliteral (n : Nat) (h) : uval (UScalar.ofNat (ty := t) n h) = n := by simp [uval]
theorem iliteral (n : Int) (h) : (IScalar.ofInt (ty := u) n h).val = n := by simp
theorem literals (n : Nat) (z : Int) :
    (∀ h, uval (U8.ofNat n h) = n) ∧ (∀ h, uval (U16.ofNat n h) = n) ∧ (∀ h, uval (U32.ofNat n h) = n) ∧
    (∀ h, uval (U64.ofNat n h) = n) ∧ (∀ h, uval (U128.ofNat n h) = n) ∧ (∀ h, uval (Usize.ofNat n h) = n) ∧
    (∀ h, (I8.ofInt z h).val = z) ∧ (∀ h, (I16.ofInt z h).val = z) ∧ (∀ h, (I32.ofInt z h).val = z) ∧
    (∀ h, (I64.ofInt z h).val = z) ∧ (∀ h, (I128.ofInt z h).val = z) ∧ (∀ h, (Isize.ofInt z h).val = z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact uliteral n | exact iliteral z
/-- The patterns of `match` on an integer. -/
theorem patterns (n : Nat) (z : Int) : uval (UScalar.mk (BitVec.ofNat t.numBits n)) = (uty t).wrap n ∧
    (IScalar.mk (BitVec.ofInt u.numBits z)).val = (ity u).wrap z := by
  rw [uwrap, iwrap, uval_mk, ival_mk]; simp

/-! ## Bits -/

theorem bit_nat (n i : Nat) : bit n i = n.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, bit]; congr 1; apply propext; norm_cast
theorem ubit (x : UScalar t) (i : Nat) : bit (uval x) i = x.bv.getLsbD i := bit_nat _ _
theorem bit_add (x k : Int) {i n : Nat} (h : i < n) : bit (x + 2 ^ n * k) i = bit x i := by
  obtain ⟨d, rfl⟩ : ∃ d, n = i + (d + 1) := ⟨n - i - 1, by omega⟩
  have : (x + 2 ^ (i + (d + 1)) * k) / 2 ^ i = x / 2 ^ i + 2 * (2 ^ d * k) := by
    rw [show (2 : Int) ^ (i + (d + 1)) * k = 2 ^ i * (2 * (2 ^ d * k)) by ring, Int.add_mul_ediv_left _ _ (by positivity)]
  simp only [bit, this, Int.add_mul_emod_self_left]
theorem ibit (x : IScalar u) {i : Nat} (h : i < u.numBits) : bit x.val i = x.bv.getLsbD i := by
  rw [BitVec.getLsbD, ← bit_nat, IScalar.val, BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · rw [← bit_add _ 1 h]; congr 1; push_cast; ring
/-- A value is determined by its bits. -/
theorem bits_unique {f : Nat → Bool} : (∀ x y : UScalar t, (uty t).HasBits (uval x) f → (uty t).HasBits (uval y) f → x = y) ∧
    ∀ x y : IScalar u, (ity u).HasBits x.val f → (ity u).HasBits y.val f → x = y := by
  constructor
  · rintro ⟨x⟩ ⟨y⟩ hx hy; congr 1
    exact BitVec.eq_of_getLsbD_eq fun i h => by rw [← ubit ⟨x⟩, ← ubit ⟨y⟩, hx i h, hy i h]
  · rintro ⟨x⟩ ⟨y⟩ hx hy; congr 1
    exact BitVec.eq_of_getLsbD_eq fun i h => by rw [← ibit ⟨x⟩ h, ← ibit ⟨y⟩ h, hx i h, hy i h]

theorem ubitwise (x y : UScalar t) :
    (uty t).Bitwise (· && ·) (uval x) (uval y) (uval (x &&& y)) ∧
    (uty t).Bitwise (· || ·) (uval x) (uval y) (uval (x ||| y)) ∧
    (uty t).Bitwise (· ^^ ·) (uval x) (uval y) (uval (x ^^^ y)) ∧
    (uty t).HasBits (uval (~~~x)) (fun i => !bit (uval x) i) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i (h : i < t.numBits) <;> simp [ubit, h]
theorem ibitwise (x y : IScalar u) :
    (ity u).Bitwise (· && ·) x.val y.val (x &&& y).val ∧
    (ity u).Bitwise (· || ·) x.val y.val (x ||| y).val ∧
    (ity u).Bitwise (· ^^ ·) x.val y.val (x ^^^ y).val ∧
    (ity u).HasBits (~~~x).val (fun i => !bit x.val i) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i (h : i < u.numBits) <;> simp [ibit _ h, h]

/-! ## Shifts, by an amount of any type -/

theorem ushl_nat (x : UScalar t) (n : Nat) : Does (x.shiftLeft n) uval ((uty t).shl (uval x) n) := by
  unfold UScalar.shiftLeft Ty.shl
  by_cases h : n < t.numBits
  · have : (0 : Int) ≤ n ∧ (n : Int) < (uty t).bits := ⟨by omega, by exact_mod_cast h⟩
    simp only [h, this, and_self, if_true, Does]
    exact ⟨_, rfl, by rw [uwrap, uval_mk]; simp [uval, Nat.shiftLeft_eq]⟩
  · have : ¬ ((n : Int) < (uty t).bits) := by simpa [uty] using h
    simp [h, this, Does]
theorem ushr_nat (x : UScalar t) (n : Nat) : Does (x.shiftRight n) uval ((uty t).shr (uval x) n) := by
  unfold UScalar.shiftRight Ty.shr
  by_cases h : n < t.numBits
  · have : (0 : Int) ≤ n ∧ (n : Int) < (uty t).bits := ⟨by omega, by exact_mod_cast h⟩
    simp only [h, this, and_self, if_true, Does]
    exact ⟨_, rfl, by rw [uval_mk]; simp [uval, Nat.shiftRight_eq_div_pow]⟩
  · have : ¬ ((n : Int) < (uty t).bits) := by simpa [uty] using h
    simp [h, this, Does]
theorem ishl_nat (x : IScalar u) (n : Nat) : Does (x.shiftLeft n) IScalar.val ((ity u).shl x.val n) := by
  unfold IScalar.shiftLeft Ty.shl
  by_cases h : n < u.numBits
  · have : (0 : Int) ≤ n ∧ (n : Int) < (ity u).bits := ⟨by omega, by exact_mod_cast h⟩
    simp only [h, this, and_self, if_true, Does]
    refine ⟨_, rfl, ?_⟩
    rw [iwrap, ival_mk, IScalar.val, BitVec.shiftLeft_eq, BitVec.toInt_shiftLeft, BitVec.toInt_eq_toNat_bmod]
    simp [Nat.shiftLeft_eq]
  · have : ¬ ((n : Int) < (ity u).bits) := by simpa [ity] using h
    simp [h, this, Does]
theorem ishr_nat (x : IScalar u) (n : Nat) : Does (x.shiftRight n) IScalar.val ((ity u).shr x.val n) := by
  unfold IScalar.shiftRight Ty.shr
  by_cases h : n < u.numBits
  · have : (0 : Int) ≤ n ∧ (n : Int) < (ity u).bits := ⟨by omega, by exact_mod_cast h⟩
    simp only [h, this, and_self, if_true, Does]
    exact ⟨_, rfl, by rw [ival_mk, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; simp⟩
  · have : ¬ ((n : Int) < (ity u).bits) := by simpa [ity] using h
    simp [h, this, Does]
theorem signed_amount {α : Type} {f : Nat → Result α} {read : α → Int} {g : Int → Option Int} (z : Int)
    (hf : ∀ n : Nat, Does (f n) read (g n)) (hg : z < 0 → g z = none) :
    Does (if z ≥ 0 then f z.toNat else fail .integerOverflow) read (g z) := by
  split
  · have := hf z.toNat; rwa [Int.toNat_of_nonneg ‹_›] at this
  · rw [hg (by omega)]; exact ⟨_, rfl⟩

theorem ushift (x : UScalar t) (a : UScalar s) (b : IScalar v) :
    Does (x <<< a) uval ((uty t).shl (uval x) (uval a)) ∧ Does (x >>> a) uval ((uty t).shr (uval x) (uval a)) ∧
    Does (x <<< b) uval ((uty t).shl (uval x) b.val) ∧ Does (x >>> b) uval ((uty t).shr (uval x) b.val) :=
  ⟨ushl_nat x _, ushr_nat x _, signed_amount _ (ushl_nat x) fun h => if_neg (by omega),
    signed_amount _ (ushr_nat x) fun h => if_neg (by omega)⟩
theorem ishift (x : IScalar u) (a : UScalar s) (b : IScalar v) :
    Does (x <<< a) IScalar.val ((ity u).shl x.val (uval a)) ∧ Does (x >>> a) IScalar.val ((ity u).shr x.val (uval a)) ∧
    Does (x <<< b) IScalar.val ((ity u).shl x.val b.val) ∧ Does (x >>> b) IScalar.val ((ity u).shr x.val b.val) :=
  ⟨ishl_nat x _, ishr_nat x _, signed_amount _ (ishl_nat x) fun h => if_neg (by omega),
    signed_amount _ (ishr_nat x) fun h => if_neg (by omega)⟩

end Lib
