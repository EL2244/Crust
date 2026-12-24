import Replay.Prim
/-! Faster forms of the operations on Rust's integers, each proved equal to the library's. They compute on words of 64
bits, or on two of them. -/
open Aeneas Aeneas.Std Result Error
namespace Replay

theorem lo_up (x : UInt64) : lo (up x) = x := by simp [lo, up]
theorem lo_toNat_word (n : Nat) : (lo n).toNat = n % 2 ^ 64 := by simp [lo]
theorem hi_toNat (n : Nat) : (hi n).toNat = n / 2 ^ 64 % 2 ^ 64 := by simp [hi, Nat.shiftRight_eq_div_pow]
theorem mulhi_toNat (a b : UInt64) : (mulhi a b).toNat = a.toNat * b.toNat / 2 ^ 64 % 2 ^ 64 := by
  simp [mulhi, Nat.shiftRight_eq_div_pow]
theorem hi_up (x : UInt64) : hi (up x) = 0 := by
  apply UInt64.toNat_inj.1; have := x.toNat_lt; rw [hi_toNat, up]; simp only [UInt64.toNat_zero]; omega
theorem lo_up2 (h l : UInt64) : lo (up2 h l) = l := by
  apply UInt64.toNat_inj.1; have := l.toNat_lt; rw [lo_toNat_word, up2]; omega
theorem hi_up2 (h l : UInt64) : hi (up2 h l) = h := by
  apply UInt64.toNat_inj.1; have := l.toNat_lt; have := h.toNat_lt; rw [hi_toNat, up2]; omega
/-- The equations by which the compiler drops a word's round trip through a number. -/
def rules : List String := ["Replay.lo_up", "Replay.hi_up", "Replay.lo_up2", "Replay.hi_up2"]

@[always_inline, inline] def ubits : UScalarTy → Nat
  | .Usize => System.Platform.numBits | .U8 => 8 | .U16 => 16 | .U32 => 32 | .U64 => 64 | .U128 => 128
@[always_inline, inline] def ibits : IScalarTy → Nat
  | .Isize => System.Platform.numBits | .I8 => 8 | .I16 => 16 | .I32 => 32 | .I64 => 64 | .I128 => 128
@[csimp] theorem ubits_eq : @UScalarTy.numBits = @ubits := by funext t; cases t <;> rfl
@[csimp] theorem ibits_eq : @IScalarTy.numBits = @ibits := by funext t; cases t <;> rfl

/-- The word whose w low bits are set, for w from 1 to 64. -/
@[always_inline, inline] def mask (w : Nat) : UInt64 := 0xFFFFFFFFFFFFFFFF >>> (64 - lo w)
theorem mask_toNat {w : Nat} (h : 0 < w ∧ w ≤ 64) : (mask w).toNat = 2 ^ w - 1 := by
  exact (by decide +kernel : ∀ w < 65, 0 < w → (mask w).toNat = 2 ^ w - 1) w (by omega) h.1
theorem and_mask_toNat {w : Nat} (h : 0 < w ∧ w ≤ 64) (x : UInt64) : (x &&& mask w).toNat = x.toNat % 2 ^ w := by
  rw [UInt64.toNat_and, mask_toNat h, Nat.and_two_pow_sub_one_eq_mod]
/-- The low w bits of a word, with the sign extended. -/
@[always_inline, inline] def sx (w : Nat) (x : UInt64) : Int64 := (x <<< (64 - lo w)).toInt64 >>> (64 - lo w).toInt64
/-- A bit vector from a word, for a width of at most 64, and from two words, for the width 128. -/
@[always_inline, inline] def cut (w : Nat) (h : 0 < w ∧ w ≤ 64) (x : UInt64) : BitVec w := 
  BitVec.ofNatLT (up (x &&& mask w)) (by rw [up, and_mask_toNat h]; exact Nat.mod_lt _ (Nat.two_pow_pos w))
@[always_inline, inline] def pair (w : Nat) (h : w = 128) (a b : UInt64) : BitVec w := 
  BitVec.ofNatLT (up2 a b) (by have := a.toNat_lt; have := b.toNat_lt; subst h; rw [up2]; omega)
abbrev Width (w : Nat) : Prop := (0 < w ∧ w ≤ 64) ∨ w = 128
/-- The widths that Rust's integers have. -/
abbrev Five (w : Nat) : Prop := w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 ∨ w = 128
theorem u5 (ty : UScalarTy) : Five ty.numBits := by
  have := System.Platform.numBits_eq; cases ty <;> first | (simp only [UScalarTy.numBits, Five]; omega) | decide
theorem i5 (ty : IScalarTy) : Five ty.numBits := by
  have := System.Platform.numBits_eq; cases ty <;> first | (simp only [IScalarTy.numBits, Five]; omega) | decide
theorem uw (ty : UScalarTy) : Width ty.numBits := by have := u5 ty; simp only [Width, Five] at *; omega
theorem iw (ty : IScalarTy) : Width ty.numBits := by have := i5 ty; simp only [Width, Five] at *; omega
@[always_inline, inline] def b2w (b : Bool) : UInt64 := b.toUInt64

/-! ## Bit vectors of these widths -/
section
variable {w v : Nat}
@[always_inline, inline] def badd (hw : Width w) (x y : BitVec w) : BitVec w :=
  if h : w = 128 then
    let l := lo x.toNat + lo y.toNat
    pair w h (hi x.toNat + hi y.toNat + b2w (l < lo x.toNat)) l
  else cut w (hw.resolve_right h) (lo x.toNat + lo y.toNat)
@[always_inline, inline] def bsub (hw : Width w) (x y : BitVec w) : BitVec w :=
  if h : w = 128 then pair w h (hi x.toNat - hi y.toNat - b2w (lo x.toNat < lo y.toNat)) (lo x.toNat - lo y.toNat)
  else cut w (hw.resolve_right h) (lo x.toNat - lo y.toNat)
@[always_inline, inline] def bmul (hw : Width w) (x y : BitVec w) : BitVec w :=
  if h : w = 128 then
    pair w h (mulhi (lo x.toNat) (lo y.toNat) + hi x.toNat * lo y.toNat + lo x.toNat * hi y.toNat) (lo x.toNat * lo y.toNat)
  else cut w (hw.resolve_right h) (lo x.toNat * lo y.toNat)
@[always_inline, inline] def band (hw : Width w) (x y : BitVec w) : BitVec w :=
  if h : w = 128 then pair w h (hi x.toNat &&& hi y.toNat) (lo x.toNat &&& lo y.toNat)
  else cut w (hw.resolve_right h) (lo x.toNat &&& lo y.toNat)
@[always_inline, inline] def bor (hw : Width w) (x y : BitVec w) : BitVec w :=
  if h : w = 128 then pair w h (hi x.toNat ||| hi y.toNat) (lo x.toNat ||| lo y.toNat)
  else cut w (hw.resolve_right h) (lo x.toNat ||| lo y.toNat)
@[always_inline, inline] def bxor (hw : Width w) (x y : BitVec w) : BitVec w :=
  if h : w = 128 then pair w h (hi x.toNat ^^^ hi y.toNat) (lo x.toNat ^^^ lo y.toNat)
  else cut w (hw.resolve_right h) (lo x.toNat ^^^ lo y.toNat)
@[always_inline, inline] def bnot (hw : Width w) (x : BitVec w) : BitVec w :=
  if h : w = 128 then pair w h (~~~ hi x.toNat) (~~~ lo x.toNat) else cut w (hw.resolve_right h) (~~~ lo x.toNat)
/-- x if c, and y otherwise, with no branch. -/
@[always_inline, inline] def pick (c : Bool) (x y : UInt64) : UInt64 := (x &&& (0 - b2w c)) ||| (y &&& ~~~(0 - b2w c))
/-- Shifts by k below w. -/
@[always_inline, inline] def bshl (hw : Width w) (x : BitVec w) (k : UInt64) : BitVec w :=
  if h : w = 128 then
    pair w h (pick (k < 64) (hi x.toNat <<< k ||| (lo x.toNat >>> 1) >>> (63 - k)) (lo x.toNat <<< (k - 64))) (pick (k < 64) (lo x.toNat <<< k) 0)
  else cut w (hw.resolve_right h) (lo x.toNat <<< k)
@[always_inline, inline] def bshr (hw : Width w) (x : BitVec w) (k : UInt64) : BitVec w :=
  if h : w = 128 then
    pair w h (pick (k < 64) (hi x.toNat >>> k) 0) (pick (k < 64) (lo x.toNat >>> k ||| (hi x.toNat <<< 1) <<< (63 - k)) (hi x.toNat >>> (k - 64)))
  else cut w (hw.resolve_right h) (lo x.toNat >>> k)
@[always_inline, inline] def bsar (hw : Width w) (x : BitVec w) (k : UInt64) : BitVec w :=
  if h : w = 128 then
    pair w h (pick (k < 64) ((hi x.toNat).toInt64 >>> k.toInt64).toUInt64 ((hi x.toNat).toInt64 >>> 63).toUInt64)
      (pick (k < 64) (lo x.toNat >>> k ||| (hi x.toNat <<< 1) <<< (63 - k)) ((hi x.toNat).toInt64 >>> (k - 64).toInt64).toUInt64)
  else cut w (hw.resolve_right h) (sx w (lo x.toNat) >>> k.toInt64).toUInt64
@[always_inline, inline] def beq (hw : Width w) (x y : BitVec w) : Bool :=
  if w = 128 then (hi x.toNat ^^^ hi y.toNat) ||| (lo x.toNat ^^^ lo y.toNat) == 0 else lo x.toNat == lo y.toNat
@[always_inline, inline] def bult (hw : Width w) (x y : BitVec w) : Bool :=
  if w = 128 then b2w (hi x.toNat < hi y.toNat) ||| (b2w (hi x.toNat == hi y.toNat) &&& b2w (lo x.toNat < lo y.toNat)) != 0
  else lo x.toNat < lo y.toNat
@[always_inline, inline] def bslt (hw : Width w) (x y : BitVec w) : Bool :=
  if w = 128 then
    b2w ((hi x.toNat).toInt64 < (hi y.toNat).toInt64) ||| (b2w (hi x.toNat == hi y.toNat) &&& b2w (lo x.toNat < lo y.toNat)) != 0
  else sx w (lo x.toNat) < sx w (lo y.toNat)
/-- Whether the top bit is set. -/
@[always_inline, inline] def bneg (hw : Width w) (x : BitVec w) : Bool :=
  if w = 128 then (hi x.toNat).toInt64 < 0 else sx w (lo x.toNat) < 0
@[always_inline, inline] def bzext (hw : Width w) (hv : Width v) (x : BitVec w) : BitVec v :=
  if h : v = 128 then (if w = 128 then pair v h (hi x.toNat) (lo x.toNat) else BitVec.ofNatLT (up (lo x.toNat)) (by have := (lo x.toNat).toNat_lt; subst h; rw [up]; omega))
  else cut v (hv.resolve_right h) (lo x.toNat)
@[always_inline, inline] def bsext (hw : Width w) (hv : Width v) (x : BitVec w) : BitVec v :=
  if h : v = 128 then
    (if w = 128 then pair v h (hi x.toNat) (lo x.toNat)
     else pair v h (sx w (lo x.toNat) >>> 63).toUInt64 (sx w (lo x.toNat)).toUInt64)
  else if w = 128 then cut v (hv.resolve_right h) (lo x.toNat) else cut v (hv.resolve_right h) (sx w (lo x.toNat)).toUInt64
end


/-! ## These forms compute the operations of bit vectors -/
section
variable {w v : Nat}
theorem cut_toNat (h : 0 < w ∧ w ≤ 64) (x : UInt64) : (cut w h x).toNat = x.toNat % 2 ^ w := by
  rw [cut, BitVec.toNat_ofNatLT, up, and_mask_toNat h]
theorem pair_toNat (h : w = 128) (a b : UInt64) : (pair w h a b).toNat = a.toNat * 2 ^ 64 + b.toNat := by
  rw [pair, BitVec.toNat_ofNatLT, up2]
theorem b2w_toNat (b : Bool) : (b2w b).toNat = if b then 1 else 0 := by cases b <;> rfl
theorem cut_eq (h : 0 < w ∧ w ≤ 64) (x : UInt64) : cut w h x = x.toBitVec.setWidth w := by
  apply BitVec.eq_of_toNat_eq; rw [cut_toNat, BitVec.toNat_setWidth]; rfl
theorem pair_eq (a b : UInt64) : pair 128 rfl a b = a.toBitVec ++ b.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [pair_toNat, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.toBitVec.isLt, Nat.shiftLeft_eq]; rfl
theorem lo_bv (x : BitVec w) : (lo x.toNat).toBitVec = x.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq; rw [UInt64.toNat_toBitVec, lo_toNat_word, BitVec.toNat_setWidth]
theorem hi_bv (x : BitVec w) : (hi x.toNat).toBitVec = (x >>> 64).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toNat_toBitVec, hi_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
theorem pick_true (x y : UInt64) : pick true x y = x := by
  have : (0 : UInt64) - b2w true = -1 := by decide
  simp [pick, this]
theorem pick_false (x y : UInt64) : pick false x y = y := by
  have : (0 : UInt64) - b2w false = 0 := by decide
  simp [pick, this]

theorem badd_eq (h5 : Five w) (hw : Width w) (x y : BitVec w) : badd hw x y = x + y := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt; have := y.isLt
  rcases h5 with rfl | rfl | rfl | rfl | rfl <;>
    simp only [badd, Nat.reduceEqDiff, ↓reduceDIte, cut_toNat, pair_toNat, UInt64.toNat_add, lo_toNat_word, hi_toNat, b2w_toNat,
      BitVec.toNat_add, UInt64.lt_iff_toNat_lt, decide_eq_true_eq] <;> (try split) <;> omega
theorem bsub_eq (h5 : Five w) (hw : Width w) (x y : BitVec w) : bsub hw x y = x - y := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt; have := y.isLt
  rcases h5 with rfl | rfl | rfl | rfl | rfl <;>
    simp only [bsub, Nat.reduceEqDiff, ↓reduceDIte, cut_toNat, pair_toNat, UInt64.toNat_sub, lo_toNat_word, hi_toNat, b2w_toNat,
      BitVec.toNat_sub, UInt64.lt_iff_toNat_lt, decide_eq_true_eq] <;> (try split) <;> omega
theorem wide_mul (x y : Nat) : x * y = (x / 2 ^ 64) * (y / 2 ^ 64) * 2 ^ 128 +
    ((x / 2 ^ 64) * (y % 2 ^ 64) + (x % 2 ^ 64) * (y / 2 ^ 64)) * 2 ^ 64 + (x % 2 ^ 64) * (y % 2 ^ 64) := by
  conv_lhs => rw [← Nat.div_add_mod x (2 ^ 64), ← Nat.div_add_mod y (2 ^ 64)]
  ring
theorem bmul_eq (h5 : Five w) (hw : Width w) (x y : BitVec w) : bmul hw x y = x * y := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  rcases h5 with rfl | rfl | rfl | rfl | rfl <;>
    simp only [bmul, Nat.reduceEqDiff, ↓reduceDIte, cut_toNat, pair_toNat, UInt64.toNat_add, UInt64.toNat_mul, lo_toNat_word, hi_toNat,
      mulhi_toNat, BitVec.toNat_mul]
  iterate 4
    rw [Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show y.toNat < 2 ^ 64 by omega)]; omega
  rw [wide_mul x.toNat y.toNat, Nat.mod_eq_of_lt (show x.toNat / 2 ^ 64 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show y.toNat / 2 ^ 64 < 2 ^ 64 by omega)]
  generalize x.toNat / 2 ^ 64 * (y.toNat / 2 ^ 64) = p
  generalize x.toNat / 2 ^ 64 * (y.toNat % 2 ^ 64) = q
  generalize x.toNat % 2 ^ 64 * (y.toNat / 2 ^ 64) = r
  generalize x.toNat % 2 ^ 64 * (y.toNat % 2 ^ 64) = s
  omega
theorem beq_iff (h5 : Five w) (hw : Width w) (x y : BitVec w) : beq hw x y = true ↔ x = y := by
  have := x.isLt; have := y.isLt
  rw [← BitVec.toNat_inj]
  rcases h5 with rfl | rfl | rfl | rfl | rfl <;>
    simp only [beq, Nat.reduceEqDiff, ↓reduceIte, beq_iff_eq, UInt64.or_eq_zero_iff, UInt64.xor_eq_zero_iff] <;>
    simp only [← UInt64.toNat_inj, lo_toNat_word, hi_toNat] <;> omega
theorem b2w_lex (a b c : Bool) : (b2w a ||| (b2w b &&& b2w c) != 0) = (a || (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem bult_iff (h5 : Five w) (hw : Width w) (x y : BitVec w) : bult hw x y = true ↔ x.toNat < y.toNat := by
  have := x.isLt; have := y.isLt
  rcases h5 with rfl | rfl | rfl | rfl | rfl <;>
    simp only [bult, Nat.reduceEqDiff, ↓reduceIte, b2w_lex, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, lo_toNat_word, hi_toNat] <;> omega
theorem bzext_eq (h5 : Five w) (g5 : Five v) (hw : Width w) (hv : Width v) (x : BitVec w) : bzext hw hv x = x.setWidth v := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rcases h5 with rfl | rfl | rfl | rfl | rfl <;> rcases g5 with rfl | rfl | rfl | rfl | rfl <;>
    simp only [bzext, Nat.reduceEqDiff, ↓reduceDIte, ↓reduceIte, cut_toNat, pair_toNat, lo_toNat_word, hi_toNat, up,
      BitVec.toNat_ofNatLT, BitVec.toNat_setWidth] <;> omega
end

section
variable {w v : Nat}
theorem narrow (h : w ≤ 64) (x : BitVec w) : (x.setWidth 64).setWidth w = x := by
  rw [BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_eq]
theorem halves (x : BitVec 128) : (x >>> 64).setWidth 64 ++ x.setWidth 64 = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [← hi_bv, ← lo_bv, ← pair_eq, pair_toNat, hi_toNat, lo_toNat_word]; omega
theorem band_eq (hw : Width w) (x y : BitVec w) : band hw x y = x &&& y := by
  unfold band
  split
  · next h => subst h; rw [pair_eq, UInt64.toBitVec_and, UInt64.toBitVec_and, ← BitVec.and_append]; simp only [lo_bv, hi_bv, halves]
  · next h => rw [cut_eq, UInt64.toBitVec_and, BitVec.setWidth_and, lo_bv, lo_bv, narrow (hw.resolve_right h).2, narrow (hw.resolve_right h).2]
theorem bor_eq (hw : Width w) (x y : BitVec w) : bor hw x y = x ||| y := by
  unfold bor
  split
  · next h => subst h; rw [pair_eq, UInt64.toBitVec_or, UInt64.toBitVec_or, ← BitVec.or_append]; simp only [lo_bv, hi_bv, halves]
  · next h => rw [cut_eq, UInt64.toBitVec_or, BitVec.setWidth_or, lo_bv, lo_bv, narrow (hw.resolve_right h).2, narrow (hw.resolve_right h).2]
theorem bxor_eq (hw : Width w) (x y : BitVec w) : bxor hw x y = x ^^^ y := by
  unfold bxor
  split
  · next h => subst h; rw [pair_eq, UInt64.toBitVec_xor, UInt64.toBitVec_xor, ← BitVec.xor_append]; simp only [lo_bv, hi_bv, halves]
  · next h => rw [cut_eq, UInt64.toBitVec_xor, BitVec.setWidth_xor, lo_bv, lo_bv, narrow (hw.resolve_right h).2, narrow (hw.resolve_right h).2]
theorem bnot_eq (hw : Width w) (x : BitVec w) : bnot hw x = ~~~x := by
  unfold bnot
  split
  · next h => subst h; rw [pair_eq, UInt64.toBitVec_not, UInt64.toBitVec_not, ← BitVec.not_append]; simp only [lo_bv, hi_bv, halves]
  · next h => rw [cut_eq, UInt64.toBitVec_not, BitVec.setWidth_not (hw.resolve_right h).2, lo_bv, narrow (hw.resolve_right h).2]

theorem shl_bv (a k : UInt64) (h : k.toNat < 64) : (a <<< k).toBitVec = a.toBitVec <<< k.toNat := by
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.toNat_umod]
  congr 1
  exact Nat.mod_eq_of_lt h
theorem shr_bv (a k : UInt64) (h : k.toNat < 64) : (a >>> k).toBitVec = a.toBitVec >>> k.toNat := by
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod]
  congr 1
  exact Nat.mod_eq_of_lt h
theorem sar_bv (a : Int64) (k : UInt64) (h : k.toNat < 64) : (a >>> k.toInt64).toBitVec = a.toBitVec.sshiftRight k.toNat := by
  have : (k.toBitVec.smod 64).toNat = k.toNat :=
    (by decide +kernel : ∀ n < 64, ((BitVec.ofNat 64 n).smod 64).toNat = n) k.toNat h ▸ by simp
  rw [Int64.toBitVec_shiftRight, BitVec.sshiftRight_eq', UInt64.toBitVec_toInt64, this]
theorem sub_word (a b : UInt64) (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  have := a.toNat_lt; rw [UInt64.toNat_sub]; omega
theorem sx_bv (h : 0 < w ∧ w ≤ 64) (a : UInt64) : (sx w a).toBitVec = (a.toBitVec.setWidth w).signExtend 64 := by
  have k : (64 - lo w).toNat = 64 - w := by
    have : (lo w).toNat = w := by rw [lo_toNat_word]; omega
    rw [sub_word _ _ (by rw [this]; exact h.2), this]; rfl
  rw [sx, sar_bv _ _ (by omega), UInt64.toBitVec_toInt64, shl_bv _ _ (by omega), k]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth,
    BitVec.msb_eq_getLsbD_last]
  by_cases c : i < w
  · simp [c, hi, show 64 - w + i < 64 by omega, show ¬ 64 ≤ i by omega]
  · simp [c, hi, show ¬ 64 - w + i < 64 by omega, show ¬ 64 ≤ i by omega, show ¬ 63 < 64 - w by omega, show w - 1 < w by omega,
      show 63 - (64 - w) = w - 1 by omega]
theorem sx_lo (h : 0 < w ∧ w ≤ 64) (x : BitVec w) : (sx w (lo x.toNat)).toBitVec = x.signExtend 64 := by
  rw [sx_bv h, lo_bv, narrow h.2]
theorem sx_toInt (h : 0 < w ∧ w ≤ 64) (x : BitVec w) : (sx w (lo x.toNat)).toInt = x.toInt := by
  rw [← Int64.toInt_toBitVec, sx_lo h, BitVec.toInt_signExtend_of_le h.2]

theorem bshl_eq (hw : Width w) (x : BitVec w) (k : UInt64) (hk : k.toNat < w) : bshl hw x k = x <<< k.toNat := by
  unfold bshl
  split
  · next h =>
    subst h
    by_cases c : k < 64
    · have c' : k.toNat < 64 := c
      have e : (63 - k).toNat = 63 - k.toNat := sub_word 63 k (by show k.toNat ≤ 63; omega)
      simp only [c, decide_true, pick_true]
      rw [pair_eq, UInt64.toBitVec_or, shl_bv _ _ c', shl_bv _ _ c', shr_bv _ _ (by omega), shr_bv _ 1 (by decide), e, lo_bv, hi_bv]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
        UInt64.toNat_one]
      grind
    · have c' : 64 ≤ k.toNat := Nat.le_of_not_lt c
      have e : (k - 64).toNat = k.toNat - 64 := sub_word k 64 c'
      simp only [c, decide_false, pick_false]
      rw [pair_eq, shl_bv _ _ (by omega), e, lo_bv]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, UInt64.toBitVec_zero, BitVec.getLsbD_zero]
      rw [show i - 64 - (k.toNat - 64) = i - k.toNat by omega]
      grind
  · next h =>
    have h' := hw.resolve_right h
    rw [cut_eq, shl_bv _ _ (by omega), lo_bv]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    simp [hi, show i < 64 by omega, show i - k.toNat < 64 by omega]
theorem low_shr (x : BitVec 128) (k : Nat) (hk : k < 64) :
    x.setWidth 64 >>> k ||| ((x >>> 64).setWidth 64 <<< 1) <<< (63 - k) = (x >>> k).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  by_cases c : k + i < 64
  · by_cases d : i < 63 - k
    · simp [c, d, hi]
    · simp [c, hi, show i - (63 - k) < 1 by omega]
  · rw [show 64 + (i - (63 - k) - 1) = k + i by omega]
    simp [c, hi, show ¬ i < 63 - k by omega, show i - (63 - k) < 64 by omega, show ¬ i - (63 - k) < 1 by omega,
      show i - (63 - k) - 1 < 64 by omega]
theorem bshr_eq (hw : Width w) (x : BitVec w) (k : UInt64) (hk : k.toNat < w) : bshr hw x k = x >>> k.toNat := by
  unfold bshr
  split
  · next h =>
    subst h
    by_cases c : k < 64
    · have c' : k.toNat < 64 := c
      have e : (63 - k).toNat = 63 - k.toNat := sub_word 63 k (by show k.toNat ≤ 63; omega)
      simp only [c, decide_true, pick_true]
      rw [pair_eq, UInt64.toBitVec_or, shr_bv _ _ c', shr_bv _ _ c', shl_bv _ _ (by omega), shl_bv _ 1 (by decide), e, lo_bv, hi_bv,
        UInt64.toNat_one, low_shr _ _ c']
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have top := BitVec.getLsbD_of_ge x (k.toNat + i)
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
        UInt64.toNat_one]
      grind
    · have c' : 64 ≤ k.toNat := Nat.le_of_not_lt c
      have e : (k - 64).toNat = k.toNat - 64 := sub_word k 64 c'
      simp only [c, decide_false, pick_false]
      rw [pair_eq, shr_bv _ _ (by omega), e, hi_bv]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have top := BitVec.getLsbD_of_ge x (k.toNat + i)
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, UInt64.toBitVec_zero, BitVec.getLsbD_zero]
      grind
  · next h =>
    have h' := hw.resolve_right h
    rw [cut_eq, shr_bv _ _ (by omega), lo_bv]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have top := BitVec.getLsbD_of_ge x (k.toNat + i)
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    grind
theorem sar63 (a : Int64) : (a >>> 63).toBitVec = a.toBitVec.sshiftRight 63 := sar_bv a 63 (by decide)
theorem bsar_eq (hw : Width w) (x : BitVec w) (k : UInt64) (hk : k.toNat < w) : bsar hw x k = x.sshiftRight k.toNat := by
  unfold bsar
  split
  · next h =>
    subst h
    by_cases c : k < 64
    · have c' : k.toNat < 64 := c
      have e : (63 - k).toNat = 63 - k.toNat := sub_word 63 k (by show k.toNat ≤ 63; omega)
      simp only [c, decide_true, pick_true]
      rw [pair_eq, UInt64.toBitVec_or, Int64.toBitVec_toUInt64, sar_bv _ _ c', shr_bv _ _ c', shl_bv _ _ (by omega), shl_bv _ 1 (by decide), e,
        UInt64.toBitVec_toInt64, lo_bv, hi_bv, UInt64.toNat_one, low_shr _ _ c']
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last, UInt64.toNat_one]
      grind
    · have c' : 64 ≤ k.toNat := Nat.le_of_not_lt c
      have e : (k - 64).toNat = k.toNat - 64 := sub_word k 64 c'
      simp only [c, decide_false, pick_false]
      rw [pair_eq, Int64.toBitVec_toUInt64, Int64.toBitVec_toUInt64, sar63, sar_bv _ _ (by omega), e, UInt64.toBitVec_toInt64, hi_bv]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight,
        BitVec.msb_eq_getLsbD_last]
      grind
  · next h =>
    have h' := hw.resolve_right h
    rw [cut_eq, Int64.toBitVec_toUInt64, sar_bv _ _ (by omega), sx_lo h']
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.msb_signExtend,
      BitVec.msb_eq_getLsbD_last]
    grind
theorem bsext_eq (hw : Width w) (hv : Width v) (x : BitVec w) : bsext hw hv x = x.signExtend v := by
  unfold bsext
  split
  · next h =>
    subst h
    split
    · next g => subst g; rw [pair_eq, lo_bv, hi_bv, halves, BitVec.signExtend_eq]
    · next g =>
      have g' := hw.resolve_right g
      rw [pair_eq, Int64.toBitVec_toUInt64, Int64.toBitVec_toUInt64, sar63, sx_lo g']
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.msb_signExtend,
        BitVec.msb_eq_getLsbD_last]
      grind
  · next h =>
    have h' := hv.resolve_right h
    split
    · next g =>
      subst g
      rw [cut_eq, lo_bv]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
      grind
    · next g =>
      have g' := hw.resolve_right g
      rw [cut_eq, Int64.toBitVec_toUInt64, sx_lo g']
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
      grind
theorem toInt64_toInt (a : UInt64) : a.toInt64.toInt = if 2 * a.toNat < 2 ^ 64 then (a.toNat : Int) else a.toNat - 2 ^ 64 := by
  rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, BitVec.toInt_eq_toNat_cond]; rfl
theorem bneg_iff (hw : Width w) (x : BitVec w) : bneg hw x = true ↔ x.toInt < 0 := by
  unfold bneg
  split
  · next h =>
    subst h
    have := x.isLt
    rw [decide_eq_true_eq, Int64.lt_iff_toInt_lt, toInt64_toInt, hi_toNat, BitVec.toInt_eq_toNat_cond, Int64.toInt_zero]
    split <;> split <;> omega
  · next h => rw [decide_eq_true_eq, Int64.lt_iff_toInt_lt, sx_toInt (hw.resolve_right h), Int64.toInt_zero]
theorem bslt_iff (hw : Width w) (x y : BitVec w) : bslt hw x y = true ↔ x.toInt < y.toInt := by
  unfold bslt
  split
  · next h =>
    subst h
    have := x.isLt; have := y.isLt
    simp only [b2w_lex, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Int64.lt_iff_toInt_lt, toInt64_toInt,
      UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, lo_toNat_word, hi_toNat, BitVec.toInt_eq_toNat_cond]
    split <;> split <;> split <;> split <;> omega
  · next h => rw [decide_eq_true_eq, Int64.lt_iff_toInt_lt, sx_toInt (hw.resolve_right h), sx_toInt (hw.resolve_right h)]
end

/-! ## Tests of overflow -/
section
variable {w : Nat}
theorem utry (ty : UScalarTy) (n : Nat) :
    UScalar.tryMk ty n = if n < 2 ^ ty.numBits then ok ⟨BitVec.ofNat _ n⟩ else fail integerOverflow := by
  unfold UScalar.tryMk UScalar.tryMkOpt
  by_cases h : n < 2 ^ ty.numBits
  · rw [dif_pos (by simpa using h), if_pos h, Result.ofOption, ← UScalar.ofNatCore_bv n h]
  · rw [dif_neg (by simpa using h), if_neg h, Result.ofOption]
theorem itry (ty : IScalarTy) (z : Int) : IScalar.tryMk ty z =
    if -2 ^ (ty.numBits - 1) ≤ z ∧ z < 2 ^ (ty.numBits - 1) then ok ⟨BitVec.ofInt _ z⟩ else fail integerOverflow := by
  unfold IScalar.tryMk IScalar.tryMkOpt
  by_cases h : -2 ^ (ty.numBits - 1) ≤ z ∧ z < 2 ^ (ty.numBits - 1)
  · rw [dif_pos (by simpa using h), if_pos h, Result.ofOption, ← IScalar.ofIntCore_bv z h]
  · rw [dif_neg (by simpa using h), if_neg h, Result.ofOption]
theorem b2w_zero (b : Bool) : b2w b = 0 ↔ b = false := by cases b <;> decide
theorem b2w_and (a b : Bool) : b2w a &&& b2w b = b2w (a && b) := by cases a <;> cases b <;> rfl
theorem off_mask (h : 0 < w ∧ w ≤ 64) (z : UInt64) : z &&& ~~~mask w = 0 ↔ z.toNat < 2 ^ w := by
  have e : z &&& ~~~mask w = 0 ↔ z &&& mask w = z := by
    generalize mask w = m
    simp only [← UInt64.toBitVec_inj, UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_zero, BitVec.eq_of_getLsbD_eq_iff,
      BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    cases z.toBitVec.getLsbD i <;> cases m.toBitVec.getLsbD i <;> simp [hi]
  rw [e, ← UInt64.toNat_inj, and_mask_toNat h]
  exact ⟨fun e => e ▸ Nat.mod_lt _ (Nat.two_pow_pos w), Nat.mod_eq_of_lt⟩
theorem add_over (h5 : Five w) (hw : Width w) (x y : BitVec w) : bult hw (x + y) x = true ↔ ¬ x.toNat + y.toNat < 2 ^ w := by
  have := x.isLt; have := y.isLt
  rw [bult_iff h5, BitVec.toNat_add]
  rcases h5 with rfl | rfl | rfl | rfl | rfl <;> omega
theorem mul_over_wide (x y : BitVec 128) :
    ((b2w (hi x.toNat != 0) &&& b2w (hi y.toNat != 0)) ||| mulhi (hi x.toNat) (lo y.toNat) ||| mulhi (lo x.toNat) (hi y.toNat) |||
      b2w (mulhi (lo x.toNat) (lo y.toNat) + (hi x.toNat * lo y.toNat + lo x.toNat * hi y.toNat) < mulhi (lo x.toNat) (lo y.toNat)) != 0) = true ↔
      ¬ x.toNat * y.toNat < 2 ^ 128 := by
  have hx := x.isLt; have hy := y.isLt
  simp only [bne_iff_ne, ne_eq, UInt64.or_eq_zero_iff, b2w_and, b2w_zero, Bool.and_eq_false_iff, bne_eq_false_iff_eq,
    decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
  simp only [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_mul, mulhi_toNat, lo_toNat_word, hi_toNat, UInt64.toNat_zero]
  rw [wide_mul x.toNat y.toNat, Nat.mod_eq_of_lt (show x.toNat / 2 ^ 64 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show y.toNat / 2 ^ 64 < 2 ^ 64 by omega)]
  have hc : x.toNat / 2 ^ 64 ≤ 2 ^ 64 - 1 := by omega
  have hd : y.toNat / 2 ^ 64 ≤ 2 ^ 64 - 1 := by omega
  have ha : x.toNat % 2 ^ 64 ≤ 2 ^ 64 - 1 := by omega
  have hb : y.toNat % 2 ^ 64 ≤ 2 ^ 64 - 1 := by omega
  generalize x.toNat / 2 ^ 64 = c at *
  generalize y.toNat / 2 ^ 64 = d at *
  generalize x.toNat % 2 ^ 64 = a at *
  generalize y.toNat % 2 ^ 64 = b at *
  have q := Nat.mul_le_mul hc hb
  have r := Nat.mul_le_mul ha hd
  have t := Nat.mul_le_mul ha hb
  by_cases c0 : c = 0
  · subst c0; simp only [Nat.zero_mul, true_or, true_and] at *; omega
  by_cases d0 : d = 0
  · subst d0; simp only [Nat.mul_zero, or_true, true_and] at *; omega
  have p : 0 < c * d := Nat.mul_pos (by omega) (by omega)
  omega
theorem mul_over (h : 0 < w ∧ w ≤ 64) (x y : BitVec w) :
    (mulhi (lo x.toNat) (lo y.toNat) ||| (lo x.toNat * lo y.toNat &&& ~~~mask w) != 0) = true ↔ ¬ x.toNat * y.toNat < 2 ^ w := by
  have hw : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) h.2
  have hx : x.toNat ≤ 2 ^ 64 - 1 := by have := x.isLt; omega
  have hy : y.toNat ≤ 2 ^ 64 - 1 := by have := y.isLt; omega
  have t := Nat.mul_le_mul hx hy
  simp only [bne_iff_ne, ne_eq, UInt64.or_eq_zero_iff, off_mask h]
  simp only [← UInt64.toNat_inj, UInt64.toNat_mul, mulhi_toNat, lo_toNat_word, UInt64.toNat_zero]
  rw [Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show y.toNat < 2 ^ 64 by omega)]
  generalize 2 ^ w = m at *
  omega
theorem wide_zero (y : BitVec 128) : (hi y.toNat ||| lo y.toNat == 0) = true ↔ y.toNat = 0 := by
  have := y.isLt
  simp only [beq_iff_eq, UInt64.or_eq_zero_iff]
  simp only [← UInt64.toNat_inj, lo_toNat_word, hi_toNat, UInt64.toNat_zero]
  omega
theorem lo_small (h : w ≤ 64) (x : BitVec w) : (lo x.toNat).toNat = x.toNat := by
  have hw : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) h
  have := x.isLt
  rw [lo_toNat_word]; omega
end

/-! ## Unsigned integers -/
section
variable {ty : UScalarTy}
@[always_inline, inline] def uadd (x y : UScalar ty) : Result (UScalar ty) :=
  let z := badd (uw ty) x.bv y.bv
  if bult (uw ty) z x.bv then fail integerOverflow else ok ⟨z⟩
@[always_inline, inline] def usub (x y : UScalar ty) : Result (UScalar ty) :=
  if bult (uw ty) x.bv y.bv then fail integerOverflow else ok ⟨bsub (uw ty) x.bv y.bv⟩
@[always_inline, inline] def umul (x y : UScalar ty) : Result (UScalar ty) :=
  let a := lo x.bv.toNat; let b := lo y.bv.toNat
  let over : Bool :=
    if ty.numBits = 128 then
      let c := hi x.bv.toNat; let d := hi y.bv.toNat
      let m := mulhi a b; let s := c * b + a * d
      (b2w (c != 0) &&& b2w (d != 0)) ||| mulhi c b ||| mulhi a d ||| b2w (m + s < m) != 0
    else mulhi a b ||| (a * b &&& ~~~ mask ty.numBits) != 0
  if over then fail integerOverflow else ok ⟨bmul (uw ty) x.bv y.bv⟩
@[noinline] def udivWide (x y : UScalar ty) : UScalar ty := ⟨x.bv / y.bv⟩
@[noinline] def uremWide (x y : UScalar ty) : UScalar ty := ⟨x.bv % y.bv⟩
@[always_inline, inline] def udiv (x y : UScalar ty) : Result (UScalar ty) :=
  if h : ty.numBits = 128 then (if hi y.bv.toNat ||| lo y.bv.toNat == 0 then fail divisionByZero else ok (udivWide x y))
  else if lo y.bv.toNat == 0 then fail divisionByZero
  else ok ⟨cut _ ((uw ty).resolve_right h) (lo x.bv.toNat / lo y.bv.toNat)⟩
@[always_inline, inline] def urem (x y : UScalar ty) : Result (UScalar ty) :=
  if h : ty.numBits = 128 then (if hi y.bv.toNat ||| lo y.bv.toNat == 0 then fail divisionByZero else ok (uremWide x y))
  else if lo y.bv.toNat == 0 then fail divisionByZero
  else ok ⟨cut _ ((uw ty).resolve_right h) (lo x.bv.toNat % lo y.bv.toNat)⟩
/-- Whether a number given by two words lies below the width w. -/
@[always_inline, inline] def below (w : Nat) (s : Nat) : Bool := b2w (lo s < lo w) &&& b2w (hi s == 0) != 0
theorem below_iff {w v : Nat} (h5 : Five w) (g5 : Five v) (s : BitVec v) : below w s.toNat = true ↔ s.toNat < w := by
  have := s.isLt
  simp only [below, bne_iff_ne, ne_eq, b2w_and, b2w_zero, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    UInt64.lt_iff_toNat_lt]
  simp only [← UInt64.toNat_inj, lo_toNat_word, hi_toNat, UInt64.toNat_zero]
  rcases h5 with rfl | rfl | rfl | rfl | rfl <;> rcases g5 with rfl | rfl | rfl | rfl | rfl <;> omega
/-- A signed count of places lies below the width if and only if its bits do. -/
theorem signed_below {w v : Nat} (h5 : Five w) (g5 : Five v) (s : BitVec v) :
    (s.toNat < w ↔ s.toInt ≥ 0 ∧ s.toInt.toNat < w) ∧ (s.toNat < w → s.toInt.toNat = s.toNat) := by
  have := s.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  rcases h5 with rfl | rfl | rfl | rfl | rfl <;> rcases g5 with rfl | rfl | rfl | rfl | rfl <;> split <;> omega
theorem lo_below {w s : Nat} (h5 : Five w) (h : s < w) : (lo s).toNat = s := by rw [lo_toNat_word]; omega
@[always_inline, inline] def ushlU {tys} (x : UScalar ty) (s : UScalar tys) : Result (UScalar ty) :=
  if below ty.numBits s.bv.toNat then ok ⟨bshl (uw ty) x.bv (lo s.bv.toNat)⟩ else fail integerOverflow
@[always_inline, inline] def ushrU {tys} (x : UScalar ty) (s : UScalar tys) : Result (UScalar ty) :=
  if below ty.numBits s.bv.toNat then ok ⟨bshr (uw ty) x.bv (lo s.bv.toNat)⟩ else fail integerOverflow
@[always_inline, inline] def ushlI {tys} (x : UScalar ty) (s : IScalar tys) : Result (UScalar ty) :=
  if below ty.numBits s.bv.toNat then ok ⟨bshl (uw ty) x.bv (lo s.bv.toNat)⟩ else fail integerOverflow
@[always_inline, inline] def ushrI {tys} (x : UScalar ty) (s : IScalar tys) : Result (UScalar ty) :=
  if below ty.numBits s.bv.toNat then ok ⟨bshr (uw ty) x.bv (lo s.bv.toNat)⟩ else fail integerOverflow
@[always_inline, inline] def uand (x y : UScalar ty) : UScalar ty := ⟨band (uw ty) x.bv y.bv⟩
@[always_inline, inline] def uor (x y : UScalar ty) : UScalar ty := ⟨bor (uw ty) x.bv y.bv⟩
@[always_inline, inline] def uxor (x y : UScalar ty) : UScalar ty := ⟨bxor (uw ty) x.bv y.bv⟩
@[always_inline, inline] def unot (x : UScalar ty) : UScalar ty := ⟨bnot (uw ty) x.bv⟩
@[always_inline, inline] def uwadd (x y : UScalar ty) : UScalar ty := ⟨badd (uw ty) x.bv y.bv⟩
@[always_inline, inline] def uwsub (x y : UScalar ty) : UScalar ty := ⟨bsub (uw ty) x.bv y.bv⟩
@[always_inline, inline] def uwmul (x y : UScalar ty) : UScalar ty := ⟨bmul (uw ty) x.bv y.bv⟩
@[always_inline, inline] def ucast (tgt : UScalarTy) (x : UScalar ty) : UScalar tgt := ⟨bzext (uw ty) (uw tgt) x.bv⟩
@[always_inline, inline] def uhcast (tgt : IScalarTy) (x : UScalar ty) : IScalar tgt := ⟨bzext (uw ty) (iw tgt) x.bv⟩
@[always_inline, inline] def udecLt (a b : UScalar ty) : Decidable (a < b) := 
  decidable_of_iff (bult (uw ty) a.bv b.bv = true) (bult_iff (u5 ty) ..)
@[always_inline, inline] def udecLe (a b : UScalar ty) : Decidable (a ≤ b) := 
  decidable_of_iff (bult (uw ty) b.bv a.bv = false) (by rw [← Bool.not_eq_true, bult_iff (u5 ty), Nat.not_lt]; rfl)
end
@[always_inline, inline] def udecEq (ty : UScalarTy) : DecidableEq (UScalar ty) := fun a b => 
  decidable_of_iff (beq (uw ty) a.bv b.bv = true) (by rw [beq_iff (u5 ty)]; cases a; cases b; simp)
theorem b2w_lt {w : Nat} (h5 : Five w) (x : Bool) : up (b2w x) < 2 ^ w := by
  rw [up, b2w_toNat]; rcases h5 with rfl | rfl | rfl | rfl | rfl <;> split <;> omega
@[always_inline, inline] def ufromBool (ty : UScalarTy) (x : Bool) : UScalar ty := ⟨BitVec.ofNatLT (up (b2w x)) (b2w_lt (u5 ty) x)⟩
theorem max_lt_word {ty : UScalarTy} {n : Nat} : n ≤ UScalar.max ty ↔ n < 2 ^ ty.numBits := by
  have := Nat.two_pow_pos ty.numBits
  rw [UScalar.max_def]; omega
@[always_inline, inline] def uforward {ty : UScalarTy} (start : UScalar ty) (n : Usize) : Result (Option (UScalar ty)) :=
  if h : ty.numBits = 128 then never fun _ => (if h : start.val + n.val ≤ UScalar.max ty then ok (some (UScalar.ofNatCore (start.val + n.val) (max_lt_word.1 h))) else ok none)
  else
    let z := lo start.bv.toNat + lo n.bv.toNat
    if b2w (z < lo start.bv.toNat) ||| (z &&& ~~~ mask ty.numBits) != 0 then ok none else ok (some ⟨cut _ ((uw ty).resolve_right h) z⟩)
@[csimp] theorem uadd_eq : @UScalar.add = @uadd := by
  funext ty x y
  simp only [UScalar.add, uadd, utry, badd_eq (u5 ty), add_over (u5 ty), ite_not, UScalar.val, BitVec.ofNat_add, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
@[csimp] theorem usub_eq : @UScalar.sub = @usub := by
  funext ty x y
  unfold UScalar.sub usub
  refine (ite_congr (propext (bult_iff (u5 ty) _ x.bv y.bv)) (fun _ => rfl) fun h => ?_).symm
  have h' : ¬ x.bv.toNat < y.bv.toNat := h
  rw [bsub_eq (u5 ty)]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) x.bv.isLt)).symm
@[csimp] theorem umul_eq : @UScalar.mul = @umul := by
  funext ty x y
  have key {w : Nat} (hw : Width w) (x y : BitVec w) : ((if w = 128 then
      (b2w (hi x.toNat != 0) &&& b2w (hi y.toNat != 0)) ||| mulhi (hi x.toNat) (lo y.toNat) ||| mulhi (lo x.toNat) (hi y.toNat) |||
        b2w (mulhi (lo x.toNat) (lo y.toNat) + (hi x.toNat * lo y.toNat + lo x.toNat * hi y.toNat) < mulhi (lo x.toNat) (lo y.toNat)) != 0
      else mulhi (lo x.toNat) (lo y.toNat) ||| (lo x.toNat * lo y.toNat &&& ~~~mask w) != 0) = true) ↔ ¬ x.toNat * y.toNat < 2 ^ w := by
    split
    · next h => subst h; exact mul_over_wide x y
    · next h => exact mul_over (hw.resolve_right h) x y
  simp only [UScalar.mul, umul, utry, bmul_eq (u5 ty), key (uw ty), ite_not, UScalar.val, BitVec.ofNat_mul, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
@[csimp] theorem udiv_eq : @UScalar.div = @udiv := by
  funext ty x y
  have wide {w : Nat} (h : w = 128) (y : BitVec w) : (hi y.toNat ||| lo y.toNat == 0) = true ↔ y.toNat = 0 := by subst h; exact wide_zero y
  have z : (y.bv != 0) = true ↔ ¬ y.bv.toNat = 0 := by rw [bne_iff_ne, ne_eq, ← BitVec.toNat_inj]; simp
  unfold UScalar.div udiv
  simp only [z, ite_not]
  split
  · next h0 =>
    split
    · next h => rw [if_pos ((wide h _).2 h0)]
    · next h => rw [if_pos (by rw [beq_iff_eq, ← UInt64.toNat_inj, lo_small ((uw ty).resolve_right h).2]; exact h0)]
  · next h0 =>
    split
    · next h => rw [if_neg (mt (wide h _).1 h0)]; rfl
    · next h =>
      have s := @lo_small _ ((uw ty).resolve_right h).2
      rw [if_neg (by rw [beq_iff_eq, ← UInt64.toNat_inj, s]; exact h0)]
      congr 2
      apply BitVec.eq_of_toNat_eq
      rw [cut_toNat, UInt64.toNat_div, s, s, BitVec.udiv_eq, BitVec.toNat_udiv,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.bv.isLt)]
@[csimp] theorem urem_eq : @UScalar.rem = @urem := by
  funext ty x y
  have wide {w : Nat} (h : w = 128) (y : BitVec w) : (hi y.toNat ||| lo y.toNat == 0) = true ↔ y.toNat = 0 := by subst h; exact wide_zero y
  have z : (y.val != 0) = true ↔ ¬ y.bv.toNat = 0 := by rw [bne_iff_ne]; rfl
  unfold UScalar.rem urem
  simp only [z, ite_not]
  split
  · next h0 =>
    split
    · next h => rw [if_pos ((wide h _).2 h0)]
    · next h => rw [if_pos (by rw [beq_iff_eq, ← UInt64.toNat_inj, lo_small ((uw ty).resolve_right h).2]; exact h0)]
  · next h0 =>
    split
    · next h => rw [if_neg (mt (wide h _).1 h0)]; rfl
    · next h =>
      have s := @lo_small _ ((uw ty).resolve_right h).2
      rw [if_neg (by rw [beq_iff_eq, ← UInt64.toNat_inj, s]; exact h0)]
      congr 2
      apply BitVec.eq_of_toNat_eq
      rw [cut_toNat, UInt64.toNat_mod, s, s, BitVec.umod_eq, BitVec.toNat_umod,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) x.bv.isLt)]
@[csimp] theorem ushlU_eq : @UScalar.shiftLeft_UScalar = @ushlU := by
  funext ty tys x s
  unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft ushlU
  refine (ite_congr (propext (below_iff (u5 ty) (u5 tys) s.bv)) (fun h => ?_) fun _ => rfl).symm
  rw [bshl_eq _ _ _ (by rwa [lo_below (u5 ty) h]), lo_below (u5 ty) h]; rfl
@[csimp] theorem ushrU_eq : @UScalar.shiftRight_UScalar = @ushrU := by
  funext ty tys x s
  unfold UScalar.shiftRight_UScalar UScalar.shiftRight ushrU
  refine (ite_congr (propext (below_iff (u5 ty) (u5 tys) s.bv)) (fun h => ?_) fun _ => rfl).symm
  rw [bshr_eq _ _ _ (by rwa [lo_below (u5 ty) h]), lo_below (u5 ty) h]; rfl
@[csimp] theorem ushlI_eq : @UScalar.shiftLeft_IScalar = @ushlI := by
  funext ty tys x s
  obtain ⟨e, v⟩ := signed_below (u5 ty) (i5 tys) s.bv
  have b := below_iff (u5 ty) (i5 tys) s.bv
  unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft ushlI
  by_cases h : s.bv.toNat < ty.numBits
  · rw [if_pos (b.2 h), if_pos (show s.val ≥ 0 from (e.1 h).1), if_pos (show s.toNat < ty.numBits from (e.1 h).2),
      show s.toNat = s.bv.toNat from v h, bshl_eq _ _ _ (by rwa [lo_below (u5 ty) h]), lo_below (u5 ty) h]; rfl
  · rw [if_neg (mt b.1 h)]
    split
    · next c => rw [if_neg (show ¬ s.toNat < ty.numBits from fun d => h (e.2 ⟨c, d⟩))]
    · rfl
@[csimp] theorem ushrI_eq : @UScalar.shiftRight_IScalar = @ushrI := by
  funext ty tys x s
  obtain ⟨e, v⟩ := signed_below (u5 ty) (i5 tys) s.bv
  have b := below_iff (u5 ty) (i5 tys) s.bv
  unfold UScalar.shiftRight_IScalar UScalar.shiftRight ushrI
  by_cases h : s.bv.toNat < ty.numBits
  · rw [if_pos (b.2 h), if_pos (show s.val ≥ 0 from (e.1 h).1), if_pos (show s.toNat < ty.numBits from (e.1 h).2),
      show s.toNat = s.bv.toNat from v h, bshr_eq _ _ _ (by rwa [lo_below (u5 ty) h]), lo_below (u5 ty) h]; rfl
  · rw [if_neg (mt b.1 h)]
    split
    · next c => rw [if_neg (show ¬ s.toNat < ty.numBits from fun d => h (e.2 ⟨c, d⟩))]
    · rfl
@[csimp] theorem uand_eq : @UScalar.and = @uand := by funext ty x y; simp only [UScalar.and, uand, band_eq]
@[csimp] theorem uor_eq : @UScalar.or = @uor := by funext ty x y; simp only [UScalar.or, uor, bor_eq]
@[csimp] theorem uxor_eq : @UScalar.xor = @uxor := by funext ty x y; simp only [UScalar.xor, uxor, bxor_eq]
@[csimp] theorem unot_eq : @UScalar.not = @unot := by funext ty x; simp only [UScalar.not, unot, bnot_eq]
@[csimp] theorem uwadd_eq : @UScalar.wrapping_add = @uwadd := by funext ty x y; simp only [UScalar.wrapping_add, uwadd, badd_eq (u5 ty)]
@[csimp] theorem uwsub_eq : @UScalar.wrapping_sub = @uwsub := by funext ty x y; simp only [UScalar.wrapping_sub, uwsub, bsub_eq (u5 ty)]
@[csimp] theorem uwmul_eq : @UScalar.wrapping_mul = @uwmul := by funext ty x y; simp only [UScalar.wrapping_mul, uwmul, bmul_eq (u5 ty)]
@[csimp] theorem ucast_eq : @UScalar.cast = @ucast := by funext ty tgt x; simp only [UScalar.cast, ucast, bzext_eq (u5 ty) (u5 tgt)]
@[csimp] theorem uhcast_eq : @UScalar.hcast = @uhcast := by funext ty tgt x; simp only [UScalar.hcast, uhcast, bzext_eq (u5 ty) (i5 tgt)]
@[csimp] theorem udecLt_eq : @UScalar.decLt = @udecLt := by funext; exact Subsingleton.elim ..
@[csimp] theorem udecLe_eq : @UScalar.decLe = @udecLe := by funext; exact Subsingleton.elim ..
@[csimp] theorem udecEq_eq : @instDecidableEqUScalar = @udecEq := by funext; exact Subsingleton.elim ..
@[csimp] theorem ufromBool_eq : @UScalar.cast_fromBool = @ufromBool := by
  funext ty x
  have := b2w_lt (u5 ty) true
  cases x <;> simp only [UScalar.cast_fromBool, ufromBool, Bool.false_eq_true, ↓reduceIte] <;> congr 1 <;> apply BitVec.eq_of_toNat_eq <;>
    rw [BitVec.toNat_ofNatLT, BitVec.toNat_ofNat]
  · exact Nat.mod_eq_of_lt this
@[csimp] theorem uforward_eq : @core.iter.range.UScalarStep.forward_checked = @uforward := by
  funext ty start n
  unfold core.iter.range.UScalarStep.forward_checked uforward
  by_cases h : ty.numBits = 128
  · rw [dif_pos h]; rfl
  · have h' := (uw ty).resolve_right h
    have hn : System.Platform.numBits ≤ 64 := by have := System.Platform.numBits_eq; omega
    have hw : 2 ^ ty.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) h'.2
    have a := (lo start.bv.toNat).toNat_lt; have b := (lo n.bv.toNat).toNat_lt
    have sa : (lo start.bv.toNat).toNat = start.val := lo_small h'.2 _
    have sb : (lo n.bv.toNat).toNat = n.val := lo_small hn _
    have e : (b2w (lo start.bv.toNat + lo n.bv.toNat < lo start.bv.toNat) |||
        ((lo start.bv.toNat + lo n.bv.toNat) &&& ~~~mask ty.numBits) != 0) = true ↔ ¬ start.val + n.val ≤ UScalar.max ty := by
      simp only [bne_iff_ne, ne_eq, UInt64.or_eq_zero_iff, off_mask h', b2w_zero, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt,
        UInt64.toNat_add, max_lt_word]
      generalize 2 ^ ty.numBits = m at *
      omega
    rw [dif_neg h]
    simp only [e, ite_not]
    split
    · next c =>
      congr 2
      apply UScalar.eq_of_val_eq
      have := max_lt_word.1 c
      rw [UScalar.ofNatCore_val_eq]
      show _ = (cut _ h' _).toNat
      rw [cut_toNat, UInt64.toNat_add, sa, sb, Nat.mod_eq_of_lt (show start.val + n.val < 2 ^ 64 by omega), Nat.mod_eq_of_lt this]
    · rfl

/-! ## Signed integers -/
section
variable {w : Nat}
theorem bneg_msb (hw : Width w) (x : BitVec w) : bneg hw x = x.msb := by
  rw [BitVec.msb_eq_toInt, Bool.eq_iff_iff, bneg_iff, decide_eq_true_eq]
theorem sadd_over (h5 : Five w) (x y : BitVec w) : ((x ^^^ (x + y)) &&& (y ^^^ (x + y))).msb = true ↔
    ¬ (-2 ^ (w - 1) ≤ x.toInt + y.toInt ∧ x.toInt + y.toInt < 2 ^ (w - 1)) := by
  have := x.isLt; have := y.isLt
  simp only [BitVec.msb_and, BitVec.msb_xor, Bool.and_eq_true, bne_iff_ne, ne_eq]
  simp only [BitVec.msb_eq_decide, decide_eq_decide, BitVec.toNat_add, BitVec.toInt_eq_toNat_cond]
  rcases h5 with rfl | rfl | rfl | rfl | rfl <;> split <;> split <;> omega
theorem ssub_over (h5 : Five w) (x y : BitVec w) : ((x ^^^ y) &&& (x ^^^ (x - y))).msb = true ↔
    ¬ (-2 ^ (w - 1) ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt < 2 ^ (w - 1)) := by
  have := x.isLt; have := y.isLt
  simp only [BitVec.msb_and, BitVec.msb_xor, Bool.and_eq_true, bne_iff_ne, ne_eq]
  simp only [BitVec.msb_eq_decide, decide_eq_decide, BitVec.toNat_sub, BitVec.toInt_eq_toNat_cond]
  rcases h5 with rfl | rfl | rfl | rfl | rfl <;> split <;> split <;> omega
theorem sign_mask (u : UInt64) : (u.toInt64 >>> 63).toUInt64 = if 2 ^ 63 ≤ u.toNat then -1 else 0 := by
  apply UInt64.eq_of_toBitVec_eq
  rw [Int64.toBitVec_toUInt64, sar63, UInt64.toBitVec_toInt64]
  have m : u.toBitVec.getLsbD 63 = decide (2 ^ 63 ≤ u.toNat) := by
    rw [← UInt64.toNat_toBitVec, ← BitVec.msb_eq_decide (w := 64), BitVec.msb_eq_getLsbD_last]
  have e : u.toBitVec.sshiftRight 63 = if u.toBitVec.getLsbD 63 then BitVec.allOnes 64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
    have : (if 63 + i < 64 then u.toBitVec.getLsbD (63 + i) else u.toBitVec.getLsbD (64 - 1)) = u.toBitVec.getLsbD 63 := by
      split
      · congr 1; omega
      · rfl
    rw [this]
    cases u.toBitVec.getLsbD 63
    · simp
    · rw [if_pos rfl, BitVec.getLsbD_allOnes]; simp [hi]
  rw [e, m]
  by_cases c : 2 ^ 63 ≤ u.toNat <;> simp only [c, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> rfl
theorem and_sign (v u : UInt64) : (v &&& (u.toInt64 >>> 63).toUInt64).toNat = if 2 ^ 63 ≤ u.toNat then v.toNat else 0 := by
  rw [sign_mask]; split <;> simp
theorem sign_toNat (u : UInt64) : (u.toInt64 >>> 63).toUInt64.toNat = if 2 ^ 63 ≤ u.toNat then 2 ^ 64 - 1 else 0 := by
  rw [sign_mask]; split <;> rfl
theorem sx_word (h : 0 < w ∧ w ≤ 64) (x : BitVec w) :
    ((sx w (lo x.toNat)).toUInt64.toNat : Int) = if x.toInt < 0 then x.toInt + 2 ^ 64 else x.toInt := by
  have e := sx_toInt h x
  rw [← Int64.toInt64_toUInt64 (sx w (lo x.toNat)), toInt64_toInt] at e
  have := (sx w (lo x.toNat)).toUInt64.toNat_lt
  split at e <;> split <;> omega
theorem sx_self (h5 : Five w) (h : 0 < w ∧ w ≤ 64) (l : UInt64) : (sx w l).toUInt64 = l ↔
    l.toNat < 2 ^ (w - 1) ∨ 2 ^ 64 - 2 ^ (w - 1) ≤ l.toNat := by
  have := l.toNat_lt
  rw [← UInt64.toBitVec_inj, Int64.toBitVec_toUInt64, sx_bv h, ← BitVec.toInt_inj, BitVec.toInt_signExtend_of_le h.2]
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, UInt64.toNat_toBitVec]
  rcases h5 with rfl | rfl | rfl | rfl | rfl <;> split <;> split <;> omega
theorem smul_over (h5 : Five w) (h : 0 < w ∧ w ≤ 64) (x y : BitVec w) (a b : UInt64)
    (ea : a = (sx w (lo x.toNat)).toUInt64) (eb : b = (sx w (lo y.toNat)).toUInt64) :
    (((mulhi a b - (b &&& (a.toInt64 >>> 63).toUInt64) - (a &&& (b.toInt64 >>> 63).toUInt64)) ^^^ ((a * b).toInt64 >>> 63).toUInt64) |||
      ((sx w (a * b)).toUInt64 ^^^ a * b) != 0) = true ↔
      ¬ (-2 ^ (w - 1) ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt < 2 ^ (w - 1)) := by
  have ha := sx_word h x; have hb := sx_word h y
  rw [← ea] at ha; rw [← eb] at hb
  have x0 := BitVec.le_toInt x; have x1 := @BitVec.toInt_lt _ x; have y0 := BitVec.le_toInt y; have y1 := @BitVec.toInt_lt _ y
  simp only [bne_iff_ne, ne_eq, UInt64.or_eq_zero_iff, UInt64.xor_eq_zero_iff, sx_self h5 h]
  simp only [← UInt64.toNat_inj, UInt64.toNat_sub, UInt64.toNat_mul, mulhi_toNat, and_sign, sign_toNat]
  have la := a.toNat_lt; have lb := b.toNat_lt
  have px : x.toInt.natAbs ≤ 2 ^ 63 := by rcases h5 with rfl | rfl | rfl | rfl | rfl <;> omega
  have py : y.toInt.natAbs ≤ 2 ^ 63 := by rcases h5 with rfl | rfl | rfl | rfl | rfl <;> omega
  have qx : x.toInt < 2 ^ 63 := by rcases h5 with rfl | rfl | rfl | rfl | rfl <;> omega
  have qy : y.toInt < 2 ^ 63 := by rcases h5 with rfl | rfl | rfl | rfl | rfl <;> omega
  clear x0 x1 y0 y1
  have p : (x.toInt * y.toInt).natAbs ≤ 2 ^ 63 * 2 ^ 63 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul px py
  have n : ((a.toNat * b.toNat : Nat) : Int) = x.toInt * y.toInt + (if x.toInt < 0 then 2 ^ 64 * y.toInt else 0) +
      (if y.toInt < 0 then 2 ^ 64 * x.toInt else 0) + (if x.toInt < 0 ∧ y.toInt < 0 then 2 ^ 128 else 0) := by
    rw [Int.natCast_mul, ha, hb]
    by_cases c : x.toInt < 0 <;> by_cases d : y.toInt < 0 <;> simp only [c, d, ↓reduceIte, and_self, and_true, and_false] <;> ring
  generalize a.toNat * b.toNat = m at *
  generalize x.toInt * y.toInt = P at *
  generalize x.toInt = A at *
  generalize y.toInt = B at *
  have hm : (2 : Int) ^ (w - 1) = ((2 ^ (w - 1) : Nat) : Int) := by simp
  have hw : 2 ^ (w - 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [hm]
  clear hm
  generalize 2 ^ (w - 1) = k at *
  by_cases c : A < 0 <;> by_cases d : B < 0 <;> simp only [c, d, ↓reduceIte, and_self, and_true, and_false] at ha hb n <;>
    split <;> split <;> split <;> omega
theorem narrow_signed (h : w ≤ 64) (x : BitVec w) : (x.signExtend 64).setWidth w = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega]
end
section
variable {ty : IScalarTy}
@[always_inline, inline] def iadd (x y : IScalar ty) : Result (IScalar ty) :=
  let z := badd (iw ty) x.bv y.bv
  if bneg (iw ty) (band (iw ty) (bxor (iw ty) x.bv z) (bxor (iw ty) y.bv z)) then fail integerOverflow else ok ⟨z⟩
@[always_inline, inline] def isub (x y : IScalar ty) : Result (IScalar ty) :=
  let z := bsub (iw ty) x.bv y.bv
  if bneg (iw ty) (band (iw ty) (bxor (iw ty) x.bv y.bv) (bxor (iw ty) x.bv z)) then fail integerOverflow else ok ⟨z⟩
@[noinline] def imulWide (x y : IScalar ty) : Result (IScalar ty) := IScalar.tryMk ty (x.val * y.val)
@[always_inline, inline] def imul (x y : IScalar ty) : Result (IScalar ty) :=
  if h : ty.numBits = 128 then imulWide x y else
    let a := (sx ty.numBits (lo x.bv.toNat)).toUInt64; let b := (sx ty.numBits (lo y.bv.toNat)).toUInt64
    let l := a * b
    let top := mulhi a b - (b &&& (a.toInt64 >>> 63).toUInt64) - (a &&& (b.toInt64 >>> 63).toUInt64)
    if (top ^^^ (l.toInt64 >>> 63).toUInt64) ||| ((sx ty.numBits l).toUInt64 ^^^ l) != 0 then fail integerOverflow
    else ok ⟨cut _ ((iw ty).resolve_right h) l⟩
@[always_inline, inline] def ishlU {tys} (x : IScalar ty) (s : UScalar tys) : Result (IScalar ty) :=
  if below ty.numBits s.bv.toNat then ok ⟨bshl (iw ty) x.bv (lo s.bv.toNat)⟩ else fail integerOverflow
@[always_inline, inline] def ishrU {tys} (x : IScalar ty) (s : UScalar tys) : Result (IScalar ty) :=
  if below ty.numBits s.bv.toNat then ok ⟨bsar (iw ty) x.bv (lo s.bv.toNat)⟩ else fail integerOverflow
@[always_inline, inline] def ishlI {tys} (x : IScalar ty) (s : IScalar tys) : Result (IScalar ty) :=
  if below ty.numBits s.bv.toNat then ok ⟨bshl (iw ty) x.bv (lo s.bv.toNat)⟩ else fail integerOverflow
@[always_inline, inline] def ishrI {tys} (x : IScalar ty) (s : IScalar tys) : Result (IScalar ty) :=
  if below ty.numBits s.bv.toNat then ok ⟨bsar (iw ty) x.bv (lo s.bv.toNat)⟩ else fail integerOverflow
@[always_inline, inline] def iand (x y : IScalar ty) : IScalar ty := ⟨band (iw ty) x.bv y.bv⟩
@[always_inline, inline] def ior (x y : IScalar ty) : IScalar ty := ⟨bor (iw ty) x.bv y.bv⟩
@[always_inline, inline] def ixor (x y : IScalar ty) : IScalar ty := ⟨bxor (iw ty) x.bv y.bv⟩
@[always_inline, inline] def inot (x : IScalar ty) : IScalar ty := ⟨bnot (iw ty) x.bv⟩
@[always_inline, inline] def iwadd (x y : IScalar ty) : IScalar ty := ⟨badd (iw ty) x.bv y.bv⟩
@[always_inline, inline] def iwsub (x y : IScalar ty) : IScalar ty := ⟨bsub (iw ty) x.bv y.bv⟩
@[always_inline, inline] def iwmul (x y : IScalar ty) : IScalar ty := ⟨bmul (iw ty) x.bv y.bv⟩
@[always_inline, inline] def icast (tgt : IScalarTy) (x : IScalar ty) : IScalar tgt := ⟨bsext (iw ty) (iw tgt) x.bv⟩
@[always_inline, inline] def ihcast (tgt : UScalarTy) (x : IScalar ty) : UScalar tgt := ⟨bsext (iw ty) (uw tgt) x.bv⟩
@[always_inline, inline] def idecLt (a b : IScalar ty) : Decidable (a < b) := 
  decidable_of_iff (bslt (iw ty) a.bv b.bv = true) (bslt_iff ..)
@[always_inline, inline] def idecLe (a b : IScalar ty) : Decidable (a ≤ b) := 
  decidable_of_iff (bslt (iw ty) b.bv a.bv = false) (by rw [← Bool.not_eq_true, bslt_iff, Int.not_lt]; rfl)
theorem half_lt {w n : Nat} (h5 : Five w) (h : (n : Int) < 2 ^ (w - 1)) : n < 2 ^ w := by
  rcases h5 with rfl | rfl | rfl | rfl | rfl <;> omega
@[always_inline, inline] def iofInt (x : Int) (h : -2 ^ (ty.numBits - 1) ≤ x ∧ x < 2 ^ (ty.numBits - 1)) : IScalar ty :=
  match x, h with
  | .ofNat n, h => ⟨BitVec.ofNatLT n (half_lt (i5 ty) (by have := h.2; rw [Int.ofNat_eq_natCast] at this; omega))⟩
  | .negSucc n, h => ⟨bnot (iw ty) (BitVec.ofNatLT n (half_lt (i5 ty) (by have := h.1; rw [Int.negSucc_eq] at this; omega)))⟩
end
@[always_inline, inline] def idecEq (ty : IScalarTy) : DecidableEq (IScalar ty) := fun a b => 
  decidable_of_iff (beq (iw ty) a.bv b.bv = true) (by rw [beq_iff (i5 ty)]; cases a; cases b; simp)
@[always_inline, inline] def ifromBool (ty : IScalarTy) (x : Bool) : IScalar ty := ⟨BitVec.ofNatLT (up (b2w x)) (b2w_lt (i5 ty) x)⟩
@[csimp] theorem iadd_eq : @IScalar.add = @iadd := by
  funext ty x y
  simp only [IScalar.add, iadd, itry, badd_eq (i5 ty), band_eq, bxor_eq, bneg_msb, sadd_over (i5 ty), ite_not, IScalar.val,
    BitVec.ofInt_add, BitVec.ofInt_toInt]
@[csimp] theorem isub_eq : @IScalar.sub = @isub := by
  funext ty x y
  have e : BitVec.ofInt ty.numBits (x.bv.toInt - y.bv.toInt) = x.bv - y.bv := by
    apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_ofInt, BitVec.toInt_sub]
  simp only [IScalar.sub, isub, itry, bsub_eq (i5 ty), band_eq, bxor_eq, bneg_msb, ssub_over (i5 ty), ite_not, IScalar.val, e]
@[csimp] theorem imul_eq : @IScalar.mul = @imul := by
  funext ty x y
  unfold IScalar.mul imul
  by_cases h : ty.numBits = 128
  · rw [dif_pos h]; rfl
  · have h' := (iw ty).resolve_right h
    rw [dif_neg h]
    simp only [itry, smul_over (i5 ty) h' x.bv y.bv _ _ rfl rfl, ite_not, IScalar.val, BitVec.ofInt_mul, BitVec.ofInt_toInt]
    rw [cut_eq, UInt64.toBitVec_mul, Int64.toBitVec_toUInt64, Int64.toBitVec_toUInt64, sx_lo h', sx_lo h', BitVec.setWidth_mul _ _ h'.2,
      narrow_signed h'.2, narrow_signed h'.2]
@[csimp] theorem ishlU_eq : @IScalar.shiftLeft_UScalar = @ishlU := by
  funext ty tys x s
  unfold IScalar.shiftLeft_UScalar IScalar.shiftLeft ishlU
  refine (ite_congr (propext (below_iff (i5 ty) (u5 tys) s.bv)) (fun h => ?_) fun _ => rfl).symm
  rw [bshl_eq _ _ _ (by rwa [lo_below (i5 ty) h]), lo_below (i5 ty) h]; rfl
@[csimp] theorem ishrU_eq : @IScalar.shiftRight_UScalar = @ishrU := by
  funext ty tys x s
  unfold IScalar.shiftRight_UScalar IScalar.shiftRight ishrU
  refine (ite_congr (propext (below_iff (i5 ty) (u5 tys) s.bv)) (fun h => ?_) fun _ => rfl).symm
  rw [bsar_eq _ _ _ (by rwa [lo_below (i5 ty) h]), lo_below (i5 ty) h]; rfl
@[csimp] theorem ishlI_eq : @IScalar.shiftLeft_IScalar = @ishlI := by
  funext ty tys x s
  obtain ⟨e, v⟩ := signed_below (i5 ty) (i5 tys) s.bv
  have b := below_iff (i5 ty) (i5 tys) s.bv
  unfold IScalar.shiftLeft_IScalar IScalar.shiftLeft ishlI
  by_cases h : s.bv.toNat < ty.numBits
  · rw [if_pos (b.2 h), if_pos (show s.val ≥ 0 from (e.1 h).1), if_pos (show s.toNat < ty.numBits from (e.1 h).2),
      show s.toNat = s.bv.toNat from v h, bshl_eq _ _ _ (by rwa [lo_below (i5 ty) h]), lo_below (i5 ty) h]; rfl
  · rw [if_neg (mt b.1 h)]
    split
    · next c => rw [if_neg (show ¬ s.toNat < ty.numBits from fun d => h (e.2 ⟨c, d⟩))]
    · rfl
@[csimp] theorem ishrI_eq : @IScalar.shiftRight_IScalar = @ishrI := by
  funext ty tys x s
  obtain ⟨e, v⟩ := signed_below (i5 ty) (i5 tys) s.bv
  have b := below_iff (i5 ty) (i5 tys) s.bv
  unfold IScalar.shiftRight_IScalar IScalar.shiftRight ishrI
  by_cases h : s.bv.toNat < ty.numBits
  · rw [if_pos (b.2 h), if_pos (show s.val ≥ 0 from (e.1 h).1), if_pos (show s.toNat < ty.numBits from (e.1 h).2),
      show s.toNat = s.bv.toNat from v h, bsar_eq _ _ _ (by rwa [lo_below (i5 ty) h]), lo_below (i5 ty) h]
  · rw [if_neg (mt b.1 h)]
    split
    · next c => rw [if_neg (show ¬ s.toNat < ty.numBits from fun d => h (e.2 ⟨c, d⟩))]
    · rfl
@[csimp] theorem iand_eq : @IScalar.and = @iand := by funext ty x y; simp only [IScalar.and, iand, band_eq]
@[csimp] theorem ior_eq : @IScalar.or = @ior := by funext ty x y; simp only [IScalar.or, ior, bor_eq]
@[csimp] theorem ixor_eq : @IScalar.xor = @ixor := by funext ty x y; simp only [IScalar.xor, ixor, bxor_eq]
@[csimp] theorem inot_eq : @IScalar.not = @inot := by funext ty x; simp only [IScalar.not, inot, bnot_eq]
@[csimp] theorem iwadd_eq : @IScalar.wrapping_add = @iwadd := by funext ty x y; simp only [IScalar.wrapping_add, iwadd, badd_eq (i5 ty)]
@[csimp] theorem iwsub_eq : @IScalar.wrapping_sub = @iwsub := by funext ty x y; simp only [IScalar.wrapping_sub, iwsub, bsub_eq (i5 ty)]
@[csimp] theorem iwmul_eq : @IScalar.wrapping_mul = @iwmul := by funext ty x y; simp only [IScalar.wrapping_mul, iwmul, bmul_eq (i5 ty)]
@[csimp] theorem icast_eq : @IScalar.cast = @icast := by funext ty tgt x; simp only [IScalar.cast, icast, bsext_eq]
@[csimp] theorem ihcast_eq : @IScalar.hcast = @ihcast := by funext ty tgt x; simp only [IScalar.hcast, ihcast, bsext_eq]
@[csimp] theorem idecLt_eq : @IScalar.decLt = @idecLt := by funext; exact Subsingleton.elim ..
@[csimp] theorem idecLe_eq : @IScalar.decLe = @idecLe := by funext; exact Subsingleton.elim ..
@[csimp] theorem idecEq_eq : @instDecidableEqIScalar = @idecEq := by funext; exact Subsingleton.elim ..
@[csimp] theorem ifromBool_eq : @IScalar.cast_fromBool = @ifromBool := by
  funext ty x
  have := b2w_lt (i5 ty) true
  cases x <;> simp only [IScalar.cast_fromBool, ifromBool, Bool.false_eq_true, ↓reduceIte] <;> congr 1 <;> apply BitVec.eq_of_toNat_eq <;>
    rw [BitVec.toNat_ofNatLT, BitVec.toNat_ofNat]
  · exact Nat.mod_eq_of_lt this
@[csimp] theorem iofInt_eq : @IScalar.ofIntCore = @iofInt := by
  funext ty x h
  have e := IScalar.ofIntCore_bv x h
  have g : (iofInt x h).bv = BitVec.ofInt _ x := by
    cases x <;> simp only [iofInt, bnot_eq, BitVec.ofNatLT_eq_ofNat, Int.ofNat_eq_natCast, BitVec.ofInt_natCast,
      BitVec.ofInt_negSucc_eq_not_ofNat]
  exact congrArg IScalar.mk (e.trans g.symm)
end Replay
