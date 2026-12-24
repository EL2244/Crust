import Sylvanite.Gen.T.Fp
import Mathlib.Data.Nat.Digits.Defs
/-! Vocabulary for the statements about arithmetic modulo p. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {L : Usize}

/-- The number with base-2^29 digits f 0, ..., f (n - 1). -/
def val29 (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, f i * 2 ^ (29 * i)
/-- Entry i of an array. -/
def g32 (a : Array U32 L) (i : ℕ) : ℕ := a.val[i]!.val
/-- The value of an array of limbs or of columns. -/
def lv (a : Array U32 L) : ℕ := val29 (g32 a) L.val
/-- Every limb is below 2^29. -/
def Norm (a : Array U32 L) : Prop := ∀ i < L.val, g32 a i < 2 ^ 29

/-- The little-endian value of a list of 64-bit words. -/
def wordsVal (w : List U64) : ℕ := Nat.ofDigits (2 ^ 64) (w.map (·.val))
/-- a holds x in Montgomery form. -/
structure Fp.Rep (p : ℕ) (a : fp.Fp L) (x : ZMod p) : Prop where
  norm : Norm a.v
  lt : lv a.v < p
  eq : (lv a.v : ZMod p) = x * 2 ^ (29 * L.val)

/-- The moduli that fp.rs supports on L limbs. -/
structure POk (L p : ℕ) : Prop where
  three : L % 3 = 0
  lo : 6 ≤ L
  hi : L ≤ 30
  odd : p % 2 = 1
  gt : 2 ^ 64 < p
  lt4 : 4 * p ≤ 2 ^ (29 * L)

/-- The limbs of p and the Montgomery constant. -/
structure Mont (P : Array U32 L) (ninv : U64) (p : ℕ) : Prop where
  ok : POk L.val p
  norm : Norm P
  eq : lv P = p
  ninv_lt : ninv.val < 2 ^ 29
  ninv_eq : (ninv.val * g32 P 0 + 1) % 2 ^ 29 = 0

/-- c holds the constants for the modulus p; FpCtx::new establishes it. -/
structure FpCtx.WF (c : fp.FpCtx L) (p : ℕ) : Prop where
  mont : Mont c.p c.ninv p
  one : Fp.Rep p c.one 1
  c64 : Fp.Rep p c.c64 (2 ^ 64)
  r : Fp.Rep p c.r (2 ^ (29 * L.val))
  nwords : c.nwords.val ≤ L.val
  pm2 : wordsVal (c.pm2.val.take c.nwords.val) + 2 = p
  nbytes_lo : p ≤ 256 ^ c.nbytes.val
  nbytes_hi : 8 * c.nbytes.val ≤ 29 * L.val

/-- The entries of v hold f 0, f 1, .... -/
def Fp.RepL (p : ℕ) (v : List (fp.Fp L)) (f : ℕ → ZMod p) : Prop :=
  ∀ i (h : i < v.length), Fp.Rep p v[i] (f i)

end Sylvanite.Impl
