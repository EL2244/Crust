import LedgerRules.ByteHash
/-! The code of a key top: 12 planes of 8 words; bit 8 t + j of word i is bit i / 8 of coefficient 32 (i mod 8) + t of polynomial j. -/
namespace EitherOrderSigning
open LedgerRules.ChainCircuits
def num (n : Nat) (f : Nat → Bool) : Nat := ofBits ((List.range n).map f)
def encP (h : Nat → Nat → Nat) : List W4 := (List.range 96).map fun i => W4.ofNat (num 256 fun k => (h (k % 8) (32 * (i % 8) + k / 8)).testBit (i / 8))
def decP (l : List W4) (j n : Nat) : Nat := num 12 fun p => (l.getD (8 * p + n / 32) .z).toNat.testBit (8 * (n % 32) + j)
end EitherOrderSigning
