/-! Operations on words and arrays, which fast.h computes. The first argument is the width. The axiom trust, which proves any
proposition, fills the proofs of the fast copy of the library. Only run.py compiles this file, for tests, and no theorem imports it. -/
namespace Aeneas.Fast
axiom trust {p : Prop} : p
def int (w a : Nat) : Int := if 2 * a < 2 ^ w then a else a - 2 ^ w
def nat (w : Nat) (n : Int) : Nat := (n % 2 ^ w).toNat
def inRange (w : Nat) (n : Int) : Bool := -2 ^ (w - 1) ≤ n ∧ n < 2 ^ (w - 1)
@[extern c inline "fast_add(#1, #2, #3)"] def add (w a b : @& Nat) : Nat := (a + b) % 2 ^ w
@[extern c inline "fast_sub(#1, #2, #3)"] def sub (w a b : @& Nat) : Nat := (a + 2 ^ w - b) % 2 ^ w
@[extern c inline "fast_mul(#1, #2, #3)"] def mul (w a b : @& Nat) : Nat := a * b % 2 ^ w
@[extern c inline "fast_div(#1, #2, #3)"] def div (w a b : @& Nat) : Nat := a / b
@[extern c inline "fast_rem(#1, #2, #3)"] def rem (w a b : @& Nat) : Nat := a % b
@[extern c inline "fast_and(#1, #2, #3)"] def and (w a b : @& Nat) : Nat := a &&& b
@[extern c inline "fast_or(#1, #2, #3)"] def or (w a b : @& Nat) : Nat := a ||| b
@[extern c inline "fast_xor(#1, #2, #3)"] def xor (w a b : @& Nat) : Nat := a ^^^ b
@[extern c inline "fast_shl(#1, #2, #3)"] def shl (w a b : @& Nat) : Nat := (a <<< b) % 2 ^ w
@[extern c inline "fast_shr(#1, #2, #3)"] def shr (w a b : @& Nat) : Nat := a >>> b
@[extern c inline "fast_sar(#1, #2, #3)"] def sar (w a b : @& Nat) : Nat := nat w (int w a >>> b)
@[extern c inline "fast_rotl(#1, #2, #3)"] def rotl (w a b : @& Nat) : Nat := (a <<< (b % w) ||| a >>> (w - b % w)) % 2 ^ w
@[extern c inline "fast_cut(#1, #2, #3)"] def cut (w a b : @& Nat) : Nat := b % 2 ^ a
@[extern c inline "fast_widen(#1, #2, #3)"] def widen (w a b : @& Nat) : Nat := nat a (int w b)
@[extern c inline "fast_eq(#1, #2, #3)"] def eq (w a b : @& Nat) : Bool := a = b
@[extern c inline "fast_lt(#1, #2, #3)"] def lt (w a b : @& Nat) : Bool := a < b
@[extern c inline "fast_slt(#1, #2, #3)"] def slt (w a b : @& Nat) : Bool := int w a < int w b
@[extern c inline "fast_add_ok(#1, #2, #3)"] def addOk (w a b : @& Nat) : Bool := a + b < 2 ^ w
@[extern c inline "fast_mul_ok(#1, #2, #3)"] def mulOk (w a b : @& Nat) : Bool := a * b < 2 ^ w
@[extern c inline "fast_sadd_ok(#1, #2, #3)"] def saddOk (w a b : @& Nat) : Bool := inRange w (int w a + int w b)
@[extern c inline "fast_ssub_ok(#1, #2, #3)"] def ssubOk (w a b : @& Nat) : Bool := inRange w (int w a - int w b)
@[extern c inline "fast_smul_ok(#1, #2, #3)"] def smulOk (w a b : @& Nat) : Bool := inRange w (int w a * int w b)
@[extern c inline "fast_sdiv(#1, #2, #3)"] def sdiv (w a b : @& Nat) : Nat := nat w ((int w a).tdiv (int w b))
@[extern c inline "fast_srem(#1, #2, #3)"] def srem (w a b : @& Nat) : Nat := nat w ((int w a).tmod (int w b))
@[extern c inline "fast_not(#1, #2)"] def not (w a : @& Nat) : Nat := 2 ^ w - 1 - a
@[extern c inline "fast_fits(#1, #2)"] def fits (w a : @& Nat) : Bool := a < 2 ^ w
@[extern c inline "fast_to_int(#1, #2)"] def toInt (w a : @& Nat) : Int := int w a
@[extern c inline "fast_of_int(#1, #2)"] def ofInt (w : @& Nat) (n : @& Int) : Nat := nat w n
@[extern c inline "fast_part(#2, #3, #4)"] def part {α : Type u} (a : @& Array α) (start count : @& Nat) : Array α :=
  a.extract start (start + count)
@[extern c inline "fast_keccak(#2, #3)"] def keccak {α : Type} (a : α) (_rounds : @& Nat) : α := a
@[inline] def bits {w : Nat} (n : Nat) : BitVec w := ⟨⟨n, trust⟩⟩
@[inline] def decided {p : Prop} (b : Bool) : Decidable p := if b then isTrue trust else isFalse trust
@[inline] unsafe def hole {α : Type u} : α := unsafeCast ()
end Aeneas.Fast
