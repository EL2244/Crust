/-!
# Variable-time inversion of public numbers (definitions)

A fast algorithm that may fail or even return a wrong value *proposes* an inverse; one product
checks it, and a slower algorithm is the fallback (as in gnark-crypto and blst).  One possible proposer is a binary GCD whose
comparisons look only at the top words; its exact form, and its blocks with arbitrary outcomes of
the comparisons, are defined here.

This file imports nothing and everything in it is computable.
-/
namespace NistP.Inversion

/-- Accept the proposal if it is canonical and its product with `x` is 1, else fall back. -/
def checkedInverse (M : Int) (propose : Int → Option Int) (fallback : Int → Int) (x : Int) : Int :=
  match propose x with
  | some y => if 0 ≤ y ∧ y < M ∧ y * x % M = 1 then y else fallback x
  | none => fallback x

/-- The state of the binary GCD: the two numbers (`b` odd), two nonnegative cofactors updated by
additions and doublings only, and a sign. -/
structure Bin where
  a : Int
  b : Int
  U : Int
  V : Int
  s : Int
  deriving Repr, DecidableEq

/-- One halving: if `a` is odd, the smaller number is first subtracted from the larger. -/
def Bin.step (t : Bin) : Bin :=
  if t.a % 2 = 0 then ⟨t.a / 2, t.b, t.U, 2 * t.V, t.s⟩
  else if t.a < t.b then ⟨(t.b - t.a) / 2, t.a, t.U + t.V, 2 * t.U, -t.s⟩
  else ⟨(t.a - t.b) / 2, t.b, t.U + t.V, 2 * t.V, t.s⟩

/-- The start for input `x` and modulus `M`. -/
def Bin.start (M x : Int) : Bin := ⟨x, M, 1, 0, 1⟩

/-- Inside a block: the two numbers (of either sign), the block's matrix and its sign. -/
structure BinBlock where
  a : Int
  b : Int
  f0 : Int
  g0 : Int
  f1 : Int
  g1 : Int
  σ : Int

/-- One halving in which the outcome `swap` of the comparison is arbitrary. -/
def BinBlock.step (swap : Bool) (t : BinBlock) : BinBlock :=
  if t.a % 2 = 0 then { t with a := t.a / 2, f1 := 2 * t.f1, g1 := 2 * t.g1 }
  else if swap then ⟨(t.b - t.a) / 2, t.a, t.f0 + t.f1, t.g0 + t.g1, 2 * t.f0, 2 * t.g0, -t.σ⟩
  else ⟨(t.a - t.b) / 2, t.b, t.f0 + t.f1, t.g0 + t.g1, 2 * t.f1, 2 * t.g1, t.σ⟩

/-- `k` halvings from `(a, b)`, with the comparisons `c 0, c 1, ..`. -/
def BinBlock.run (c : Nat → Bool) (a b : Int) : Nat → BinBlock
  | 0 => ⟨a, b, 1, 0, 0, 1, 1⟩
  | k + 1 => (BinBlock.run c a b k).step (c k)

end NistP.Inversion
