/-! # What shorten computes, on numbers below 2^576.  The theorems ask nothing of it but that it is a function. -/
namespace NistP.Small.Shorten

def size (x : Nat) : Nat := if x = 0 then 0 else x.log2 + 1
def less (a b : Nat) : Nat := (a + (2 ^ 576 - b % 2 ^ 576)) % 2 ^ 576
def comb (s x t y : Nat) : Nat := less (s * x) (t * y)

/-- The factors after Euclid's steps on a and b, while b is at least l + 1 -/
def factors (l a b s₀ s₁ t₀ t₁ : Nat) : Nat × Nat × Nat × Nat :=
  if l < b then factors l b (a % b) s₁ (s₀ + a / b * s₁) t₁ (t₀ + a / b * t₁) else (s₀, s₁, t₀, t₁)
termination_by b
decreasing_by exact Nat.mod_lt _ (by omega)

/-- Two pairs (u, v) -/
structure Pairs where
  (u₀ u₁ v₀ v₁ : Nat)

def Pairs.sorted (x : Pairs) : Pairs := if x.u₀ < x.u₁ then ⟨x.u₁, x.u₀, x.v₁, x.v₀⟩ else x
def upright (u a : Nat) : Nat := if u < 2 ^ 575 then a else less 0 a

def turn (h : Nat) (x : Pairs) : Pairs :=
  let k := size x.u₀ - 63
  let least := 2 ^ max (h - k) 32
  let long (a b : Nat) := if x.u₁ / 2 ^ k < least then less a (b * 2 ^ (k + 62 - size x.u₁)) else a
  let (s₀, s₁, t₀, t₁) := factors (least - 1) (x.u₀ / 2 ^ k) (x.u₁ / 2 ^ k) 1 0 0 1
  let (u₀, u₁) := (comb s₀ (long x.u₀ x.u₁) t₀ x.u₁, comb s₁ (long x.u₀ x.u₁) t₁ x.u₁)
  ⟨upright u₀ u₀, upright u₁ u₁, upright u₀ (comb s₀ (long x.v₀ x.v₁) t₀ x.v₁), upright u₁ (comb s₁ (long x.v₀ x.v₁) t₁ x.v₁)⟩

def turns (h : Nat) : Nat → Pairs → Pairs
  | 0, x => x
  | n + 1, x => if size x.sorted.u₁ ≤ h then x.sorted else turns h n (turn h x.sorted)

/-- Large numbers stay as they are. -/
def shorten (h : Nat) (x : Pairs) : Pairs := if x.u₀ < 2 ^ 574 ∧ x.u₁ < 2 ^ 574 then turns h 400 x else x

end NistP.Small.Shorten
