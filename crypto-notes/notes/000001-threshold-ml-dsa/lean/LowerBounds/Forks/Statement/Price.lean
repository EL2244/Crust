import Mathlib
/-! # The price of safety under a fork

Consensus fails, so the adversary can make several blocks final and show each to honest parties of its choice. Blocks
*conflict* if they meet one nonce with different challenges, since two such responses give the key.

**The design.** The key is shared by a polynomial `S` of degree `e`, and nonce `i` by a polynomial `Y i` of degree `y`.
For block `b` with challenge `c i b`, a party's point lies on `Y i + c i b * S + O i b`. Here `O i b` is a sharing of
zero of degree `k b` that serves this nonce and block alone, and `k b = 0` means that there is none. A party that reads
a block makes a binding statement on it. It sends its point once it holds statements on that block from `m b` parties,
its own included.

**The game.** The adversary corrupts the set `C`, holds the shares of `C` and makes their statements on all blocks. For
each nonce it picks the block that each honest party reads, one at most, and the statements that reach it. It cannot
forge the statement of an honest party. It wins if what it holds fixes the key. Values lie in a field and may be any,
so the claims say nothing on what one response shows of a short key. The ring of ML-DSA is a product of 256 fields, and
the claims apply to each. -/
namespace LowerBounds.Forks.Price
open Finset Polynomial

variable {P F I B : Type} [Fintype P] [DecidableEq P] [Field F] [DecidableEq B]

/-- The degrees of the nonces, of the key and of the sharings of zero, and the number of statements on which a point
leaves, for the blocks `B`. -/
structure Rule (B : Type) where
  (y e : ℕ)
  (k m : B → ℕ)

/-- The choices for one nonce of an adversary that corrupts `C`. -/
structure Run (B : Type) (C : Finset P) where
  /-- The block that each party reads, if any. -/
  read : P → Option B
  /-- The parties whose statements on that block reach each party. -/
  heard : P → Finset P
  /-- A statement comes from a corrupt party or from a reader of the same block. -/
  true_statements : ∀ p, ∀ q ∈ heard p, q ∈ C ∨ read q = read p

/-- The honest parties that send their point for block `b`. -/
def Run.senders {C : Finset P} (r : Run B C) (R : Rule B) (b : B) : Finset P :=
  {p | p ∉ C ∧ r.read p = some b ∧ R.m b ≤ #(insert p (r.heard p))}

/-- The sharings of the nonces `I`, of the key and of zero. -/
structure Shares (F I : Type) [Field F] (R : Rule B) where
  Y : I → F[X]
  S : F[X]
  O : I → B → F[X]
  degY : ∀ i, (Y i).natDegree ≤ R.y
  degS : S.natDegree ≤ R.e
  degO : ∀ i b, (O i b).natDegree ≤ R.k b
  zero : ∀ i b, (O i b).eval 0 = 0

variable {R : Rule B} {C : Finset P}

/-- The point at `a` for nonce `i` and block `b`. At `a = 0` it is the response. -/
def Shares.point (s : Shares F I R) (c : I → B → F) (i : I) (b : B) (a : F) : F :=
  (s.Y i).eval a + c i b * s.S.eval a + (s.O i b).eval a

/-- The adversary holds the same values under both sharings. Party `p` has the place `x p`. -/
def Alike (r : I → Run B C) (x : P → F) (c : I → B → F) (s s' : Shares F I R) : Prop :=
  (∀ p ∈ C, s.S.eval (x p) = s'.S.eval (x p) ∧ ∀ i, (s.Y i).eval (x p) = (s'.Y i).eval (x p) ∧
    ∀ b, (s.O i b).eval (x p) = (s'.O i b).eval (x p)) ∧
  ∀ i b, ∀ p ∈ (r i).senders R b, s.point c i b (x p) = s'.point c i b (x p)

/-- What the adversary holds fixes the key. -/
def Fixes (r : I → Run B C) (R : Rule B) (x : P → F) (c : I → B → F) : Prop :=
  ∀ s s' : Shares F I R, Alike r x c s s' → s.S.eval 0 = s'.S.eval 0

/-- What the adversary holds fits each key, with one response for each nonce unchanged, whatever the challenges. -/
def Hides (r : I → Run B C) (R : Rule B) (x : P → F) : Prop :=
  ∃ b : I → B, ∀ c (s : Shares F I R) (key : F), ∃ s', Alike r x c s s' ∧ s'.S.eval 0 = key ∧
    ∀ i, s'.point c i (b i) 0 = s.point c i (b i) 0

/-- The number of parties, the `f` corrupt ones included, that give `d + 1` points on block `b`, one of them honest. -/
def gate (R : Rule B) (f d : ℕ) (b : B) : ℕ := max (d + 1) (max (R.m b) (f + 1))

/-- The degree of the points for block `b`. -/
def Rule.d (R : Rule B) (b : B) : ℕ := max R.y (max R.e (R.k b))

/-- The degree of the difference of the points for two blocks, in which the nonce cancels. -/
def Rule.diff (R : Rule Bool) : ℕ := max R.e (max (R.k false) (R.k true))

/-- **One nonce and two blocks.** Let `N` parties have distinct places other than 0, with `f` corrupt. If no run fixes
the key, the adversary can neither open both blocks, nor open one and then the difference. If `f ≤ e ≤ y`, each run
hides the key once the gates at the degrees `max e (k b)` add up to more than `N + f`. The two halves meet when `e = y`
or each `k b ≥ y`. -/
def Claim : Prop :=
  ∀ (P F : Type) [Fintype P] [DecidableEq P] [Field F] (R : Rule Bool) (C : Finset P) (x : P → F),
    Function.Injective x → (∀ p, x p ≠ 0) →
    (∀ c : Unit → Bool → F, c () false ≠ c () true → (∀ r : Unit → Run Bool C, ¬ Fixes r R x c) →
      Fintype.card P + #C < gate R #C (R.d false) false + gate R #C (R.d true) true ∧
      ∀ b, Fintype.card P + #C < gate R #C (R.d b) b + gate R #C R.diff (!b)) ∧
    (#C ≤ R.e → R.e ≤ R.y →
      Fintype.card P + #C < gate R #C (max R.e (R.k false)) false + gate R #C (max R.e (R.k true)) true →
      ∀ r : Unit → Run Bool C, Hides r R x)

/-- **Any number of nonces and blocks**, with a split of its own for each nonce. If `f ≤ e ≤ y`, each run hides the key
once the gates at the degrees `max f (k b)` of each two blocks add up to more than `N + f`. So statements and sharings
of zero count here, and the degree of the key does not. A run that hides the key does not fix it. -/
def Many : Prop :=
  ∀ (P F I B : Type) [Fintype P] [DecidableEq P] [Field F] [DecidableEq B] [Nonempty B] (R : Rule B) (C : Finset P)
    (x : P → F) (r : I → Run B C), (∀ p, x p ≠ 0) →
    (#C ≤ R.e → R.e ≤ R.y →
      (∀ b b', b ≠ b' → Fintype.card P + #C < gate R #C (max #C (R.k b)) b + gate R #C (max #C (R.k b')) b') →
      Hides r R x) ∧
    (Hides r R x → ∀ c, ¬ Fixes r R x c)

end LowerBounds.Forks.Price
