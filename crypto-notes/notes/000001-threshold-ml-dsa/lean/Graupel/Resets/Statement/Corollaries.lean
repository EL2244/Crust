import Graupel.KeySeed.Statement
import Graupel.Resets.Statement.Solvers
import Graupel.Statement.StrongCorollaries
/-! # Graupel under copies: the bound with two terms replaced, and with a dealer on seeds

The generator's term stays or gives way to 60 terms on LWE modulo 769, which is no usual instance. Key-only forgery stays,
or gives way to MLWE and SelfTargetMSIS with two calls of the hash, or to EUF-CMA of the stock signer. At the two later
counts the factor 2 ^ 1.21 falls on that whole term. The other terms stay, and Graupel.Statement.Corollaries says what
the replacements assume. No claim here counts the calls of the further solvers.

The dealer on seeds is that of Graupel.KeySeed.Statement, with its two further random oracles and its limits. -/
noncomputable section
namespace Graupel.Resets
open Classical Finset Function Common Graupel.Falls

/-- The bound with x in place of the generator's term and y in place of the forger's chance. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary E) (qH M : ℕ) (k : Count),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded A qH M → let B := central F T N C A
  forge F T N C k A ≤ bound (calls qH M) ε (advPrf F T N C A k + advCollision F T N C A)
    (Signer.advOpening k.late B + Signer.advCircular k.late B + x ((Solver.generator F T N C k.late).run A ()) + Signer.advLock k.late B)
    ((if k.late then 2 ^ (1.21 : ℝ) else 1) * y ((Solver.forger F T N C k.late).run A))
/-- Each choice of the two terms, and the stock signer. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)

/-- The game, from the dealer's keys on. -/
def fromKeys {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (k : Count) :
    KeySeed.Keyed Oracle.Ans Move.Reply (Given E) (Bytes × Sig) where
  σ := World E × Unit
  ν := Oracle.dist
  up := call
  start κ := do
    let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
    let state (i : Party) := dealt F T N κ.table (ringElement κ.ok + ∑ j, ((i.val + 1 : ℕ) : ZQ) ^ (j.val + 1) • a j)
      (fun j => K (min i j, max i j)) i
    pure ((κ.table, fun i => if i ∈ C then some (state i) else none), ⟨κ.table, state, []⟩, ())
  answer := hosting C call fun p x u => (·, u) <$> primitives F p.keys x
  win f g := (· = true) <$> verdict F C call k f g.1
/-- With direct draws this is the game of Game. With at most D seeds, and qS calls of the two oracles that expand them, the
bound holds for the adversary for direct draws, plus the price of guessing a seed. -/
def Seeded : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (k : Count),
  (∀ B, (fromKeys F T N C k).chance B = forge F T N C k B) ∧
  ∀ (ε : ℝ) (A : KeySeed.Searcher _ _ _) (qH qS M D : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
    Bounded (KeySeed.unseeded A) qH M → (∀ i, Law.Calls Sum.isRight (A i) qS) →
    (fromKeys F T N C k).seeded D A ≤ limit F T N C (KeySeed.unseeded A) k ε qH M + KeySeed.loss qS D
end Graupel.Resets
