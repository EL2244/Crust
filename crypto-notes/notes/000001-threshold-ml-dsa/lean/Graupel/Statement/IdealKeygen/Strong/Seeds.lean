import Graupel.Statement.IdealKeygen.Seeds
import Graupel.Statement.IdealKeygen.Strong.Claim
/-! # Graupel after the ideal key generation: the strong form by points, with a seed of the table that depends on ρ

This is the claim of IdealKeygen.Seeds for lists of signatures, with its limits. It asks for an evaluator that does not read
the seed of the table, and it covers classical adversaries alone. The law of the seed is no program. -/
noncomputable section
namespace Graupel.IdealKeygen.Strong
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper.Release (Opens Test)
variable (seeds : Key → PMF Key) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The game of forge on keys whose seed of the table has the law seeds given ρ. -/
def forgeTied (test : Test E) (A : Lister F T N) : ℝ := (Env.random Oracle.dist).Pr do
  let κ ← tiedKeys seeds; let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let s (i : Party) : State E := ⟨Graupel.Release.dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩
  let G := course F T N C test
  let y := G.start ((κ.table, fun i => if i ∈ C then some (s i) else none), κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, s, ()⟩)
  let r ← (A y.1).serve G.answer y.2
  (fun won => G.passed r.2 ∧ won) <$> Graupel.Release.Marks.pointGoal F T N (Tamper.Strong.blank (G.record r.2)) r.1 (G.config r.2)
/-- The adversary for the game with independent seeds. -/
def reseeded (A : Lister F T N) : Lister F T N := fun y => do
  let s ← sample (seeds y.1.ρ)
  Prod.fst <$> (A (seeded s y.1, fun i => (y.2 i).map fun u => { u with secrets.table := seeded s u.secrets.table })).serve
    (exchange F T N s y.1) 0
/-- At a true release and by answered attempts the two games have one chance, a uniform seed gives the game of Claim, and the
adversary keeps its counts and the length of its list. -/
def Reseeds : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C seeds (A : Lister F T N), Blind E → let A' := reseeded seeds F T N A
  (∀ test ∈ [Opens, Tamper.Release.Answered], forgeTied seeds F T N C test A = forge F T N C test A') ∧
  (∀ test, forgeTied (fun _ => unif Key) F T N C test A = forge F T N C test A) ∧
  ∀ n, ((∀ x, Law.Calls (isOracle F T N) (A x) n) → ∀ x, Law.Calls (isOracle F T N) (A' x) n) ∧
    ((∀ x, Law.Calls (!isOracle F T N ·) (A x) n) → ∀ x, Law.Calls (!isOracle F T N ·) (A' x) n) ∧
    ((∀ x, Leaves (·.2.2.length ≤ n) (A x)) → ∀ x, Leaves (·.2.2.length ≤ n) (A' x))
end Graupel.IdealKeygen.Strong
