import Common.Seal
import Graupel.Statement.Problems
import Graupel.Statement.Tamper.Release.Game
/-! # Graupel after the ideal key generation: the game

This game follows KG* of proofs/graupel-keygen.md, section 2, and then signing. The adversary first sees ρ, t, the seed of the
table and the states of the corrupt parties, with no half c0. It names the coset of Γ and a sampler for the seed values. The
game then draws Γ, the seed values, and all errors at width 3.2, and shows the halves c0. From there on the game is that of
Tamper.Release.Game: one change, a test on the errors that no party runs, and the count at a true release.

The game differs from KG* in these points.
* ρ and the seed of the table are uniform and independent. KG* takes both from one coin. Seeds covers each law of the
  seed given ρ, and Written one shown coin, for evaluators that do not read the seed.
* The centre of Γ moves by at most 1 in each entry, and the later change moves Γ by at most 11,900. KG* bounds the sum
  of both moves by 11,900. Sums up to 11,894 fit here (Control.Fits), and Lemma 7 of proofs/graupel-keygen.md stays below that.
* Γ has width 2, where KG* has 2.00172. No claim passes from one to the other.
* The sampler gives the vector k + tp (rest) at once. KG* aborts at an entry above 5,735, since it tests phases alone.
  Here the test reads the seed values after the move that the adversary names.
* The PRF stays real, and the bound pays for it. Claim.Random and Written have forms with random functions.
Opened has the count at the first online round. The protocol of key generation, its hints on errors and further runs are not
covered. -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper (Change Named Short)
open Graupel.Release (Entry)

/-- A real vector with entries of size at most 1. -/
abbrev Coset := {c : Fin 128 → ℝ // ∀ k, |c k| ≤ 1}
/-- The move of the centre of Γ, and a law of integer vectors whose residues are a uniform seed of the generator. -/
structure Choice where
  (centre : Coset) (seeds : PMF (Fin 3 → Parts)) (uniform : seeds.map (fun v => seedOf (0, v)) = unif GeneratorSeed)
/-- Each entry is a discrete Gaussian of width 2 at its centre, cut at distance 28. -/
def cutGamma (s : Pair) (c : Coset) : PMF Gamma :=
  each 128 fun k => let a := gammaCentre s k + c.1 k; given (gauss 2 a) fun z => |z - a| ≤ 28
/-- Errors of width 3.2. A seed row has none beside its value. -/
def narrowError (r : Row) : PMF Parts := match r.kind with | .seed _ => pure 0 | _ => partsOf (gauss 3.2)
def narrowErrors (l : List Row) : PMF (RowValues l) :=
  Seal.wrap ((each _ fun i : Fin l.length => narrowError l[i]).map fun e i => RingSk.reduce _ (RingSk.element (e i)))
abbrev narrowSk : Rows := { rowsSk with noise := narrowErrors rowsUnderSk }
abbrev narrowOk : Rows := { rowsOk with noise := do
  let c := coefficientsOf (gauss 3.2)
  pure (← narrowErrors rowsUnderOk, ringElement (← c), ← each 3 fun _ => c.map ringElement, ← each 20 fun _ => c.map LockRing.element) }
/-- The seed values v + tp e, for errors e of width 3.2. -/
def Choice.values (c : Choice) : PMF (Fin 3 → Parts) :=
  c.seeds.bind fun v => (each 3 fun _ => partsOf (gauss 3.2)).map fun e b => v b + partsMul tp (e b)
/-- The halves c0 under sk and under ok. -/
abbrev Bodies := rowsSk.R × rowsOk.R
def fill (b : Bodies) (T : Table) : Table := { T with bodiesSk := b.1, bodiesOk := b.2 }
/-- New Γ, seed values and halves c0 for the other keys of κ. -/
def Choice.draw (c : Choice) (κ : Keys) : PMF Keys := do
  let Γ ← cutGamma κ.s c.centre; let sk := (κ.sk.1, ← c.values)
  let b ← narrowSk.body κ.table.halvesSk sk (payloadSk sk κ.s Γ)
  let b' ← narrowOk.body κ.table.halvesOk κ.ok (payloadOk sk κ.s.1 κ.g κ.ok)
  pure { κ with table := fill (b, b') κ.table, Γ, sk }
/-- For all keys but a set of chance ε, the evaluator is right at each table, Γ and seed values that pass the tests. -/
def Correct (E : Evaluator) (ε : ℝ) : Prop := keyGenDist.toOuterMeasure {κ | ∃ b Γ w,
  let κ' : Keys := { κ with table := fill b κ.table, Γ, sk := (κ.sk.1, w) }
  ∑ k, (Γ k - gammaCentre κ.s k) ^ 2 ≤ 12230 ^ 2 ∧ Short κ' ∧ ¬ E.Right κ'} ≤ .ofReal ε

variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- A party's state, and then the log and all states, with these halves c0. -/
def fillState (b : Bodies) (s : State E) : State E := { s with secrets := { s.secrets with table := fill b s.secrets.table } }
def fillConfig (b : Bodies) (g : Config (scheme F T N)) : Config (scheme F T N) :=
  ⟨{ g.log with pub := fill b g.log.pub }, fun i => fillState b (g.state i), g.shared⟩
/-- The replies R, and for a choice the reply of the first draw. -/
abbrev Drawn {Q : Type} (R : Q → Type) (D ρ : Type) : Q ⊕ D → Type := Two R fun _ => Option ρ
abbrev Call := (Move (scheme F T N) ⊕ Change) ⊕ Choice
abbrev Reply : Call F T N → Type := Drawn (Named (Moves F T N) Change) Choice Bodies
abbrev Adversary := Given E → Prog (Call F T N) (Reply F T N) (Forgery types)
/-- A view with all halves c0 and the handle set to 0. -/
def hide (y : Given E) : Given E := (fill 0 y.1, fun i => (y.2 i).map fun s => fillState 0 { s with secrets.handle := 0 })
/-- The view and the state at the start. No step runs on the dealer's first halves c0, and no one sees them. -/
def opening : Prog Oracle Oracle.Ans (Given E × Keys × Config (scheme F T N)) := (fun y => (hide y.1, y.2)) <$> Tamper.opening F T N C
/-- The reply to a message that comes before the draw. -/
def refusal : (x : Move (scheme F T N) ⊕ Change) → Named (Moves F T N) Change x | .inl x => Tamper.refusal F T N x | .inr _ => ()
variable (test : Tamper.Release.Test E)
/-- The game's answers. The state says whether the draw was made, and it holds the state of Tamper.Release.Game. -/
def answer : (x : Call F T N) → Bool × (Bool × Keys × Config (scheme F T N)) × List Entry →
    Prog Oracle Oracle.Ans (Reply F T N x × Bool × (Bool × Keys × Config (scheme F T N)) × List Entry)
  | .inl x, s => if s.1 ∨ onBelow Move.isOracle x then (fun r => (r.1, s.1, r.2)) <$> Tamper.Release.answer F T N C test x s.2
      else pure (refusal F T N x, s)
  | .inr c, s => if s.1 then pure (none, s) else (fun κ => let b := (κ.table.bodiesSk, κ.table.bodiesOk)
      (some b, true, (false, κ, fillConfig F T N b s.2.1.2.2), [])) <$> sample (c.draw s.2.1.2.1)
/-- The chance that A makes its choice and a change that leaves all errors short, and then forges on a message with no
released attempt. -/
def forge (A : Adversary F T N) : ℝ := (Env.random Oracle.dist).Pr do
  let y ← opening F T N C
  let r ← (A y.1).serve (answer F T N C test) (false, (false, y.2), [])
  (fun forged => r.2.2.1.1 ∧ Short r.2.2.1.2.1 ∧ forged) <$> Graupel.Release.goal F T N r.2.2.2 r.1 r.2.2.1.2.2
end Graupel.IdealKeygen
