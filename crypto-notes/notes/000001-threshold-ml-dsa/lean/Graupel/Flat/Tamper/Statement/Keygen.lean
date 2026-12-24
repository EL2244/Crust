import Graupel.Flat.Tamper.Statement.Game
import Graupel.Statement.IdealKeygen.Layers
/-! # Flat Graupel after the ideal key generation: the game

The adversary first sees ρ, t, the seed of the table and the states of the corrupt parties, with no half c0, no M_w and
no handle. It makes a choice. The game then draws Γ, the seed values and the halves c0, and shows these halves. From there
on the game is that of Game: one change, the test on errors and the count at the release.

The game is written for any Drawing. With dealt the choice is empty and the values have the dealer's own distribution. The
reductions for Game pass through this form. With ideal it follows the ideal key generation of proofs/graupel-keygen.md, as
Graupel.Statement.IdealKeygen.Game does for the base form, and it differs from the game of proofs/graupel-keygen.md in the same five points.
* ρ and the seed of the table are uniform and independent. That file takes both from one coin. Tamper/Seeds covers this
  in part: a seed g r ρ for a named family g and a coin r, a uniform ρ, the real PRF and evaluators that read no seed.
* The centre of Γ moves by at most 1 in each entry, and the change moves Γ by at most 11,900. That file bounds the sum of
  both moves by 11,900, and sums up to 11,894 fit here (Fits in Graupel/Witness/IdealKeygen/Spec).
* Γ has width 2, where that file has 2.00172.
* The sampler gives the seed values' fixed part at once, and there is no abort at an entry above 5,735.
* The PRF stays real, and the bound pays for it. Keygen.Random in Claim has the form with random functions.
The protocol of key generation is not modelled. -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper (Change Named Short)
open Graupel.IdealKeygen (Choice Coset Drawn cutGamma)

/-- The halves c0 under sk and under ok. -/
abbrev Bodies := rowsSk.R × rowsOk.R
/-- These halves, Γ and the seed values. -/
abbrev Values := Bodies × Gamma × (Fin 3 → Parts)
/-- The keys with these values. -/
def put (κ : Keys) (y : Values) : Keys := { κ with table := IdealKeygen.fill y.1 κ.table, Γ := y.2.1, sk := (κ.sk.1, y.2.2) }
/-- Γ is rounded as the dealer does, or drawn on a coset. -/
def gammas (c : Option Coset) (s : Pair) : PMF Gamma := c.elim (roundedGamma (gammaCentre s)) (cutGamma s)
/-- The choices X, the coset of Γ and the law of the seed values that a choice names, and the errors on the rows under sk
and under ok. -/
structure Drawing where
  (X : Type) (coset : X → Option Coset) (seeds : X → PMF (Fin 3 → Parts)) (noiseSk : PMF rowsSk.R) (noiseOk : PMF rowsOk.R)
/-- The draw for the other keys of κ. -/
def Drawing.draw (G : Drawing) (c : G.X) (κ : Keys) : PMF Values := do
  let Γ ← gammas (G.coset c) κ.s; let w ← G.seeds c; let sk := (κ.sk.1, w)
  let b ← Rows.body { rowsSk with noise := G.noiseSk } κ.table.halvesSk sk (payloadSk sk κ.s Γ)
  let b' ← Rows.body { rowsOk with noise := G.noiseOk } κ.table.halvesOk κ.ok (payloadOk sk κ.s.1 κ.g κ.ok)
  pure ((b, b'), Γ, w)
/-- The ideal key generation: the adversary names the coset and a sampler, and all errors have width 3.2. -/
abbrev ideal : Drawing := ⟨Choice, (some ·.centre), Choice.values, IdealKeygen.narrowSk.noise, IdealKeygen.narrowOk.noise⟩
/-- The dealer's own distribution. -/
abbrev dealt : Drawing := ⟨Unit, fun _ => none, fun _ => rowsSk.secret.map (·.2), rowsSk.noise, rowsOk.noise⟩

namespace Keygen
/-- For all keys but a set of chance ε, the evaluator is right at each table, Γ and seed values that pass the tests. -/
def Correct (E : Evaluator) (ε : ℝ) : Prop := keyGenDist.toOuterMeasure {κ | ∃ y : Values,
  ∑ k, (y.2.1 k - gammaCentre κ.s k) ^ 2 ≤ 12230 ^ 2 ∧ Short (put κ y) ∧ ¬ E.Right (put κ y)} ≤ .ofReal ε

variable (G : Drawing) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The table with these halves c0. -/
def fill (b : Bodies) (t : Table) : Table := { t with toTable := IdealKeygen.fill b t.toTable }
/-- The table with all halves c0 and M_w set to 0. -/
def blank (t : Table) : Table := { fill 0 t with wMatrix := 0 }
/-- A view with such tables and the handle 0. -/
def hide (y : Given E) : Given E :=
  (blank y.1, fun i => (y.2 i).map fun s => { s with secrets := { s.secrets with table := blank s.secrets.table, handle := 0 } })
abbrev Call := (Move (scheme F T N) ⊕ Change) ⊕ G.X
abbrev Reply : Call G F T N → Type := Drawn (Named (Moves F T N) Change) G.X Bodies
abbrev Adversary := Given E → Prog (Call G F T N) (Reply G F T N) (Forgery types)
/-- The reply to a message that comes before the draw. -/
def refusal : (x : Move (scheme F T N) ⊕ Change) → Named (Moves F T N) Change x | .inl x => Tamper.refusal F T N x | .inr _ => ()
/-- The game's answers. The state says whether the draw was made, and it holds the state of Game. The parties take their
table at the change. -/
def answer : (x : Call G F T N) → Bool × Bool × Config (scheme F T N) →
    Prog Oracle Oracle.Ans (Reply G F T N x × Bool × Bool × Config (scheme F T N))
  | .inl x, s => if s.1 ∨ onBelow Move.isOracle x then (fun r => (r.1, s.1, r.2)) <$> Tamper.answer F T N C x s.2
      else pure (refusal F T N x, s)
  | .inr c, s => let g := s.2.2; if s.1 then pure (none, s) else
      (fun y => (some y.1, true, false, ⟨{ g.log with pub := fill y.1 g.log.pub }, g.state, put g.shared y⟩)) <$>
        sample (G.draw c g.shared)
/-- The chance that A makes its choice and a change that leaves all errors short, and then reaches the goal. No step runs
on the dealer's first halves c0, and no one sees them. -/
def chance (win : Goal (scheme F T N) (Forgery types)) (A : Adversary G F T N) : ℝ := (Env.random Oracle.dist).Pr do
  let y ← opening F T N C
  let r ← (A (hide y.1)).serve (answer G F T N C) (false, false, y.2)
  (fun won => r.2.2.1 ∧ Short r.2.2.2.shared ∧ won) <$> win r.1 r.2.2.2
abbrev forge := chance G F T N C (goal F T N)

/-- An adversary of Game as one of this game. It makes the empty choice, reads M_w and the handle of the table that it
gets, and runs A on the whole view. -/
def chosen (A : Tamper.Adversary F T N) : Adversary dealt F T N := fun y => do
  let t := fill ((← call (R := Reply dealt F T N) (Sum.inr ())).getD 0) y.1
  let W ← call (R := Reply dealt F T N) (Sum.inl (Sum.inl (Move.oracle (.inl (.inr (.wMatrix (F.name t.toPublished)))))))
  let t : Table := { t with wMatrix := W }
  (A (t, fun i => (y.2 i).map fun s =>
    { s with secrets := { s.secrets with table := t, handle := F.hash (.sharing t.toPublished T N) } })).via fun x => call (Sum.inl x)
end Keygen
end Graupel.Flat.Tamper
