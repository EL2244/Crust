import Graupel.Keygen.Joins.Statement.Staged
import Graupel.Keygen.Links.Proof.Spare
import Common.OracleGames.Proof.RelayComp
import Common.Tools.Same
/-! # Forms after key generation: what the step to the game with stages asks of a form -/
noncomputable section
namespace Graupel.Keygen.Joins
open Classical Finset Function Common Common.Threshold
open Tamper (Change away)
open Tamper.Release (Test)
open IdealKeygen (seeded fill)
open Turns.Keys (terms)
open Links.Trim (Calm)
variable {O : Type} {RO : O → Type}

/-- The routing fits the law dist of the oracles O. τ s u exchanges the halves at the seeds s and u, and it passes calm calls on. -/
structure Routing.Sound (ρ : Routing O RO) (dist : (z : O) → PMF (RO z)) where
  (τ : Key → Key → (z : O) → Prog O RO (RO z)) (calm : O → Prop)
  route_up : ∀ z, (ρ.up z).via ρ.route = call (Sum.inl z)
  law : ∀ p : Prog O RO Prop, (Env.random (laws Oracle.dist ρ.ν)).Pr (p.via ρ.route) = (Env.random dist).Pr p
  turned : ∀ s u (p : Prog O RO Prop), (Env.random dist).Pr (p.via (τ s u)) = (Env.random dist).Pr p
  up : ∀ s u z, (ρ.up z).via (τ s u) = (turn s u z).via ρ.up
  down : ∀ s u z, (ρ.down z).via (τ s u) = ρ.down z
  still : ∀ s u z, calm z → τ s u z = call z
  calls_up : ∀ z, Law.Calls (fun _ => true) (ρ.up z) 1
  calls_down : ∀ z, Law.Calls (fun _ => true) (ρ.down z) 1
/-- The call is none for the halves c1. -/
def NoHalves : Oracle → Prop | .halvesSk _ | .halvesOk _ => False | _ => True
/-- The record with the seed s and no key outside the committee. -/
def recut (N : ℕ) (s : Key) (p : Secrets) : Secrets := inside N { p with table := seeded s p.table }

variable {E : Evaluator} {Aux Mark X Y α : Type} {S : Scheme (terms Aux Mark) O RO}
/-- The log with the seed s. -/
def reseed (s : Key) (w : Log S) : Log S := ⟨seeded s w.pub, w.events⟩
def Form.lift (P : Form E S X Y α) (N : ℕ) (s : Key) : S.State → S.State := P.dealt.secrets (recut N s)
/-- What the step asks of the form P. -/
structure Form.Fits (P : Form E S X Y α) (T N : ℕ) (C : Finset Party) where
  sound : P.oracles.Sound P.dealt.dist
  (β : Type) (μ : PMF β) (first : Keys → (Party × Party → Key) → β → Party → S.State) (Inv : Party → S.State → Prop)
  noAsk : IsEmpty S.Ask
  deal : P.dealt.deal.Same (keyGen.via P.oracles.up >>= fun κ => sample (unif (Party × Party → Key)) >>= fun K => sample μ >>= fun e =>
    pure (κ, first κ K e, P.shared))
  base : ∀ d, P.dealt.base (P.change d) = d
  change : ∀ κ K e b (κ' : Keys) (d : Change) h i, i ∉ C → d.whole = true → d.handle = some h →
    P.dealt.change (P.change d) κ' i (P.dealt.secrets (fun p => { p with table := fill b p.table }) (first κ K e i)) =
      P.load ⟨i, T, N, d.table (fill b κ.table), h, away C i • ringElement κ'.ok + d.shares i,
        fun j => if j ∈ C then d.keys (min i j, max i j) else K (min i j, max i j)⟩
  load : ∀ s p, P.lift N s (P.load p) = P.load (recut N s p)
  fresh : ∀ p : Secrets, p.N = N → Inv p.id (P.load p)
  step : ∀ (i : Party) run x c st, i.val < N → Inv i st →
    (∀ s, S.step i run x c (P.lift N s st) = (fun y => (y.1, P.lift N s y.2)) <$> S.step i run x c st) ∧
    Leaves (fun y => Inv i y.2) (S.step i run x c st) ∧ Calm (Sum.elim sound.calm fun _ => True) (S.step i run x c st)
  allows : ∀ s w i run x, P.model.allows (reseed s w) i run x ↔ P.model.allows w i run x
  note : ∀ (t t' : Test E) κ κ' s (g g' : Config S) i run x r, (∀ p, t κ (recut N s p) = t' κ' p) → g.log = reseed s g'.log →
    g.state i = P.lift N s (g'.state i) → P.note t κ g (.step i run x) r = P.note t' κ' g' (.step i run x) r
  silent : ∀ t κ g z r, P.note t κ g (.oracle z) r = []
  win : ∀ l a s (g g' : Config S), g.log = reseed s g'.log → P.win l a g = P.win l a g'
  quiet : ∀ l a g, Calm sound.calm (P.win l a g)
end Graupel.Keygen.Joins
