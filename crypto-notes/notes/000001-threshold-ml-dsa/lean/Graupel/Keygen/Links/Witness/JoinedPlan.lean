import Graupel.Keygen.Links.Witness.JoinedSpec
import Graupel.Keygen.Program.Witness.Fixed
import Graupel.Keygen.Whole.Witness.RelayRates
/-! # The parts of the path through all rounds -/
noncomputable section
namespace Graupel.Keygen.Links.Control
open Classical Finset Function Common Common.Threshold Common.Channels Whole
open MoulinUnaided MoulinUnaided.EngineWire MoulinUnaided.Played
open Moulin.Engine (Setup Scene)
open Program.Witness (Yields Exact)

/-- Some values of the cells end in outputs whose shares sum to the rows of a draw with small secrets and true bits. -/
def Rows : Prop := ∃ z out, ∃ d ∈ Whole.Drawn.law.support, d.made.bit = 1 ∧ (∀ p, 2 * |d.made.value p| < Checks.P') ∧
  ∀ (G : Setup) (t : Moulin.Engine.Task G), Yields (Program.layout t) z out ∧ ∀ (D : Scene G) a, D.L = Program.layout D.t → D.t.old.Nonempty →
    Exact D z a → ∑ j ∈ D.t.old, Program.held (Program.unlisted (out.held.map (D.share j (a j).σ))) = d.whole
/-- Coins that give no masks and no errors. -/
def Quiet (c : Coins) : Prop := masks c.1 = Relay.Rates.still ∧ errors c.2.1 = 0
/-- The public oracles on the path. The matrix of projections and the weights are 0. -/
def shown : (z : Public) → z.Ans
  | .inl (.inr (.projection _)) => 0 | .inl (.inr (.claims _)) => 0 | z => z.dist.support_nonempty.some
variable {T N R : ℕ} (J : Joint (Program.setup T N ∅ R))
def answers (c : Coins) : (z : Outer J) → z.Ans | .inl z => shown z | .inr _ => c
/-- The host answers the oracles, and it answers each stream of the session under the key k of its pair. -/
structure Serves {X U : Type} {RX : X → Type} (h : MoulinUnaided.Played.Host (Two (Two Outer.Ans RX) fun _ : Bool × J.Plain => Broad) U) (u : U)
    (c : Coins) (k : Fin N × Fin N → Key) : Prop where
  outer : ∀ z, h (.inl (.inl z)) u (answers J c z) u
  reads : ∀ b x i j, i < j → J.plan.root x = some ((named J, i, j), false) → h (.inr (b, x)) u (J.prf (k (i, j)) (.inl (J.flat x))).1 u
/-- After further calls p, the relay is a path of the game of all rounds. -/
def Core : Prop := ∀ T N R (J : Joint (Program.setup T N ∅ R)) (E : Evaluator) (F : Primitives E) Q n msg, Program.Sized T N ∅ → 0 < Q → N ≤ n →
  ∀ (X U β : Type) (RX : X → Type) h (u₀ u : U) c k, Quiet c → Serves J h u c k →
  ∀ (p : Prog _ (Two (Asking (J.face (fun _ => True) F Q) J.engine) RX) β) a,
    Walk (fun | .inl _ => fun _ _ _ => False | .inr z => h (.inl (.inr z))) p u₀ a u →
    Walk h (reading ⟨0, 0⟩ n fun y => p >>= fun _ => (allRounds J F Q n msg y).via fun x => .ask (.inl x) .ret) u₀ True u
/-- The same in the game with no hand-over. -/
def CoreOwn : Prop := ∀ T N R (J : Joint (Program.setup T N ∅ R)) (E : Evaluator) (F : Primitives E) Q n msg, Program.Sized T N ∅ → 0 < Q → N ≤ n →
  ∀ (X U β : Type) (RX : X → Type) h (u₀ u : U) c k, Quiet c → Serves J h u c k →
  ∀ (p : Prog _ (Two (Asking (J.face (fun _ => True) F Q) J.engine) RX) β) a,
    Walk (fun | .inl _ => fun _ _ _ => False | .inr z => h (.inl (.inr z))) p u₀ a u →
    Walk h (Own.reading ⟨0, 0⟩ n fun y => p >>= fun _ => (eachPasses J F Q msg y).via fun x => .ask (.inl x) .ret) u₀ True u
/-- The caps hold for the relay after any further calls. -/
def Capped : Prop := ∀ T N R (J : Joint (Program.setup T N ∅ R)) (E : Evaluator) (F : Primitives E) Q n msg, 22 * N + 1 ≤ R →
  ∀ (X β : Type) (RX : X → Type) (p : Prog _ (Two (Asking (J.face (fun _ => True) F Q) J.engine) RX) β), p.Calls Sum.isLeft 0 →
    Bounded (fun y => p >>= fun _ => (allRounds J F Q n msg y).via fun x => .ask (.inl x) .ret) 10 0 1281 (22 * N + 1) (N * (21 * N + 25))
end Graupel.Keygen.Links.Control
