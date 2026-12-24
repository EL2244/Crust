import Gyre.Party.Many.Statement.Claim
import Gyre.Records.Quantum.Statement.Claims
/-! # The translator for many records against quantum queries to cSHAKE256

The translator of `Gyre.Party.Many` on a fixed private table answers a query on bytes by at most one typed query, with no change of state.
So the rules on the adversary on bytes pass to the translator, and the bounds of `Gyre.Records.Quantum` hold in the mean over the table.
The typed game is the wider one of `Gyre.Records.Statement.TypedGivers`, which is also won when a newcomer reads vectors of honest givers that disagree. -/
noncomputable section
namespace Gyre.Party.Many.Lifted
open Common Classical Finset
open Gyre.Engine (Setup)
open Gyre.Records (chance Public)
open Gyre.Records.Typed.Givers (client)
open Gyre.Records.Typed.Lifted (busy chained parted sizes)
open Gyre.Party.Bridge (Sizes digestOf mat parsed suiteOf)
open scoped BigOperators
variable {p : Setup} (κ : Fixed) (K : ℕ) (wide : Bool) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)

/-- The calls of the hash. -/
abbrev isHash : Move p → Bool := fun x => x matches .hash _
/-- On each path of positive chance, at most `a` moves other than calls of the hash, and deliveries whose weights `w` sum to at most `F`. -/
def SendsBy {α : Type} (w : Bytes → ℕ) : Prog (Move p) Move.Reply α → ℕ → ℕ → Prop
  | .ret _, _, _ => True
  | .draw l k, a, F => ∀ x ∈ l.support, SendsBy w (k x) a F
  | .ask (.hash _) k, a, F => ∀ r, SendsBy w (k r) a F
  | .ask (.deliver _ b) k, a, F => 1 ≤ a ∧ w b ≤ F ∧ ∀ r, SendsBy w (k r) (a - 1) (F - w b)
  | .ask _ k, a, F => 1 ≤ a ∧ ∀ r, SendsBy w (k r) (a - 1) F
/-- `F` bounds the bytes over nine and `G` the frames, as in `Bounded`. -/
def Sends {α : Type} (P : Prog (Move p) Move.Reply α) (a F G : ℕ) : Prop :=
  SendsBy (fun b => b.length / 9 + 1) P a F ∧ SendsBy (fun b => parsed b.length b) P a G
/-- The translator's answers, where a call of the hash leaves the desk as it is. -/
def answerQ (pub : Public p.N (primitives p κ K)) : (x : Move p) → Desk p → Prog (Calls p κ K ⊕ Label × Input) (Inner p κ K) (x.Reply × Desk p)
  | .hash y, s => hashB κ K wide (y.1, y.2.1) s
  | x, s => answerM κ K wide H E Ends pub x s
/-- The identity keys of the honest parties, as the adversary on bytes gets them. -/
def keysOf (pub : Public p.N (primitives p κ K)) (j : Fin p.N) : Bytes := if j ∈ p.C then [] else pub j
/-- The translator on the private table `g`. -/
def translatorOn (g : Table) (𝒜 : Adversary p) : Records.Typed.Adversary p (primitives p κ K) := fun pub =>
  (fun y : (Bytes × Bytes × Sig) × Desk p => (digestOf y.1.1, y.1.2)) <$> ((𝒜 (keysOf κ K pub)).serve (answerQ κ K wide H E Ends pub) .empty).via
    fun | .inl x => call x | .inr x => pure (g x)
/-- The calls that the translator and the parties below make in moves. -/
def own (p : Setup) (a F : ℕ) : ℕ := callsOf p 0 a F
/-- The counts of moves, and the gains in the games of collisions, hiding and hash chains. The counts in the games are those of the typed `Meets` at the
translator's moves, with the calls `own` added. -/
def Meets (κ : Fixed) (K : ℕ) (𝒜 : Adversary p) (a F G : ℕ) (e₁ x e₂ e₃ : ℝ) : Prop := let a' := movesOf a G; let n := own p a F
  ∀ k, Sends (𝒜 k) a F G ∧ Collide.Resists isHash (𝒜 k) 2 (2 * busy p * a' + 2 * n) (1 / 2 ^ 512) e₁ ∧
    Hide.ResistsBy isHash (𝒜 k) 1 n (1 / 2 ^ 256) x e₂ ∧
    HashChain.Resists isHash (fun _ => true) (𝒜 k) (sizes p (primitives p κ K)) (chained p (primitives p κ K) * a' + n) (parted p * a' + n) e₃
/-- In the wider typed game the translator plays the game with drawn secrets, up to a collision among the digests that it and the parties make, two equal honest
identity keys, and a link key that a task names before it is shown. -/
def TranslatesBy : Prop := ∀ wide (p : Setup) κ K H E Ends dec (𝒜 : Adversary p) (NG N a F G : ℕ) (e₁ x e₂ e₃ : ℝ), Coded wide p → Sizes κ →
  Decoder.Good dec → 0 ≤ e₁ → Meets κ K 𝒜 a F G e₁ x e₂ e₃ → Drawn.game p κ K H E Ends dec wide NG N 𝒜 ≤
    (𝔼 g, chance p.C False (client enc (mat E) (suiteOf wide) H E NG N (translatorOn κ K wide H E Ends g 𝒜))) + e₁ + alike p κ + ahead p κ K a
/-- The rules pass through the translator. -/
def Passes : Prop := ∀ wide (p : Setup) κ K H E Ends (𝒜 : Adversary p) (a F G : ℕ) (e₁ x e₂ e₃ : ℝ) g, Meets κ K 𝒜 a F G e₁ x e₂ e₃ →
  Records.Typed.Lifted.Meets (translatorOn κ K wide H E Ends g 𝒜) (movesOf a G) e₁ x e₂ e₃
/-- Before the private table is fixed, a query makes no move and no draw, leaves the desk as it is, and reads at most one typed and one private value.
The moves read at most `own p a F` private values. -/
def Reads : Prop := ∀ wide (p : Setup) κ K H E Ends pub, let h := answerQ (p := p) κ K wide H E Ends pub
  (∀ x s, isHash x → ∃ f, Law.Plain (· matches .inl (.inl _) | .inr _) f 2 ∧ Law.Calls Sum.isLeft f 1 ∧ Law.Calls Sum.isRight f 1 ∧ h x s = (·, s) <$> f) ∧
  ∀ (α : Type) (P : Prog (Move p) Move.Reply α) a F G, Sends P a F G →
    Law.Own isHash Sum.isRight h P .empty (own p a F)
end Gyre.Party.Many.Lifted
