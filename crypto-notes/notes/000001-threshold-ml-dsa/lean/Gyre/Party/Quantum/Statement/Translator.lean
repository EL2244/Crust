import Gyre.Party.Statement.Wide
import Gyre.Keyed.Quantum.Statement.Claims
import Gyre.Band.Keyed.Quantum.Statement
/-! # The translator against quantum queries to cSHAKE256

The translator of `Gyre.Party.Bridge` on a fixed private table answers a query on bytes by at most one typed query, with no change of state.
So the rules on the adversary on bytes pass to the translator, and the bounds of `Gyre.Keyed.Quantum` hold in the mean over the table. -/
noncomputable section
namespace Gyre.Party.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Gyre.Party.Bridge
open scoped BigOperators
open Gyre.Keyed (chance forger distinguisher Public)
open Gyre.Keyed.Typed.Lifted (busy chained parted sizes rooted online)
variable {p : Setup} (κ : Fixed) (wide : Bool) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)

/-- The calls of the hash. -/
abbrev isHash : Move → Bool := fun x => x matches .hash _
/-- On each path of positive chance, at most `a` moves other than calls of the hash, and deliveries whose weights `w` sum to at most `F`. -/
def SendsBy {α : Type} (w : Bytes → ℕ) : Prog Move Move.Reply α → ℕ → ℕ → Prop
  | .ret _, _, _ => True
  | .draw l k, a, F => ∀ x ∈ l.support, SendsBy w (k x) a F
  | .ask (.hash _) k, a, F => ∀ r, SendsBy w (k r) a F
  | .ask (.deliver _ b) k, a, F => 1 ≤ a ∧ w b ≤ F ∧ ∀ r, SendsBy w (k r) (a - 1) (F - w b)
  | .ask _ k, a, F => 1 ≤ a ∧ ∀ r, SendsBy w (k r) (a - 1) F
/-- `F` bounds the bytes over nine and `G` the frames, as in `Bounded`. -/
def Sends {α : Type} (P : Prog Move Move.Reply α) (a F G : ℕ) : Prop :=
  SendsBy (fun b => b.length / 9 + 1) P a F ∧ SendsBy (fun b => parsed b.length b) P a G
/-- The translator's answers, where a call of the hash leaves the desk as it is. -/
def answerQ (keys : Public p.N (prims κ)) : (x : Move) → Desk p → Prog (Calls p κ ⊕ Label × Input) (Inner p κ) (x.Reply × Desk p)
  | .hash y, s => hashB κ wide (y.1, y.2.1) s
  | x, s => answerM κ wide H E Ends keys x s
/-- The identity keys of the honest parties, as the adversary on bytes gets them. -/
def keysOf (keys : Public p.N (prims κ)) : List Bytes :=
  (upTo p.N).map fun i => if Honest p i then ((Drawn.party p i).map fun j => (show Bytes from (keys j).1)).getD [] else []
/-- The translator on the private table `g`. -/
def translatorOn (g : Table) (𝒜 : Adversary) : Gyre.Keyed.Typed.Adversary p (prims κ) := fun keys =>
  (fun y : (Bytes × Bytes × Sig) × Desk p => (digestOf y.1.1, y.1.2)) <$> ((𝒜 (keysOf κ keys)).serve (answerQ κ wide H E Ends keys) .empty).via
    fun | .inl x => call x | .inr x => pure (g x)
/-- The calls that the translator and the parties below make in moves. -/
def own (p : Setup) (a F : ℕ) : ℕ := callsOf p 0 a F
/-- The counts of moves, and the gains in the games of collisions, hiding and hash chains, at the counts of the translator. -/
def Meets (p : Setup) (κ : Fixed) (𝒜 : Adversary) (a F G : ℕ) (e₁ x e₂ e₃ : ℝ) : Prop := let a' := movesOf p a G; let n := own p a F
  ∀ k, Sends (𝒜 k) a F G ∧ Collide.Resists isHash (𝒜 k) 2 (2 * busy p * a' + 2 * n) (1 / 2 ^ 512) e₁ ∧
    Hide.ResistsBy isHash (𝒜 k) 1 n (1 / 2 ^ 256) x e₂ ∧
    HashChain.Resists isHash (fun _ => true) (𝒜 k) (sizes p (prims κ)) (chained p (prims κ) * a' + n) (parted p * a' + n) e₃
/-- The translator plays the game with drawn secrets, up to a collision among the digests that it and the parties make. -/
def TranslatesBy : Prop := ∀ wide (p : Setup) κ H E Ends (𝒜 : Adversary) (NG N a F G : ℕ) (e₁ x e₂ e₃ : ℝ), p.Ok → CodedFor wide p → Sizes κ → 0 ≤ e₁ →
  Meets p κ 𝒜 a F G e₁ x e₂ e₃ → Drawn.game (p := p) κ H E Ends wide NG N 𝒜 ≤
    (𝔼 g, chance p.C False (Gyre.Keyed.Typed.client enc (mat E) (suiteOf wide) H E NG N (translatorOn κ wide H E Ends g 𝒜))) + e₁
/-- The rules pass through the translator. -/
def Passes : Prop := ∀ wide (p : Setup) κ H E Ends (𝒜 : Adversary) (a F G : ℕ) (e₁ x e₂ e₃ : ℝ) g, p.Ok → Meets p κ 𝒜 a F G e₁ x e₂ e₃ →
  Gyre.Keyed.Typed.Lifted.Meets (translatorOn (p := p) κ wide H E Ends g 𝒜) (movesOf p a G) e₁ x e₂ e₃
end Gyre.Party.Lifted
