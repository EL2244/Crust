import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Chain.GateInst
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Majority.Link.StringLaw
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.Shared.Calls
import MoulinUnaided.Whole.Game
open Common.ExpandA MoulinUnaided.Box MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.DigestLayer.OnKeys MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Pairwise
noncomputable section
namespace MoulinUnaided.Whole.Real
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.Pairwise.OnHosts (started)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (closed pinned)
open MoulinUnaided.Whole.CrsLayer (Values Unset)
open Shared.Gauss (Key)
open _root_.Common (Gains Sends)
open Common.ExpandA (Apart With widen expandA shake)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} (l : Places) (k : Kit G) (last : α → State G → X Bool)

abbrev sole := Lines.one l k.base last
abbrev told := OnKeys.game (family l k last).B k.A (ProtocolLayer.telling G) k.nb (family l k last).route (family l k last).Λ
  (fun _ => []) false
abbrev free : Low l k last ⊕ OnHosts.Public k.N → Bool := isOra _ _
variable {l k last} in
def held (t : (told l k last).σ) : Values := (t.2.lines 0).2.1.2.2.2.2.1
def streamed : (z : (told l k last).Z) →
    Prog (ExpandA.Spot ⊕ (told l k last).Z) (With (told l k last).V) ((told l k last).V z)
  | .inl (.a rho) => expandA shake rho | z => call (Sum.inr z)
def sorted : (z : (told l k last).Z) →
    Prog (Key ⊕ (told l k last).Z) (Apart (told l k last).V) ((told l k last).V z)
  | .inl (.a rho) => .ask (.inl rho) .ret | z => .ask (.inr z) .ret
abbrev broad := widen (told l k last) (Whole l k last) (streamed l k last)
abbrev wide : ExpandA.Ask (Whole l k last) → Bool := ExpandA.Ask.isOra (free l k last)
def Lifts : Prop := ∀ A (v : Gains) M, v.Bounds (wide l k last) A → Sends (wide l k last) A M →
  let B := (toMat l k last).run A
  ((v.under (· + 1) 0).Bounds (free l k last) B ∧ Sends (free l k last) B M) ∧ ∀ x, (told l k last).chance B ≤ x →
    (broad l k last).chance A ≤ plusShort v (30 * ((21546 + 7 * (M + 1)) * (M + 2))) x
def Lawful : Prop := ∀ x, ∃ Good view Has, (Lines.on (family l k last).B ((family l k last).S x)).Lawful ((family l k last).Λ.at x) Good view Has
def Fits : Prop := ∀ (G : Box.Setup) (α : Type) l (k : Kit G) (last : α → State G → X Bool), (G.Ok → Lawful l k last) ∧
  Lines.Shares (family l k last).B (family l k last).Λ (family l k last).ask ∧ (family l k last).Counts 2048
def Netted : Prop :=
  ∀ τ : Tab KemCode.Ans, (∀ p, (τ (.inr p)).isSome) → ∀ p, let Γ := started (closed (pinned (code l k last) τ)) p
    ∃ g : Pairwise.Ghost (seen l k last).tabled, Pairwise.Lawful (Pairwise.below Γ) 0 g ∧ ∀ a z, g.lost z → Γ.fin a z = 1
variable {l k last} {t : (Lines.flat l k.nb last true).σ}
theorem host_ora (z : Moulin.Proof.Box.Ora) : (sole l k last).host 0 (.move (.base (.inl (.up ⟨.ora z, trivial⟩)))) t =
    (·, t) <$> .ask (.inr (.inl z)) fun o => .ret (some ((o, none), []), []) := by
  show _ <$> Prog.serve _ (_ <$> Prog.bind (_ <$> After.beside _ ((ofCoins (Engine.Shared.answer (Parts.rules G k.nb) _ _ (.base _) _)).serve _ _)) _) _ = _
  rw [Parts.Shapes.answer_base]
  simp only [Moulin.Engine.answer]
  erw [if_pos ⟨_, rfl⟩]; rfl
theorem host_point (p) : (sole l k last).host 0 (.oracle p) t = (·, t) <$> .ask (.inr (.inr (.inl p))) .ret := rfl
theorem host_string (b) : (sole l k last).host 0 (.move (.base (.inr b))) t =
    (·, t) <$> (t.1.2.2.2.2.1 b).elim (.ask (.inr (.inr (.inr b))) fun r => .ret (some r, [])) fun r => .ret (some r, []) := by
  show _ <$> Prog.serve _ (_ <$> Prog.bind (_ <$> (t.1.2.2.2.2.1 b).elim _ _) _) _ = _
  cases t.1.2.2.2.2.1 b <;> rfl
end MoulinUnaided.Whole.Real
