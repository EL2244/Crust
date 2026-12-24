import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.WitMoreBall
import MoulinUnaided.Proof.EngineWitness.CopyRound
import MoulinUnaided.Proof.EngineWitness.PathPlan
import MoulinUnaided.Proof.Whole.Channels.LateWitSignSpec
import MoulinUnaided.Proof.Whole.Flat.WitSpec
open Moulin.Proof
noncomputable section
namespace MoulinUnaided.Whole.Lines.Wit.Play
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task Piece)
open MoulinUnaided.Whole.Pairwise (Wide)
open MoulinUnaided.Whole.Pairwise.OnHosts (Host Slot Drawn)
open MoulinUnaided.Whole.DigestLayer (Turn)
open MoulinUnaided.Whole.DigestLayer.Lines (Cross wide)
open MoulinUnaided.Whole.PadLayer (Long vec)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} {s : Places} {k : Committees.Kit G} {last : α → State G → X Bool}

def SigningAt (E : Spot s k last → Prop) (ρ n : ℕ) (a b : Party G) (m : Bytes) (z₁ : Spot s k last) (key : StoredShare) (x : Piece) :
    Prop := let P : Finset (Party G) := {a, b}
  ∃ no, recOf no = key ∧ ∃ z₂ f z₃ d dw, ∃ ts : Finset Tn, (0, 0) ∈ ts ∧ Follows z₁ z₂ ∧ Shows z₂ (.gate n) (.inr (.inl f)) z₃ ∧
    (f a).getD 0 + (f b).getD 0 = vec (PadLayer.opening (G := G) ⟨.batch P ρ no 4⟩ ⟨d, fun i => if i ∈ ts then some (dw i, 0) else none, 0⟩) ∧
  ∃ z₄ tie, Follows z₃ z₄ ∧ Took z₄ ⟨.batch P ρ no 4⟩ x ∧ (inner z₄.1).runs[1]? = some (.batch P key) ∧ (inner z₄.1).requests = [] ∧
    (∀ j ∈ P, ∃ p, ((inner z₄.1).place 1 j).stage = .serving d dw p ∧ ∃ t ∈ p.attempts (0, 0), t.rows.test.tie = tie) ∧
  ∃ z₅ z₆ z₇ z₈ W g sm v, Adds z₄ (.net 1 a (.request {(0, 0)} m)) (.net 1 b (.request {(0, 0)} m)) (List.ofFn (Box.flat fun i => Moulin.coords (W i))) z₅ ∧
    Adds z₅ (.turn 0 (.two fun _ => W)) (.turn 1 (.two fun _ => W)) [g] z₆ ∧
    Adds z₆ (.turn 0 (.three fun _ => inF3 g)) (.turn 1 (.three fun _ => inF3 g)) (List.ofFn (Moulin.coords sm)) z₇ ∧
    Adds z₇ (.turn 0 (.four fun _ => sm)) (.turn 1 (.four fun _ => sm)) (List.ofFn v) z₈ ∧
  ∃ z₉, Follows z₈ z₉ ∧ E z₉ ∧ Clean z₉.1 ∧ ¬ Unsigned (inner z₉.1) key m [] ∧ ∀ O : (y : Box.Ora) → y.Ans,
    (∀ y o, z₉.2 (oracle y) = some o → O y = o) → Wit.Signed (G := G) O key m tie W v ∧ Late.Wit.Heavy (G := G) O key m tie W
def Bare [More.Unfixed] (ρ : ℕ) (z : Spot s k last) : Prop :=
  (∀ y o, z.2 (oracle y) = some o → o = More.table49 y) ∧ (∀ y ∈ z.1.1.2, y.1 = ρ) ∧
  ∀ x, ∀ y ∈ (z.1.2.2.2.2.1.2.lines x).1.runs, y.seat ∈ y.task.old ∧
    ¬ DigestLayer.Reshares y.task ∧ y.task.old ∪ y.task.new ⊆ G.on ρ
end MoulinUnaided.Whole.Lines.Wit.Play
