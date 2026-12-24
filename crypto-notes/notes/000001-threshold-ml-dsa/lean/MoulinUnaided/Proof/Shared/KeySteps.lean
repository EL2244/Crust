import Moulin.Proof.Majority.Roster.FourBox
import MoulinUnaided.Proof.Shared.KeyPlan
import MoulinUnaided.Proof.Shared.Low
open MoulinUnaided.Whole.CheckKeys
noncomputable section
namespace MoulinUnaided.Whole.Parts
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine.Maj (veils)
open MoulinUnaided.Whole.CrsLayer (hitting)
open Moulin.Proof.Box (X)
variable {G : Setup} {α ι Y : Type}

def tallied (B : Caller G ι Y α) : Caller G ι Y (α × List ℕ) := fun y => (fun r => (r.1, r.2.2)) <$>
  (B y).serve (fun x m => (fun r => (r, Moulin.Proof.Tally.nBind x r m)) <$> call x) ((0, []) : ℕ × List ℕ)
def Caught : Prop := ∀ (G : Setup) (α : Type) D nb (last : α → State G → X Bool) (B : Inner G α), G.Ok →
  chance D (fun (b : α × List ℕ) _ => pure (decide (b.2 ≠ []))) (tallied (boxedOf D nb B)) ≤
    hitting D DigestLayer.sidOf (fun no => (recOf no).run) (ProtocolLayer.bound false last) (rules G nb) veils B
end MoulinUnaided.Whole.Parts
