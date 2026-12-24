import Common.Tools.Prog
import Graupel.Proof.UpPadSpec
import Graupel.Proof.WeightsSpec
import Graupel.Statement.Reductions.Verdict
noncomputable section
namespace Graupel.Proof.Whole.Wide
open Classical Finset Function Common
open Graupel.Proof.Up
open Common (Game Layer Gains Sends)
open Common.Hop (once)
open Graupel.Proof.Sign (Engine Top Caps)
open Graupel.Proof.Commit (Parts)
open Graupel.Proof.Up.Held (added Ends)
variable {α β : Type} {E : Engine}

variable (v : Ends E β)
def Lowers : Prop := ∀ g b pk l l', l ⊆ l' → fixed g (v b pk l') true ≤ fixed g (v b pk l) true
def Brief : Prop := ∀ b pk l, NoDraw (v b pk l) ∧ Law.Calls (fun _ => true) (v b pk l) 6

end Graupel.Proof.Whole.Wide
