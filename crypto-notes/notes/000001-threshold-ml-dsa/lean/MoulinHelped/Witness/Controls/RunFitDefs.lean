import MoulinHelped.Witness.Controls.GamePlan
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open scoped ENNReal

def G3 : Setup := ⟨4, 4, 4, 0, 0, 0, ∅, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32, fun _ => 1⟩
def t3 : Task G3 := .keygen 0
def U3 (G : Setup) : Above G where
  σ := Bool
  takes _ _ _ := true
  enter _ s := PMF.pure (.quiet, s)
  after x s := match x with
    | .ora z => (Ora.law z).map (·, s)
    | .look => PMF.pure (([], [], []), s)
    | .next .. => PMF.pure (.quiet, s)
    | .sign .. => PMF.pure (.quiet, s)
    | .fastSign .. => PMF.pure (.quiet, s)
    | .fastNext .. => PMF.pure (.quiet, s)
    | .peek .. => PMF.pure (.other, s)
  lose _ := true
  Lost s := s = true
def pay3 (G : Setup) : Pay (U3 G) Unit := fun _ s => if s = false then 1 else 0
def aim0 : Aim G3 := fun _ _ _ => PMF.pure 0
abbrev noFit : Member := memberC true false true
def Keeps : Prop := ∀ A : Prog (Move G3) Move.Reply Unit,
  worthC noFit true ρ0 (mode' ρ0 (U3 G3) false aim0 0) (pay3 G3) A false = 1
def Loses : Prop := ∃ A : Prog (Move G3) Move.Reply Unit,
  worthC noFit true ρ0 (mode' ρ0 (U3 G3) true aim0 0) (pay3 G3) A false ≤ 2⁻¹
end MoulinHelped.Ablation.Game.Fit
