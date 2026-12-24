import MoulinMajority.Witness.Controls.GameSpec
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

def ShowFails : Prop := ¬ OpensC Setup.Ok own false
def LockFails : Prop := ¬ OpensC Setup.Ok (memberC false true true) true
def FitFails : Prop := ¬ StopsC Setup.Ok (memberC true false true) true

def Beats (mem : Member) (lock : Bool) : Prop := ∃ (G : Setup) (α : Type) (ρ : Task G → Plan) (U : Above G) (pay : Pay U α) (A : Prog (Move G) Move.Reply α)
  (s : U.σ), G.Ok ∧ Fitting ρ ∧ U.Ok pay ∧ worthC mem lock ρ (mode' ρ U true (·.redraw ρ) G.maxRuns) pay A s +
    G.maxRuns * .ofReal (2 ^ (-329.2 : ℝ)) < worthC mem lock ρ (mode' ρ U false (·.redraw ρ) 0) pay A s
def BeatsStop (mem : Member) (lock : Bool) : Prop := ∃ (G : Setup) (α : Type) (ρ : Task G → Plan) (U : Above G)
  (pay : Pay U α) (A : Prog (Move G) Move.Reply α) (s : U.σ) (aim : Aim G), G.Ok ∧ Fitting ρ ∧ U.Ok pay ∧ worthC mem lock ρ (mode' ρ U true aim 0) pay A s +
    G.maxRuns * .ofReal (2 ^ (-329.2 : ℝ)) < worthC mem lock ρ (mode' ρ U false aim 0) pay A s
def ShowBeats : Prop := Beats own false ∧ Beats (memberC false true true) true
def FitBeats : Prop := BeatsStop (memberC true false true) true
end MoulinMajority.Ablation.Game
