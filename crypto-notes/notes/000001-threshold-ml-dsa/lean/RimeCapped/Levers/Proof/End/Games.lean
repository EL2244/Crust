import RimeCapped.Levers.Statement.Bound
import Common.Tools.OracleTable
import Common.Tools.Same
/-! # The games of the last step -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {ρ : Row}

/-- The caller forges beside the simulator, which is not lost, and E holds of the last state, of μ and of the challenge input. -/
def Sim.ends (a : Rho × Mat) (img : Vec 6 Fq → Vec 6 Fq) (E : Sim.State ρ → Bytes → Bytes → Prop) (B : Core.Player ρ) :
    Box.Player ρ Prop := do
  let (o, s) ← Sim.serve img B
  s.key.elim (pure False) fun key => (¬ s.lost ∧ ·) <$> forged (Sim.read s) (.of a key.2) o (E s)
/-- The challenge input was not written. -/
def Sim.Unwritten (s : Sim.State ρ) (_ input : Bytes) : Prop := s.written input = none
theorem Sim.wins_eq (w : Win) (a : Rho × Mat) (t : Vec 6 Fq) (B : Core.Player ρ) :
    Sim.wins w a t B = Sim.ends a (fun _ => t) (fun s => RimeCapped.Core.New w s.aimed s.flagged) B := rfl

/-- On the late box, wins are bounded by wins at inputs that were not written. -/
def Flips : Prop := ∀ ρ κ, Fit ρ κ → ∀ (S : Source ρ) (a : Rho × Mat) img w (B : Core.Player ρ),
  law (Box.run false S a.2 (Sim.ends a img (fun s => RimeCapped.Core.New w s.aimed s.flagged) B)) (fun _ => none) True ≤
    .ofReal (flip ρ w) * law (Box.run false S a.2 (Sim.ends a img Sim.Unwritten B)) (fun _ => none) True
end RimeCapped.Levers
