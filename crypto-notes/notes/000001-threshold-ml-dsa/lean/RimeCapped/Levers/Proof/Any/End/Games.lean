import RimeCapped.Levers.Statement.Any.Bound
import Common.Tools.OracleTable
import Common.Tools.Same
/-! # Any T of N: the games of the last step -/
noncomputable section
namespace RimeCapped.Levers.Any
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {G : Sharing}

/-- The caller forges beside the simulator, which is not lost, and E holds of the last state, of μ and of the challenge input. -/
def Sim.ends (a : Rho × Mat) (shown : Key G) (img : Vec 6 Fq → Vec 6 Fq) (E : Sim.State G → Bytes → Bytes → Prop) (B : Core.Player G) :
    Box.Player G Prop := do
  let (o, s) ← Sim.serve shown img B
  s.key.elim (pure False) fun key => (¬ s.lost ∧ ·) <$> forged (Sim.read s) (.of a key.2) o (E s)
/-- The challenge input was not written. -/
def Sim.Unwritten (s : Sim.State G) (_ input : Bytes) : Prop := s.written input = none
/-- The condition of a win. -/
def Sim.New (w : Win) (s : Sim.State G) : Bytes → Bytes → Prop := RimeCapped.Core.New w s.log.aimed s.log.flagged
theorem Sim.wins_eq (w : Win) (a : Rho × Mat) (shown : Key G) (t : Vec 6 Fq) (B : Core.Player G) :
    Sim.wins w a shown t B = Sim.ends a shown (fun _ => t) (Sim.New w) B := rfl

/-- On the late box that knows the piece, wins are bounded by wins at inputs that were not written. -/
def Flips : Prop := ∀ (G : Sharing) κ, Levers.Fit G.ρ κ → ∀ (x φ : Centre) (a : Rho × Mat) shown img w (B : Core.Player G),
  law (Box.run false (own G x φ) a.2 (Sim.ends a shown img (Sim.New w) B)) (fun _ => none) True ≤
    .ofReal (flip G.ρ w) * law (Box.run false (own G x φ) a.2 (Sim.ends a shown img Sim.Unwritten B)) (fun _ => none) True
end RimeCapped.Levers.Any
