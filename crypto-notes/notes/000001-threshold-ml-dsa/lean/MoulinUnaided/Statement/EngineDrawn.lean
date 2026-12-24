import MoulinUnaided.Statement.Engine
/-! # The engine's theorem with a written draw

The solvers of the engine's theorem run the functionality, so they make its conditional draw. For a program on which that
draw is hard, a solver is no feasible program and its advantage bounds nothing. Here the final call is any written
program with the right distribution, and the solvers run that program. The join with the scheme gives one (`Joined.DrawsRight` names its scope) for programs
of the specification, which draws uniform values and exact discrete Gaussians and adds them to named shares. -/
noncomputable section
namespace MoulinUnaided.Engine
open Classical Moulin.Engine Common
variable {G : Setup} {α : Type} {K : Rest G α}

/-- A program for the final call, from the account to the first messages after the check. -/
def Draw (K : Rest G α) := K.W → Account G → Secrets → Results → K.σ → Prog K.Z K.V (K.T × K.σ)
variable (R : Draw K) (lay : Task G → Layout G)
/-- On a consistent account the program acts as the redraw followed by the entry of the outputs. -/
def Draw.Right : Prop := ∀ v a u out coins w T, K.takes a.t w → Consistent lay coins a u out →
  lazyT K.ν (R v a u out w) T =
    (given prior (a.Agrees u)).bind fun u' => lazyT K.ν (K.enter v (honestPart (a.entry u' out)) w) T
/-- The functionality with this program in its final call. -/
def Draw.functionality : (x : K.Call) → K.σ × Tossed G → Prog K.Z K.V (K.Reply x × K.σ × Tossed G)
  | .inr (some v, .final a u out), w => if K.takes a.t w.1 ∧ Consistent lay w.2 a u out then
      (fun r => (some r.1, r.2, w.2)) <$> R v a u out w.1 else pure (none, w)
  | x, w => K.functionality lay x w
def Draw.after : After K.face α := { K.after lay with answer := R.functionality lay }
/-- **The engine's theorem**, with solvers and an ideal game that run the written draw. -/
def ClaimDrawn : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (R : Draw K) (ρ : Rules G)
  (A : K.I × Crs G → Prog (Move K.face) Move.Reply α), G.Ok → ρ.Ok → R.Right ρ.lay → let P := R.after ρ.lay
  (P.real ρ).chance A ≤ P.trapdoorTerms ρ A + soundnessError ρ.nb +
    factor ρ.nb * (P.hidingTerms ρ A + P.ideal.chance ((simulator ρ).run A))
end MoulinUnaided.Engine
