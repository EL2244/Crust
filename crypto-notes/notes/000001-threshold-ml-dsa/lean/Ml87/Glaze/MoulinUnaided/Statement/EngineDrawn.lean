import Ml87.Glaze.MoulinUnaided.Statement.Engine
-- A copy of `MoulinUnaided.Statement.EngineDrawn`, cut to what is used here, with no constant changed.
/-! # The functionality with a named draw

The solvers of the engine's bound run the functionality, so they make its conditional draw. For a program on which that
draw is hard, a solver is no feasible program and its advantage bounds nothing. Here the final call is a program `Draw`, and the
solvers run that program. `Draw` is any function, and the bare conditional draw is one, so the terms have content at a named draw
alone. At this set these are named `draw`. Those in `Game/Statement/Engine`, `WiredEngine`, `Centred/Game/Statement/Engine` and `Centred/Statement/Joined` deal
the ideal coins for the shares that the
account names. Those in `Joined/Statement/Engine`, which `SmallPool` reads too, and in `Groups/Statement/Engine` deal the shares of the late session. They keep
the bare draw for a view that does not fit the account, and no honest member holds such a view.

The solvers also decide `Consistent` in the final call. For some layouts this is a search over values that the account does not list.
Glaze's program reads opened values alone, which the account lists. The test also compares layouts and asks `Fits`, so it is a finite
computation only on the accounts of the engine's simulator. No claim counts its work. -/
noncomputable section
namespace MoulinUnaided.Engine
open Classical Moulin.Engine Common
variable {G : Setup} {α : Type} {K : Rest G α}

/-- A program for the final call, from the account to the first messages after the check. -/
def Draw (K : Rest G α) := K.W → Account G → Secrets → Results → K.σ → Prog K.Z K.V (K.T × K.σ)
variable (R : Draw K) (lay : Task G → Layout G)
/-- The functionality with this program in its final call. -/
def Draw.functionality : (x : K.Call) → K.σ × Tossed G → Prog K.Z K.V (K.Reply x × K.σ × Tossed G)
  | .inr (some v, .final a u out), w => if K.takes a.t w.1 ∧ Consistent lay w.2 a u out then
      (fun r => (some r.1, r.2, w.2)) <$> R v a u out w.1 else pure (none, w)
  | x, w => K.functionality lay x w
def Draw.after : After K.face α := { K.after lay with answer := R.functionality lay }
end MoulinUnaided.Engine
