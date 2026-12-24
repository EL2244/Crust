import Graupel.Keygen.Quantum.Joins.Proof.Checks.Top
import Graupel.Keygen.Quantum.Joins.Proof.Hops.Top
import Graupel.Keygen.Quantum.Joins.Proof.Sim.Top
import Graupel.Keygen.Quantum.Joins.Proof.Many.Top
import Graupel.Keygen.Quantum.Joins.Proof.Ties.Top
import Graupel.Keygen.Quantum.Joins.Proof.Engine.Top
import Graupel.Keygen.Quantum.Joins.Proof.Carries.Top
import Graupel.Keygen.Quantum.Joins.Proof.Layers.Top
import Graupel.Keygen.Quantum.Joins.Proof.Forms.Top
import Graupel.Keygen.Quantum.Joins.Proof.Resharing.Top
import Graupel.Keygen.Quantum.Joins.Proof.Figure
import Graupel.Keygen.Quantum.Joins.Proof.Coded
import Graupel.Keygen.Quantum.Early.Main
/-! # Key generation followed by any later game, against quantum adversaries: top theorems -/
namespace Graupel.Keygen.Quantum.Joins.Main
theorem to_ideal : ToIdeal := toIdeal
theorem on_random : OnRandom := onRandom simulates
theorem many_sessions : Many := many hops simulates on_random
theorem named : Named := Joins.named
theorem figure : Figure := Joins.figure
theorem ties : Ties := Joins.ties
theorem lowers : Lowers := Joins.lowers named
theorem coded : Coded := Joins.coded
theorem carries : Carries := Joins.carries apartEq engineStep many_sessions to_ideal lowers
theorem played : Played := Joins.played
theorem key_solvers : KeySolvers := keySolvers
theorem engine_solvers : EngineSolvers := engineSolvers Early.Main.named
theorem staged : Staged := Joins.staged
theorem unforgeable : Unforgeable := Joins.unforgeable carries
theorem lists : Lists := Joins.lists carries
theorem form_solvers : FormSolvers := formSolvers lowers
theorem resharing_steps : Moving.Steps := Moving.steps
theorem resharing : Moving.Unforgeable := Moving.unforgeable carries
theorem resharing_layers : Moving.Layered := Moving.layered
theorem resharing_solvers : Moving.Solvers ∧ Moving.ListSolvers := ⟨Moving.solvers lowers, Moving.listSolvers lowers⟩
theorem clash_solver : Moving.Clashes := Moving.clashes lowers resharing_layers
end Graupel.Keygen.Quantum.Joins.Main
