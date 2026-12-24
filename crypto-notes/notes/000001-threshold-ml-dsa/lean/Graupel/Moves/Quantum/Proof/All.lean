import Graupel.Moves.Quantum.Proof.ChainJoin
import Graupel.Moves.Quantum.Proof.EdgeFront
import Graupel.Moves.Quantum.Proof.EdgeOuter
import Graupel.Moves.Quantum.Proof.EdgePlay
import Graupel.Moves.Quantum.Proof.KeyAll
import Graupel.Moves.Quantum.Proof.NumTop
import Graupel.Moves.Quantum.Proof.SeldomTop
import Graupel.Moves.Quantum.Proof.SolveTop
import Graupel.Moves.Quantum.Proof.SteadyLift
import Graupel.Moves.Quantum.Proof.WalkTop
/-! # Across resharing, with calls in superposition: all hops -/
namespace Graupel.Reshare.Moves.Steady
theorem upper : Upper := joined Edge.outer Edge.played steps (walks Edge.played) seldom sound mirrors
theorem both : Altered ∧ AfterIdeal := claims_of upper Edge.fronted
end Graupel.Reshare.Moves.Steady
