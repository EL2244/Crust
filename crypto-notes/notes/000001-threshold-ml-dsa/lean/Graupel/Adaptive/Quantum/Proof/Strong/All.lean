import Graupel.Adaptive.Quantum.Proof.Strong.Fetch
import Graupel.Adaptive.Quantum.Proof.Strong.Gates
import Graupel.Adaptive.Quantum.Proof.Strong.Join
import Graupel.Adaptive.Quantum.Proof.Strong.Keys
import Graupel.Adaptive.Quantum.Proof.Strong.Mirror
import Graupel.Adaptive.Quantum.Proof.Strong.More
import Graupel.Adaptive.Quantum.Proof.Strong.Outer
import Graupel.Adaptive.Quantum.Proof.Strong.Pads
import Graupel.Adaptive.Quantum.Proof.Strong.Seals
import Graupel.Adaptive.Quantum.Proof.Strong.SignChain
import Graupel.Adaptive.Quantum.Proof.Strong.Smudge
import Graupel.Adaptive.Quantum.Proof.Strong.Solvers
import Graupel.Adaptive.Quantum.Proof.Strong.Spare
import Graupel.Adaptive.Quantum.Proof.Strong.Split
import Graupel.Adaptive.Quantum.Proof.Strong.Tosses
import Graupel.Adaptive.Quantum.Proof.Strong.Waits
/-! # The strong forms under adaptive corruption: all hops -/
namespace Graupel.Adaptive.Strong
open Common
attribute [local irreducible] Leaves Law.Calls in
theorem hops : Strong.Hops := ⟨splitPoints, splitHashes, Strong.outer, Strong.mirrors, Strong.keys, Strong.gates, Strong.seals, Strong.waits,
  Strong.tosses, Strong.padding, Strong.joins, Strong.spares, Strong.smudged, Strong.fetches, Strong.chain, noted', Strong.packed⟩
set_option exponentiation.threshold 600 in
theorem named : Named := fun _ F T N _ P A D ε => by
  unfold limit Solver.replaced machinery advForgery advCollision
  simp only [Solver.run_collision, Solver.run_opening, Solver.run_circular, Solver.run_lock]
  rw [← Solver.run_generator, ← Solver.run_forger]
set_option exponentiation.threshold 600 in
theorem clearFromStandard_of (a : InClear) : ClearFromStandard := fun _ u _ v =>
  ⟨fun E F T N B ε q d h M t l l' e ok c s n short => (a.1 E F T N B ε q d h M t l l' e ok c s n short).trans
      (add_le_add le_rfl (Solver.rises F T N _ _ u v (by unfold calls; positivity) (by positivity))),
    fun E F T N B ε q d h M t l l' e ok c s => (a.2 E F T N B ε q d h M t l l' e ok c s).trans
      (add_le_add le_rfl (Solver.rises F T N _ _ u v (by unfold calls; positivity) (by positivity)))⟩
end Graupel.Adaptive.Strong
