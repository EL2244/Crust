import Graupel.Adaptive.Quantum.Proof.After.Coins
import Graupel.Adaptive.Quantum.Proof.After.Fetch
import Graupel.Adaptive.Quantum.Proof.After.Gates
import Graupel.Adaptive.Quantum.Proof.After.Join
import Graupel.Adaptive.Quantum.Proof.After.Keys
import Graupel.Adaptive.Quantum.Proof.After.Mirror
import Graupel.Adaptive.Quantum.Proof.After.Numbers
import Graupel.Adaptive.Quantum.Proof.After.Outer
import Graupel.Adaptive.Quantum.Proof.After.Pads
import Graupel.Adaptive.Quantum.Proof.After.Seals
import Graupel.Adaptive.Quantum.Proof.After.SignChain
import Graupel.Adaptive.Quantum.Proof.After.Solvers
import Graupel.Adaptive.Quantum.Proof.After.Spare
import Graupel.Adaptive.Quantum.Proof.After.Waits
import Graupel.Adaptive.Quantum.Proof.All
/-! # After influenced keys, with calls in superposition: all hops, and the claims -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Common
attribute [local irreducible] Leaves Law.Calls in
theorem hops : Steady.Hops := ⟨After.Steady.outer, After.Steady.mirrors, After.Steady.profiles, After.Steady.fronted, After.Steady.imitated, After.Steady.paid, After.Steady.hinted, After.Steady.keyed_le, After.Steady.gates_le, After.Steady.seals_le, After.Steady.waits_le, After.Steady.tosses_le,
  After.Steady.padding, After.Steady.joins_le, After.Steady.spares, After.Steady.fetches⟩
theorem altered : QuantumAltered := fun E F T N B ε q d h M t l l' e ok =>
  joined hops _ _ _ dealt_nonneg chains.1 E F T N B ε q d h M t l l' e (premises.1 E ε ok)
/-- The counts at a release on ciphertexts and in the clear differ by ε at most, for each adversary. -/
theorem clear_le {E : Evaluator} (F : Primitives E) (T N : ℕ) (A : Adaptive.Adversary F T N) {ε : ℝ} (t : 1 ≤ T) (pos : 0 ≤ ε)
    (right : E.Correct ε) : forgeClear F T N A ≤ forgeUnreleased F T N A + ε := by
  have e : forgeClear F T N A = (Env.random Query.law).Pr (dealing >>= fromKeys F T N A (clearing F T N)) := by
    unfold forgeClear Tamper.dealer
    simp only [Hop.via_bind, via_sample, Hop.via_pure]
    rfl
  have e' : forgeUnreleased F T N A = (Env.random Query.law).Pr (dealing >>= fromKeys F T N A fun _ => Adaptive.answer F T N) := by
    unfold forgeUnreleased
    simp only [scheme, deal, Hop.via_bind, via_sample, Hop.via_pure]
    rfl
  rw [e, e']
  exact near pos (fun κ h _ => congrArg (lawWith _ · _) (keys_same F T N A t κ h)) right
theorem inClear : QuantumInClear := fun E F T N B ε q d h M t l l' e ok caps sends =>
  (clear_le F T N _ t e ok).trans ((add_le_add_left (Falls.Steady.atRelease E F T N B ε q d h M t l l' e ok caps sends) ε).trans
    (doubled (by unfold calls; positivity) e))
end Graupel.Adaptive.After.Steady
