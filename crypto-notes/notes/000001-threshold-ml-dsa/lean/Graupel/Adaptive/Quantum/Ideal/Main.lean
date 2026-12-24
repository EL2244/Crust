import Graupel.Adaptive.Quantum.Ideal.Statement
import Graupel.Adaptive.Quantum.Proof.After.All
import Graupel.Adaptive.Quantum.Witness.After
/-! # After the ideal key generation, against calls in superposition: the claims, proved -/
noncomputable section
namespace Graupel.Adaptive
open Common Graupel.KeySeed Graupel.Proof After After.Steady After.Steady.Count
theorem quantum_unforgeable_after_ideal_keygen : After.QuantumAfterIdeal := fun E F T N B ε q d h M t l l' e ok =>
  After.Steady.joined After.Steady.hops _ _ _ ideal_nonneg After.Steady.chains.2 E F T N B ε q d h M t l l' e (premises.2 E ε ok)
namespace After.Steady.Drawn
attribute [local irreducible] Law.Calls in
theorem lifted : Lifted := fun E F T N rel => by
  have top := (small_inner.two small_label).two small_fixed
  refine ⟨fun A => ?_, Coded.none.two ((small_central _).comp top), Coded.none.two ((small_central _).comp top),
    fun B q d h M ⟨_, _, _, caps', sends⟩ => ?_⟩
  · rw [opening, circular, Solver.run_table F T N A (Ideal.toOpening rel), Solver.run_table F T N A (Ideal.toCircular rel)]; rfl
  have room : 2 ^ 35 * (M + 1) ≤ Adaptive.Steady.Solver.own M := by unfold Adaptive.Steady.Solver.own; omega
  refine ⟨(Solver.counted_table F T N sends (profile_tabled rel _ _) (Count.pays_tabled rel _ _)).row caps' room ?_,
    (Solver.counted_table F T N sends (profile_tabled rel _ _) (Count.pays_tabled rel _ _)).row caps' room ?_⟩
  · exact (Solver.run_table F T N B.shadow (Ideal.toOpening rel)).symm ▸ fun _ => (asks_ideal rel _).1
  · exact (Solver.run_table F T N B.shadow (Ideal.toCircular rel)).symm ▸ fun _ => (asks_ideal rel _).2
attribute [local irreducible] Ideal.table in
theorem from_standard : FromStandard := fun _ u _ v => by
  have b := quantum_unforgeable_after_ideal_keygen
  unfold QuantumAfterIdeal at b
  exact boundsWith u v b
attribute [local irreducible] Leaves Ideal.table in
theorem small : Small := fun _ _ _ _ _ _ c _ _ rel _ _ _ _ _ apart one size =>
  small_of apart one size drawn Ideal.table c fun _ => After.Control.no_ideal rel
end After.Steady.Drawn
end Graupel.Adaptive
