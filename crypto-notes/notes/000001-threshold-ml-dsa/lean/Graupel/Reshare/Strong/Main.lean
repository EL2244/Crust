import Graupel.Reshare.Strong.Proof.Dealt.Clear
import Graupel.Reshare.Strong.Proof.Dealt.Costs
import Graupel.Reshare.Strong.Proof.Dealt.Join
import Graupel.Reshare.Strong.Proof.Dealt.Mirror
import Graupel.Reshare.Strong.Proof.Dealt.Upper
import Graupel.Reshare.Strong.Proof.Generated.Clear
import Graupel.Reshare.Strong.Proof.Generated.Costs
import Graupel.Reshare.Strong.Proof.Generated.Join
import Graupel.Reshare.Strong.Proof.Generated.Linked
import Graupel.Reshare.Strong.Proof.Generated.Middle
import Graupel.Reshare.Strong.Proof.Generated.Mirror
import Graupel.Reshare.Strong.Proof.Generated.Mus
import Graupel.Reshare.Strong.Proof.Generated.Upper
import Graupel.Reshare.Strong.Proof.Simulated
import Graupel.Reshare.Strong.Proof.Sounds
import Graupel.Reshare.Strong.Proof.Split
/-! # The top theorems on Graupel across resharing: the strong form by points -/
namespace Graupel.Reshare
open Strong
theorem Strong.Dealt.hops : Dealt.Hops :=
  ⟨Dealt.split, Dealt.layered, Dealt.novel, Dealt.placed, Dealt.mus, Dealt.sorted_ge, Dealt.mirrors_of simulated, Dealt.sounds⟩
theorem Strong.Generated.hops : Generated.Hops :=
  ⟨Generated.split, Generated.idealSplit, Generated.linked_eq, Generated.layered, Generated.tests, Generated.flat, Generated.coins,
    Generated.new, Generated.placed, Generated.mus, Generated.sorted_ge, Generated.mirrors_of simulated, Generated.waited,
    Generated.agrees, Generated.freshly, Generated.relays, Generated.hop5, Generated.sounds, Generated.known⟩
theorem by_points : Dealt.Unforgeable := Dealt.unforgeable_of Dealt.hops
theorem quantum_by_points : Dealt.QuantumUnforgeable := Dealt.quantumUnforgeable_of Dealt.hops
theorem by_points_readings : Dealt.InClear ∧ Dealt.Answered := ⟨Dealt.inClear_le, Dealt.answered_le⟩
theorem by_points_from_standard : Dealt.FromStandard := Dealt.fromStandard_of Dealt.hops
theorem by_points_costs : Dealt.Costs := Dealt.costs
theorem by_points_lifted : Dealt.Lifted := Dealt.lifted
theorem by_points_from_cca : Dealt.FromCca := Dealt.fromCca
theorem by_points_after_ideal_keygen : Generated.Unforgeable := Generated.unforgeable_of Generated.hops
theorem quantum_by_points_after_ideal_keygen : Generated.QuantumUnforgeable := Generated.quantumUnforgeable_of Generated.hops
theorem by_points_readings_after_ideal_keygen : Generated.InClear ∧ Generated.Answered := ⟨Generated.inClear, Generated.answered⟩
theorem by_points_ideal_links_after_ideal_keygen :
    Generated.Ideal ∧ Generated.Shown ∧ Generated.IdealAnswered ∧ Generated.Linked ∧ Generated.IdealCounts :=
  ⟨Generated.ideal_of Generated.hops, Generated.shown_of Generated.hops, Generated.idealAnswered, Generated.linked_of Generated.hops,
    Generated.idealCounts⟩
theorem by_points_from_standard_after_ideal_keygen : Generated.FromStandard := Generated.fromStandard_of Generated.hops
theorem by_points_costs_after_ideal_keygen : Generated.Costs := Generated.costs
theorem by_points_lifted_after_ideal_keygen : Generated.Lifted := Generated.lifted
theorem by_points_from_cca_after_ideal_keygen : Generated.FromCca := Generated.fromCca
end Graupel.Reshare
