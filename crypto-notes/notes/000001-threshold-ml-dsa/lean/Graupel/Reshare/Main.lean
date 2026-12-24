import Graupel.Proof.Resharing.Main
import Graupel.Proof.Resharing.LastMessageMain
import Graupel.Proof.Resharing.LastMessageNumCosts
import Graupel.Proof.Resharing.CcaMain
import Graupel.Proof.Resharing.KeyRows
import Graupel.Proof.Resharing.KeyNames
import Graupel.Proof.Resharing.KeyCca
import Graupel.Proof.Resharing.NumCosts
import Graupel.Proof.Resharing.KeepTop
import Graupel.Reshare.Proof.Corollaries
import Graupel.Reshare.Proof.Sound
import Graupel.Reshare.Proof.Honest
import Graupel.Proof.TwoBindAll
import Graupel.Proof.RangeNum
import Graupel.Proof.RangeUnion
/-! # The top theorems on Graupel across resharing -/
namespace Graupel.Reshare
theorem unforgeable : Unforgeable := Top.unforgeable
theorem quantum_unforgeable : QuantumUnforgeable := Top.quantumUnforgeable
theorem costs : Solver.Costs := Solver.costs
theorem solvers_named : Solver.Named := Solver.named
theorem solvers_lifted : Solver.Lifted := Solver.lifted
theorem unforgeable_at_last_message : UnforgeableAtLastMessage := Top.unforgeableAtLastMessage
theorem quantum_unforgeable_at_last_message : QuantumUnforgeableAtLastMessage := Top.quantumUnforgeableAtLastMessage
theorem costs_at_last_message : LastMessage.Solver.Costs := LastMessage.Solver.costs
theorem solvers_named_at_last_message : LastMessage.Solver.Named := LastMessage.Solver.named
theorem solvers_lifted_at_last_message : LastMessage.Solver.Lifted := LastMessage.Solver.lifted
theorem from_lattices : FromLattices := Top.fromLattices
theorem from_stock : FromStock := Top.fromStock
theorem from_lwe : FromLwe := Top.fromLwe
theorem from_lwe_and_lattices : FromLweAndLattices := Top.fromLweAndLattices
theorem quantum_from_lattices : QuantumFromLattices := Top.quantumFromLattices
theorem quantum_from_lwe_and_lattices : QuantumFromLweAndLattices := Top.quantumFromLweAndLattices
theorem from_cca_and_lattices : FromCcaAndLattices := Top.fromCcaAndLattices
theorem quantum_from_cca_and_lattices : QuantumFromCcaAndLattices := Top.quantumFromCcaAndLattices
theorem standard_solvers : StandardSolvers := Top.standardSolvers
theorem unforgeable_from_cca : UnforgeableFromCca := Top.unforgeableFromCca
theorem quantum_unforgeable_from_cca : QuantumUnforgeableFromCca := Top.quantumUnforgeableFromCca
theorem kem_counts : Counts := Keys.counts
theorem kem_term : KemTerm := Keys.kemTerm
theorem cca_rows : Solver.CcaRows := Solver.ccaRows
theorem cca_game : CcaGame := Top.ccaGame
attribute [local irreducible] Solver.Names in
theorem key_rows : Solver.KeyRows := Keys.keyRows
theorem kem_ladder : Ladder := Keys.ladder
theorem true_shares : TrueShares := Keep.trueShares
theorem quantum_true_shares : QuantumTrueShares := Keep.quantumTrueShares
theorem share_costs : ShareCosts := Keep.shareCosts
theorem lists_one_draw : ZeroRows.OneDraw := ZeroRows.oneDraw
theorem halves_rarely_bad : ZeroRows.BadRare := ZeroRows.badRare
theorem lists_joined : ZeroRows.Joined := ZeroRows.joined_bound
theorem lists_tied : ZeroRows.Tied := ZeroRows.tied
theorem honest_lists : ZeroRows.Honest := ZeroRows.honest
theorem zero_rows : ZeroRows.Claims := ZeroRows.claims
theorem range_one_vector : Range.OneVector := Range.oneVector
theorem range_forty : Range.Forty := Range.forty
theorem range_exact : Range.Exact := Range.exact
theorem range_modulus : Range.Modulus := Range.modulus
end Graupel.Reshare
