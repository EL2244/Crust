import Graupel.Proof.Challengers
import Graupel.Proof.StrongCorollaries
import Graupel.Proof.LockUse
import Graupel.Proof.Top.LiveTop
import Graupel.Proof.LastMessage.Main
import Graupel.Proof.LastMessage.NumSolvers
import Graupel.Proof.OneMore.Main
import Graupel.Proof.OneMore.Solvers
import Graupel.Proof.Strong.Main
import Graupel.Proof.Strong.Solvers
import Graupel.Proof.Fit.Join
import Graupel.Proof.Delivery.All
import Graupel.Proof.Delivery.Costs
import Graupel.Proof.OnLuckKept
import Graupel.Proof.Delivery.Kept
import Graupel.Proof.Delivery.RowsHop
import Graupel.Proof.Delivery.Uniform
import Graupel.Witness.Delivery.Claims
import Graupel.Proof.Lem.Smudging
import Graupel.Proof.Lem.Rejection
import Graupel.Proof.Lem.RejectionAbstract
/-! # The top theorems on Graupel -/
namespace Graupel
theorem unforgeable : Unforgeable := Top.unforgeable
theorem quantum_unforgeable : QuantumUnforgeable := Top.quantumUnforgeable
theorem costs : Costs := Top.costs
theorem solvers_named : Solver.Named := Solver.named
theorem solvers_lifted : Solver.Lifted := Solver.lifted
theorem challengers : Solver.Challengers := Solver.challengers
theorem from_lattices : FromLattices := Top.fromLattices
theorem from_stock : FromStock := Top.fromStock
theorem from_lwe : FromLwe := Top.fromLwe
theorem from_lwe_and_lattices : FromLweAndLattices := Top.fromLweAndLattices
theorem quantum_from_lattices : QuantumFromLattices := Top.quantumFromLattices
theorem quantum_from_lwe_and_lattices : QuantumFromLweAndLattices := Top.quantumFromLweAndLattices
theorem standard_solvers : Standard.Claims := Standard.claims
theorem lock_use : LockUse := Top.lockUse
theorem lock_reduces : LockReduces := Top.lockReduces
theorem unforgeable_at_last_message : UnforgeableAtLastMessage := Top.unforgeableAtLastMessage
theorem quantum_unforgeable_at_last_message : QuantumUnforgeableAtLastMessage := Top.quantumUnforgeableAtLastMessage
theorem costs_at_last_message : LastMessage.Costs := LastMessage.costs
theorem solvers_named_at_last_message : LastMessage.Solver.Named := LastMessage.Solver.named
theorem solvers_lifted_at_last_message : LastMessage.Solver.Lifted := LastMessage.Solver.lifted
theorem one_more_unforgeable : OneMoreUnforgeable := Top.oneMoreUnforgeable
theorem quantum_one_more_unforgeable : QuantumOneMoreUnforgeable := Top.quantumOneMoreUnforgeable
theorem costs_one_more : OneMore.Costs := OneMore.costs
theorem solvers_named_one_more : OneMore.Solver.Named := OneMore.Solver.named
theorem solvers_lifted_one_more : OneMore.Solver.Lifted := OneMore.Solver.lifted
theorem one_more_from_standard : OneMore.FromStandard := OneMore.fromStandard
theorem standard_solvers_one_more : OneMore.StandardSolvers := OneMore.standardSolvers
theorem msis_game : Standard.MsisGame := Standard.msisGame
theorem strongly_unforgeable_at_last_message : StronglyUnforgeableAtLastMessage := Top.stronglyUnforgeableAtLastMessage
theorem quantum_strongly_unforgeable_at_last_message : QuantumStronglyUnforgeableAtLastMessage :=
  Top.quantumStronglyUnforgeableAtLastMessage
theorem costs_strong : Marked.Costs := Marked.costs
theorem solvers_named_strong : Marked.Solver.Named := Marked.Solver.named
theorem solvers_lifted_strong : Marked.Solver.Lifted := Marked.Solver.lifted
theorem strong_from_standard : Marked.FromStandard := Marked.fromStandard
theorem standard_solvers_strong : Marked.StandardSolvers := Marked.standardSolvers
theorem liveness : Live.Claims := Live.claims
theorem delivery_rate : Luck.Claims := Luck.claims Filter.rate
theorem luck_rate : Luck.OnLuck := Luck.KeptSide.onLuck Filter.rate
theorem luck_kept : Luck.KeptLuck := Luck.KeptSide.keptLuck
theorem delivery_costs : Luck.Costs := Luck.costs
theorem delivery_witnesses : Luck.Witnesses := Luck.witnesses Filter.rate
theorem delivery_kept_streams : Luck.KeptStreams := Luck.Keeping.keptStreams
theorem delivery_table_hop : Luck.TableHop := Luck.Rows.tableHop
theorem one_block : Luck.OneBlock := Luck.Uniform.oneBlock
theorem one_block_drawn : Luck.OneBlockDrawn := Luck.Uniform.oneBlockDrawn
theorem smudging : Smudging := Lem.smudging
theorem rejection_sampling : Rejection.Claim := Lem.Rejection.claim
theorem rejection_abstract : Rejection.Abstract.Claim := Lem.Abstract.claim
theorem rejection_fit : Rejection.Fit.Claim := Rejection.Fit.claim
end Graupel
