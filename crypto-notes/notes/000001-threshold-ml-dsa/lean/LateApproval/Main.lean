import LateApproval.Statement
import LateApproval.Proof.Cores
import LateApproval.Proof.Tops
import LateApproval.Proof.Tops.Run
import LateApproval.Proof.Wire
import LateApproval.Proof.TwoWire
import LateApproval.Proof.Engine
import LateApproval.Proof.Keys
import LateApproval.Proof.Resumes
import LateApproval.Proof.Lattices
import LateApproval.Proof.Contains.Three
import LateApproval.Proof.Contains.Two
import LateApproval.Proof.Contains.Run
import LateApproval.Proof.Quantum.Gains
import LateApproval.Proof.Quantum.Bound
import LateApproval.Proof.Quantum.Hosts
import LateApproval.Proof.Quantum.Keyed
import LateApproval.Proof.Honest.ThreeSigns
import LateApproval.Proof.Honest.ThreeWaits
import LateApproval.Proof.Honest.Two
import MoulinTables.Main

/-! # Frazil after a late approval: the theorems -/
namespace LateApproval.Main

theorem addsNoCall : AddsNoCall := LateApproval.addsNoCall
theorem transparent : Transparent := LateApproval.transparent
theorem resumes : Resumes := LateApproval.resumes
theorem figures : Figures := LateApproval.figures
theorem floors : Floors := LateApproval.floors
theorem toLattices : ToLattices := LateApproval.toLattices
theorem orders : Three.Orders := Three.orders
theorem unforgeable : Three.Unforgeable := Three.unforgeable_of Three.core
theorem contains : Three.Contains := Three.contains
theorem forgerCalls : Three.ForgerCalls := Three.forgerCalls
theorem ordersTwo : Two.Orders := Two.orders
theorem unforgeableTwo : Two.Unforgeable := Two.unforgeable_of Two.core
theorem containsTwo : Two.Contains := Two.contains
theorem forgerCallsTwo : Two.ForgerCalls := Two.forgerCalls
theorem signsLate : Three.SignsLate := Three.signsLate
theorem maySignLate : Three.MaySignLate := Three.maySignLate
theorem waits : Three.Waits := Three.waits
theorem signsLateTwo : Two.SignsLate := Two.signsLate
theorem maySignLateTwo : Two.MaySignLate := Two.maySignLate
theorem waitsTwo : Two.Waits := Two.waits
theorem eachKey : EachKey := LateApproval.eachKey
theorem unforgeableKeyed : UnforgeableKeyed := unforgeableKeyed_of addsNoCall unforgeable unforgeableTwo
theorem keyedLattices : KeyedLattices := LateApproval.keyedLattices unforgeableKeyed
theorem anyGains : AnyGains := LateApproval.anyGains
theorem quantumBound : QuantumBound := LateApproval.quantumBound anyGains
theorem quantumNumbers : QuantumNumbers := LateApproval.quantumNumbers quantumBound
theorem quantumLattices : QuantumLattices := LateApproval.quantumLattices quantumNumbers
theorem quantumHosts : QuantumHosts := LateApproval.quantumHosts
theorem quantumKeyed : QuantumKeyed := LateApproval.quantumKeyed anyGains
theorem quiet : Three.Wire.Quiet := @Three.Wire.quiet
theorem holds : Three.Wire.Holds := Three.Wire.holds
theorem containsOnMessages : Three.Wire.Contains := Three.Wire.contains
theorem onMessages : Three.Wire.Unforgeable := Three.Wire.unforgeable_of (Three.coreLate_of Three.core) Three.Wire.translates
theorem holdsTwo : Two.Wire.Holds := Two.Wire.holds
theorem containsOnMessagesTwo : Two.Wire.Contains := Two.Wire.contains
theorem onMessagesTwo : Two.Wire.Unforgeable := Two.Wire.unforgeable_of (Two.coreLate_of Two.core) Two.Wire.translates
theorem quietOnEngine : Three.Run.Quiet := Three.Run.quiet
theorem holdsOnEngine : Three.Run.Holds := Three.Run.holds
theorem containsOnEngine : Three.Run.Contains := Three.Run.contains
theorem onEngine : Three.Run.Unforgeable := Three.Run.unforgeable_of (Three.coreLate_of Three.core) Three.Wire.translates Three.Run.toBatches
theorem chainedOnEngine : Three.Run.Chained :=
  Three.Run.chained_of (Three.coreLate_of Three.core) Three.Wire.translates Three.Run.toBatches (Three.Wire.shown MoulinTables.Main.keyRatio)

end LateApproval.Main
