import ExactSeeds.SlotRuns.Proof.TopStandard
import ExactSeeds.SlotRuns.Proof.TopCosts
import ExactSeeds.SlotRuns.Proof.Premises
import ExactSeeds.SlotRuns.Proof.Honest
import ExactSeeds.SlotRuns.Proof.Addresses
/-! # The claims on runs on slots -/
namespace ExactSeeds.SlotRuns

theorem realizes : Realizes := Proof.realizes
theorem reduces : Reduces := Proof.reduces
theorem unforgeable : Unforgeable := Proof.unforgeable
theorem reads_held : ReadsHeld := Proof.readsHeld
theorem addresses : Addresses := Proof.addresses
theorem wins_addressed : WinsAddressed := Proof.winsAddressed
theorem realizes_addressed : RealizesAddressed := Proof.realizesAddressed
theorem asks : Asks := Proof.asks
theorem oracle_calls : OracleCalls := Proof.oracleCalls
theorem costs : Costs := Proof.costs
theorem approved : Approved := Proof.approved
theorem signs : Signs := Proof.signs
theorem stock_loop : StockLoop := Proof.stockLoop
theorem signs_carried : SignsCarried := Proof.signsCarried
theorem premises_met : PremisesMet := Proof.premisesMet
theorem profiles_met : ProfilesMet := Proof.profilesMet
theorem node_figure : NodeFigure := Proof.nodeFigure
theorem per_call : PerCall := Proof.perCall
theorem runs_bound : RunsBound := Proof.runsBound
theorem at_size : AtSize := Proof.atSize
theorem as_written : AsWritten := Proof.asWritten
theorem at_design : AtDesign := Proof.atDesign
end ExactSeeds.SlotRuns
