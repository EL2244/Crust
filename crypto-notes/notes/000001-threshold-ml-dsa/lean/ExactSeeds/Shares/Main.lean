import ExactSeeds.Shares.Proof.TopStandard
import ExactSeeds.Shares.Proof.TopCosts
import ExactSeeds.Shares.Proof.Premises
import ExactSeeds.Shares.Proof.Honest
/-! # The claims on runs on shares -/
namespace ExactSeeds.Shares

theorem realizes : Realizes := Proof.realizes
theorem reduces : Reduces := Proof.reduces
theorem unforgeable : Unforgeable := Proof.unforgeable
theorem asks : Asks := Proof.asks
theorem oracle_calls : OracleCalls := Proof.oracleCalls
theorem costs : Costs := Proof.costs
theorem approved : Approved := Proof.approved
theorem signs : Signs := Proof.signs
theorem stock_loop : StockLoop := Proof.stockLoop
theorem signs_carried : SignsCarried := Proof.signsCarried
theorem premises_met : PremisesMet := Proof.premisesMet
theorem node_figure : NodeFigure := Proof.nodeFigure
theorem per_call : PerCall := Proof.perCall
theorem runs_bound : RunsBound := Proof.runsBound
theorem at_size : AtSize := Proof.atSize
theorem as_written : AsWritten := Proof.asWritten
theorem at_design : AtDesign := Proof.atDesign
end ExactSeeds.Shares
