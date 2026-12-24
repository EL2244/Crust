import QuantumJoin.BaseSetFigure
import QuantumJoin.KeyLedgerBound
/-! # The bounds on built systems, and a run that meets all hypotheses -/
open Classical
set_option exponentiation.threshold 300
noncomputable section
namespace LedgerJoin.JoinResults
open QuantumRewinding QueryEngine FlatLedger.Gate.OneCallLayout
/-- Any IOP with (CK), compiled, meets the engine's clauses; the six-round proof has (SY), these errors and these densities. -/
alias wallet_fits := Compiled.hyp
alias six_symbol := Types6.sy
alias six_errors := Types6.errors
alias six_density := Types6.density
/-- Under Π every entry occurs with the chain's own label. -/
alias pins_own_label := PinRoute.Attack.all
alias key_own_label := KeyRoute.Ledger.all
/-- The hypothesis on the block proof, from any block proof whose claim gives the bodies (seal_built makes one from the oracle-free (RB)). -/
alias pins_block := PinRoute.Attack.block_ok
alias key_block := KeyRoute.Ledger.block_ok
/-- The games in the hypotheses are collapsing games, and the finders are programs. -/
alias pins_programs := PinRoute.Attack.programs
alias key_programs_flat := KeyRoute.Ledger.flat_programs
alias key_programs_read := KeyRoute.Ledger.read_programs
/-- With pins: the first two bounds of Theorem A1, for the six-round proof, any circuits and any block proof. -/
alias supply_bound_first_sys := PinRoute.Attack.first
alias supply_bound_sys := PinRoute.Attack.second
/-- The base set's grinding bits admit thresholds with round error 1.2 · 2^-114. -/
alias base_thresholds := SpendWitness.thresholds
/-- A choice with round error 1.01 · 2^-105 and a shorter Fill, and the second bound there: 2^38 transactions, 2^49 queries. -/
alias figure_thresholds := PinRoute.thresholds_b
alias figure_cut := PinRoute.picked
alias supply_figure := PinRoute.Attack.figure
/-- With the key: Theorem A2 by Theorem D, and Theorem K3(a) by Theorems K1 and K2, for any wallet proof, circuits and block proof. -/
alias win_bound_sys := KeyRoute.Ledger.nested_bound
alias win_bound_flat := KeyRoute.Ledger.flat_bound
alias win_bound_read := KeyRoute.Ledger.read_bound
/-- Every program with one query to the challenge oracle a step, in superposition or not, meets the budget. -/
alias budget_met := Script.bud
/-- The toy run with pins. -/
alias a_circuits := SpendWitness.circuits
alias a_refused := SpendWitness.refused
alias a_spends := BindingLedger.Spend.spends
alias a_not_val := BindingLedger.Spend.not_val
alias a_honest := SpendWitness.honest
alias a_sure := SpendWitness.sure
alias a_wins := SpendWitness.wins
alias a_bound := SpendWitness.bound
alias a_figure := SpendWitness.figure
local instance ord {n : ℕ} : LinearOrder (Fin n × Bv 256 × Option Bool) := linearOrderOfSTO WellOrderingRel
/-- Digests of 256 bits, links of 8, no program before, bit 0 of the history digest picks the spend; the base set's grinding bits, or none. -/
theorem a_closed [Grind] (h : Grind.bits = SpendWitness.bits6 ∨ Grind.bits = 0) :
    let A := SpendWitness.attack (Lk := Bv 8) (fun (_ : Unit) (y : Bv 256) => y 0 == 1) 0 (idle (0, 0, none))
    A.𝒯.Pr (fun x g => SpendWitness.Acc (fun _ y => y 0 == 1) 0 (idle (0, 0, none)) x g ∧
      (A.named ((SpendWitness.S _).mx (g (.inr ()))) x).Three) ≤ 1 / 2 ^ 56 := by
  rcases h with h | h
  · obtain ⟨_, _, _, t⟩ := SpendWitness.thresholds
    exact (SpendWitness.bound _ _ _ (fun _ _ => Nat.zero_le _) (h ▸ t)).trans (by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num [idle])
  · obtain ⟨_, _, _, t⟩ := SpendWitness.thresholds0
    exact (SpendWitness.bound _ _ _ (fun _ _ => Nat.zero_le _) (h ▸ t)).trans (by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num [idle])
end LedgerJoin.JoinResults
#print axioms LedgerJoin.JoinResults.supply_bound_first
#print axioms LedgerJoin.JoinResults.supply_bound_second
#print axioms LedgerJoin.JoinResults.win_bound_form
#print axioms LedgerJoin.JoinResults.supply_bound_first_sys
#print axioms LedgerJoin.JoinResults.supply_bound_sys
#print axioms LedgerJoin.JoinResults.supply_figure
#print axioms LedgerJoin.JoinResults.a_figure
#print axioms LedgerJoin.JoinResults.win_bound_sys
#print axioms LedgerJoin.JoinResults.win_bound_flat
#print axioms LedgerJoin.JoinResults.win_bound_read
#print axioms LedgerJoin.JoinResults.pins_block
#print axioms LedgerJoin.JoinResults.key_block
#print axioms LedgerJoin.JoinResults.pins_programs
#print axioms LedgerJoin.JoinResults.key_programs_flat
#print axioms LedgerJoin.JoinResults.key_programs_read
#print axioms LedgerJoin.JoinResults.a_sure
#print axioms LedgerJoin.JoinResults.a_wins
#print axioms LedgerJoin.JoinResults.a_closed
