import LedgerRules.PrivacyFreeWordsBlind
import LedgerRules.SlotNaturality
import LedgerRules.RerunProve
/-! Definitions for the proof that the core on free words meets Blind (blind_K, in RerunOrderFree). -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders.OrderedCore
open LedgerRules.PassiveSlot
open List LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {l : W → W → Bool} {Q : W → Prop} {P : Par} {Hs : Hist} {Ok : OrdC}
variable (o l P Hs Q)
def altK : Alt (designH P Hs W o) := let c := designH P Hs W (reO o l)
  ⟨c.apply, c.R, c.accept, c.part, c.prove, c.job, c.ask, c.store, c.agg, c.mkBlk⟩
theorem alt_eq : designH (emp P) Hs W (reO o l) = alt (designH (emp P) Hs W o) (altK o l (emp P) Hs) := by krfl
def parK : ParOrders (designH P Hs W o) := ⟨Q, PRK o l Q P, fun f => ∃ i ws, f = Fact.d i ws, Chain o P (nrm P Hs)⟩
end LedgerRules.Criterion.TwoOrders.OrderedCore
