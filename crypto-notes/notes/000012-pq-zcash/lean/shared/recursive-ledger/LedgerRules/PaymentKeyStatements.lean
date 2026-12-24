import LedgerRules.CoalitionPaymentKeys
import LedgerRules.SlotNaturality
import LedgerRules.PlainRunWordsLemmas
/-! Payment keys that the coalition writes in passive plays: statements. -/
namespace LedgerRules.Criterion.PlanWorlds.PackKeyWords
open LedgerRules.PassiveSlot LedgerRules.Criterion.PaymentKeys
open LedgerRules.ChainCircuits
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role}
/-- ordered words of the entries below k, at events other than send and block (of a revealed seed's entry: the seed) -/
def OW (p : KP P Hs accts roles) (k : Nat) (a : Term) : Prop := ∃ j < k, ∃ e, p.x[j]? = some e ∧ ordEv e = true ∧ a ∈ ow (ent p j) ∧ ∀ l, a ≠ .h DomainTagNumber.an l
variable (P Hs) in
def PkO : Prop := ∀ accts roles (p : KP P Hs accts roles), calm p.x = true → noHk p.x = true → p.w.hkeys = [] ∧
  (∀ k a x, Val p (.pk a) x → Der (fun y => ∃ j < k, y ∈ (ent p j).words) x → Der (OW p k) x) ∧
  ∀ k, (∃ l, inp p k = .ws l) ∧ ∀ x ∈ (inp p k).words, (∃ a ∈ accts, Val p (.pk a) x) ∧ Der (OW p k) x
end LedgerRules.Criterion.PlanWorlds.PackKeyWords
