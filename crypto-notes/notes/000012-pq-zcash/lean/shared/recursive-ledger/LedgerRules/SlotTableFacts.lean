import LedgerRules.PrivacyTableFacts
import LedgerRules.SlotNaturality
import LedgerRules.ClosedPlanShapesLemmas
/-! Further one-world facts that the table needs. -/
namespace LedgerRules.Criterion.PlanWorlds
open LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role} (p : KP P Hs accts roles)
/-- event k makes plan r -/
def Born (k r : Nat) : Prop := ∃ q tip ins outs pub cap chg m len ext hk tape ok, p.x[k]? = some (.plan r q tip ins outs pub cap chg m len ext hk tape ok)
/-- facts about plans (closed forms) -/
structure More : Prop where
  fund : ∀ r q pl (t : Nat) (a : Act Term) j, Shut p r q pl → (wired pl)[t]? = some (a, j) → a.sp = true → ∃ i, ((q, j), a.nt, i) ∈ p.w.credits
  opn : ∀ r i (n : Note Term), noteAt p.w (.out r i) = some n → ∃ k, Born p k r ∧ n.rcm = hT DomainTagNumber.rcm [.coin (3 * (k + 1)) (2 * i + 1), n.psi]
  owed : ∀ k e, p.x[k]? = some e → EntIs p (fun b s => ∃ l : List (Note Term), s = .bag (l.map dNote) ∧
    ∀ n ∈ l, n ∈ owed (env p) p.w (b.flatten.map (·.1))) k (ent p k) e
  time : ∀ k r k', Born p k r → ((∃ v f an e, Ver p k' v r f an e) ∨ ∃ i, p.x[k']? = some (.reveal (.note (.out r i)))) → k < k'
  born : ∀ k k' r, Born p k r → Born p k' r → k = k'
  hk : ∀ k r n, Born p k r → (ChgOf p r n ∨ ∃ t, OutAt p r t n) → acct p n.pk = none → n.pk ∈ (inp p k).words
end LedgerRules.Criterion.PlanWorlds
