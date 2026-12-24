import LedgerRules.BuiltSlotPassive
import LedgerRules.NearestNodeModel
import LedgerRules.WireOrderAdmit
/-! The sorting cores on any history slot; whole runs for orders of a class, one coalition at a time. -/
namespace LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits LedgerRules.Criterion
def designSH (P : Par) (Hs : Hist) : Design := fun _ _ o => coreS o P (nrm P Hs) (fun _ => 0) (arch o P _)
def designPSH (P : Par) (Hs : Hist) (cap : Option Nat) : Design := fun W _ o => prof o (designSH P Hs W o) cap
def designVH (P : Par) (Hs : Hist) (em : Bool) : Design := fun _ _ o => coreV o P em (nrm P Hs) (fun _ => 0) (arch o P _)
theorem tag_eq' {P Hs lt} (m : Move (PlanWorlds.KC P Hs lt)) : ((tagD m.input).getD 0).toNat = mtag m := by
  cases m with
  | plan => rw [tag_plan]; rfl
  | join _ _ hos => cases hos <;> rfl
  | _ => rfl
variable (D : Design) (ok : Ords) (mde : Mode) (P : List Ev → Bool) (L : Leak) (accts : List Acct) (roles : List Role)
def WholeAtO : Prop := ∀ (p q : Play D accts roles), ok p.lt → ok q.lt → p.good mde P = true → q.good mde P = true →
  LeakEq (L roles p.x) (L roles q.x) → p.ms.length = q.ms.length → (∀ m ∈ p.ms, m.input = .nil) → (∀ m ∈ q.ms, m.input = .nil) →
  ∃ r : Play D accts roles, ok r.lt ∧ r.act = q.act ∧ r.x = q.x ∧ OEq p.lt r.lt (p.seen 0) (r.seen 0)
theorem atO_iff : (PrivOnO D ok mde P L ↔ ∀ a r, PrivAtO D ok mde P L a r) ∧ (CountO D ok mde P L ↔ ∀ a r, CountAtO D ok mde P L a r) ∧
    (WholeO D ok mde P L ↔ ∀ a r, WholeAtO D ok mde P L a r) := ⟨.rfl, .rfl, .rfl⟩
end LedgerRules.PassiveSlot
