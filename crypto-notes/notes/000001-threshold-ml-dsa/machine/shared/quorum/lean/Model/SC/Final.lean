import Model.SC.Cuts
import Model.SK.Given
namespace E2E.RO
open Classical Skel Skel.Dist Skel.Prog E2E E2E.SK E2E.Fig E2E.SC
variable {K : Kem1}

def CWithin {α : Type} (A : CAdv K α) (qH qR qM qA : Nat) : Prop :=
  ∀ E, Budget (CCmd.cost RCmd.isHash) (A E) qH ∧ Budget (CCmd.cost RCmd.isRo) (A E) qR ∧ Budget (CCmd.cost RCmd.isMsg) (A E) qM ∧
    Budget (CCmd.cost RCmd.isKeyed) (A E) qA
theorem CWithin.timed {α : Type} {A : CAdv K α} {qH qR qM qA : Nat} (h : CWithin A qH qR qM qA) (C : Clock) :
    RWithin (timed C A) qH qR qM qA := fun E =>
  ⟨budget_timed C _ (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => Nat.zero_le _) _ _ _ (h E).1,
   budget_timed C _ (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => Nat.zero_le _) _ _ _ (h E).2.1,
   budget_timed C _ (fun _ _ _ _ _ _ => rfl) (fun q _ e => by cases q <;> first | exact Nat.le_refl _ | cases e) _ _ _ (h E).2.2.1,
   budget_timed C _ (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => Nat.zero_le _) _ _ _ (h E).2.2.2⟩
/-- The adversary B without its second output. -/
def drop2 {α β : Type} (B : RAdv K (α × β)) : RAdv K α := fun E => (B E).map (·.1)
theorem RWithin.drop2 {α β : Type} {B : RAdv K (α × β)} {qH qR qM qA : Nat} (h : RWithin B qH qR qM qA) : RWithin (drop2 B) qH qR qM qA :=
  fun E => ⟨(h E).1.bind (m := 0) fun _ => trivial, (h E).2.1.bind (m := 0) fun _ => trivial, (h E).2.2.1.bind (m := 0) fun _ => trivial,
    (h E).2.2.2.bind (m := 0) fun _ => trivial⟩
theorem CWithin.stop {α : Type} {A : CAdv K α} {qH qR qM qA : Nat} (h : CWithin A qH qR qM qA) :
    CWithin (fun E => stop CCmd.isHear (A E)) qH qR qM qA := fun E =>
  ⟨T.budget_stop _ (h E).1, T.budget_stop _ (h E).2.1, T.budget_stop _ (h E).2.2.1, T.budget_stop _ (h E).2.2.2⟩

theorem window_nil (U : Setup) (d Λ : Nat) : Window (U.com d) d Λ [] := fun _ => by
  have b := (U.fit d).2.2.2; have t := (U.fit2 d).2.2.1
  rw [List.filter_congr (q := (U.com d).cor) fun i _ => by simp]; omega
end E2E.RO
