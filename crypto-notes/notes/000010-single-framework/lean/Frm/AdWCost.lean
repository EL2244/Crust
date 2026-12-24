import Frm.AdWStatic
import Frm.RunMore
namespace Frm.Ad.W
open Skel Skel.Prog Comp
variable {Pt Pb In Sl X O HX HY A C : Type}

theorem pstep_budget {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (h : Nat) (ok i ap x q) :
    Budget (pCost h 0) (pstep Γ ok i ap x q) (h * L) := by
  cases q with
  | begin a m =>
    simp only [pstep]; split
    · refine (Prog.Budget.bind (infos_budget h 0 i _) (m := h * L) fun o => ?_).mono (by omega)
      split
      · split
        · exact advance_budget hL h 0 ..
        · trivial
      · trivial
    · trivial
  | next a m =>
    simp only [pstep]; split
    · refine budget_ask0 rfl fun b => ?_; split
      · exact advance_budget hL h 0 ..
      · trivial
    · trivial
theorem impl_budget (Γ : Prg Pt Pb In Sl X O HX HY) (B : BoxPar Pt X O) (h b o : Nat) (c : A → Nat) (t q) :
    Budget (iCost h b o c) (impl (C := C) Γ B t q) (pCost h 0 q) := by
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | x
  · exact budget_map (hold_budget h b o c i g) _
  · simp only [impl, pCost]; split
    · exact budget_map (holdAll_budget h b o c i _) _
    · trivial
  · trivial
  · exact budget_map (budget_inR (budget_inR (budget_call (fun _ => h) x))) _
theorem value_budget (Γ : Prg Pt Pb In Sl X O HX HY) (h b o : Nat) (c : A → Nat) (t r) :
    Budget (iCost h b o c) (value (C := C) Γ t r) (b + o) := by
  unfold value; split
  · trivial
  · split
    · trivial
    · exact ⟨Nat.le_add_right _ _, fun _ => ⟨by simp [iCost], fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩⟩
/-- **Calls of the simulator**: at most L calls of H for an activation, one bind and one opn for a delivery or a look at a sum. -/
theorem simRun_cost {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (P : Pol Pt) (B : BoxPar Pt X O) (h b o : Nat)
    (c : A → Nat) : (simRun Γ P B A C).Cost
      (Sum.elim (fun _ => h * L) (Sum.elim (Sum.elim (fun _ => b + o) c) fun _ => h)) (iCost h b o c) := fun s q => by
  rcases q with ⟨i, x⟩ | ((_ | ⟨i, r⟩ | r) | a) | x
  · simp only [simRun]; split
    · trivial
    · refine budget_ask0 rfl fun a => ?_; split
      · exact budget_map (Prog.Budget.via (fun t q => impl_budget Γ B h b o c t q) (budget_map (pstep_budget hL h ..) _) _) _
      · exact budget_fail _ _
  · trivial
  · simp only [simRun]; split
    · exact budget_map (value_budget Γ h b o c ..) _
    · trivial
  · simp only [simRun]; split
    · exact budget_map (value_budget Γ h b o c ..) _
    · trivial
  · exact budget_map (budget_inR (budget_inL (budget_call c a))) _
  · exact budget_map (budget_inR (budget_inR (budget_call (fun _ => h) x))) _

end Frm.Ad.W
