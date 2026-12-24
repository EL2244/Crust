import Frm.LateSum
import Frm.LateMore
import Frm.AdWCost
namespace Frm.Ad.W
open Comp
variable {Pt Pb In Sl X O HX HY A C : Type}
/-- **Calls of the simulator for a sum first**: as simRun_cost. -/
theorem simMix_cost (sum : Lab Sl In → Bool) {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (P : Pol Pt) (B : BoxPar Pt X O)
    (h b o : Nat) (c : A → Nat) : (simMix sum Γ P B A C).Cost
      (Sum.elim (fun _ => h * L) (Sum.elim (Sum.elim (fun _ => b + o) c) fun _ => h)) (iCost h b o c) := fun s q => by
  have old := simRun_cost (C := C) hL P B h b o c s q
  rcases q with x | ((_ | _ | r) | a) | x <;> try exact old
  simp only [simMix]; split
  · exact budget_map (value_budget Γ h b o c _ _) _
  · trivial
end Frm.Ad.W

namespace Frm.Late.Sum
open Skel Skel.Prog Comp
variable {Pt Pb In Sl X O HX HY A C : Type}
theorem party_budget {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (h : Nat) (ok Z i n l s x) :
    Budget (pCost h 0) (party Γ ok Z i n l s x) (h * L) := by
  cases x with
  | begin a W m =>
    simp only [party]; split
    · refine (Prog.Budget.bind (infos_budget h 0 i _) (m := h * L) fun o => ?_).mono (by omega)
      split
      · split
        · exact budget_map (advance_budget hL h 0 ..) _
        · trivial
      · trivial
    · trivial
  | next a m =>
    simp only [party]; split
    · refine budget_ask0 rfl fun b => ?_; split
      · exact budget_map (advance_budget hL h 0 ..) _
      · trivial
    · trivial
theorem impl_budget (Γ : Prg Pt Pb In Sl X O HX HY) (B : BoxPar Pt X O) (h b o : Nat) (c : A → Nat) (t q) :
    Budget (iCost h b o c) (impl (C := C) Γ B t q) (pCost h 0 q) := by
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, n, r⟩) | x
  · exact Late.impl_budget Γ B h b o c t (.inl (.info i g))
  · simp only [impl, pCost]; split
    · exact budget_map (holdAll_budget h b o c i _) _
    · trivial
  · trivial
  · exact Late.impl_budget Γ B h b o c t (.inr x)
theorem value_budget (Γ : Prg Pt Pb In Sl X O HX HY) (h b o : Nat) (c : A → Nat) (vs l) :
    Budget (iCost h b o c) (value (C := C) Γ vs l) (b + o) := by
  unfold value; split
  · trivial
  · split
    · trivial
    · exact ⟨Nat.le_add_right _ _, fun _ => ⟨by simp [iCost], fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩⟩
/-- **Calls of the simulator**: at most L calls of H for an event, and one bind and one opn for a call on the resource. -/
theorem sim_cost (sum : Lab Sl In → Bool) {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (P : Pol Pt) (Z : Par Pt)
    (B : BoxPar Pt X O) (h b o : Nat) (c : A → Nat) : (sim sum Γ P Z B A C).Cost (Sum.elim (fun _ => h * L)
      (Sum.elim (Sum.elim (fun _ => 0) (Sum.elim (fun _ => b + o) c)) fun _ => h)) (iCost h b o c) := fun s q => by
  rcases q with (⟨i, n, x⟩ | ⟨i, n, n'⟩) | (l | ((_ | ⟨i, r⟩ | r) | a)) | x
  · simp only [sim]; split
    · refine budget_ask0 rfl fun a => ?_; split
      · exact budget_map (Prog.Budget.via (fun t q => impl_budget Γ B h b o c t q) (party_budget hL h ..) _) _
      · exact budget_fail _ _
    · trivial
  · trivial
  · trivial
  · trivial
  · simp only [sim]; split
    · exact budget_map (value_budget Γ h b o c _ _) _
    · trivial
  · simp only [sim]; split
    · exact budget_map (value_budget Γ h b o c _ _) _
    · trivial
  · exact ⟨Nat.le_refl _, fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩
  · exact ⟨Nat.le_refl _, fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩
end Frm.Late.Sum
