import Frm.AdStill
import Frm.RunMore
namespace Frm.Ad
open Skel Skel.Prog Comp
variable {Pt Pb In Sl X O HX HY A C A' C' α : Type}

/-- h for a call of H at either interface, and a for an activation of a party. -/
def tCost (h a : Nat) : (SH Pt In HX ⊕ Pt) ⊕ (((Pt × Act Sl In) ⊕ Pt) ⊕ (A' ⊕ HX)) → Nat
  | .inl (.inl (.hash _)) => h | .inr (.inl (.inl _)) => a | .inr (.inr (.inr _)) => h | _ => 0
/-- h for a call of H at either interface, and o for an opening of the ideal execution. -/
def sCost (h o : Nat) : SH Pt In HX ⊕ IA Pt In Sl HX A → Nat
  | .inl (.hash _) => h | .inr q => iCost h 0 o (fun _ => 0) q | _ => 0
def qCost (h o : Nat) : QA Pt In Sl HX A → Nat
  | .inl (.inl q) => sCost (Sl := Sl) (A := A) h o (.inl q) | .inr (.inl q) => sCost h o (.inr q) | _ => 0

theorem approveAll_budget (h o : Nat) (m : In) : ∀ l : List Pt, Budget (sCost h o) (approveAll m l : WP Pt Pb In Sl O HX HY A C _) 0
  | [] => trivial
  | _ :: l => budget_ask0 rfl fun _ => approveAll_budget h o m l
theorem toStill_budget (Γ : Prg Pt Pb In Sl X O HX HY) (ok fit : List Pt → Prop) (h o : Nat) {T : Prog (QA Pt In Sl HX A) (AA Pt Pb In O HY C) α}
    {n : Nat} (hT : Budget (qCost h o) T n) : Budget (sCost h o) (toStill Γ ok fit T) n := by
  have p : ∀ q k, Budget (sCost h o) (pass q k : WP Pt Pb In Sl O HX HY A C _) (sCost h o q) := fun _ _ => ⟨Nat.le_refl _, fun _ => trivial⟩
  refine budget_map (Prog.Budget.via (fun t q => ?_) hT _) _
  rcases q with ((x | a | i) | i) | ((_ | ⟨i, g⟩ | ⟨a, m⟩ | ⟨a, m⟩) | q) | _
  · exact p _ _
  · simp only [still]; split
    · trivial
    · exact p _ _
  · exact p _ _
  · simp only [still]; split
    · trivial
    · exact budget_fail _ _
  · trivial
  · exact p _ _
  · simp only [still]; split
    · exact Prog.Budget.bind (m := 0) (approveAll_budget h o m _) fun _ => p _ _
    · trivial
  · exact p _ _
  · exact p _ _
  · trivial
theorem simA_cost {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (ok : List Pt → Prop) (B : BoxPar Pt X O) (h o : Nat) :
    (simA Γ ok B A C).Cost (fun q => tCost h (h * L + o) (.inr q)) fun q => qCost h o (.inr q) := fun t q => by
  refine budget_ask0 rfl fun a => ?_
  split
  · next c =>
    have k := simRun_cost (A := A) (C := C) hL (pol ok c) (par B c) h 0 o (fun _ => 0) t
    refine budget_inL ?_
    rcases q with (x | i) | (a | _) | x
    · exact budget_map ((k (.inl x)).mono (by simp [tCost])) _
    · trivial
    · exact budget_map ((k (.inr (.inl a))).mono (by cases a <;> simp [tCost])) _
    · trivial
    · exact budget_map (k (.inr (.inr x))) _
  · exact budget_fail _ _
/-- **Calls of the reduction under adaptive corruptions.** For a program that calls H at most L times in a step and any simulator σ of
the MPC layer, each activation of a party costs at most L calls of H and one opening. -/
theorem reduction_budget {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (ok fit : List Pt → Prop) (B : BoxPar Pt X O)
    (σ : Simu A' C' ((BN Pt (Lab Sl In) X O ⊕ A) ⊕ Unit) ((BD Pt (Lab Sl In) X O ⊕ C) ⊕ List Pt)) (h o : Nat)
    {T : GP Pt Pb In HX HY _ _ α} {n : Nat} (hT : Budget (tCost h (h * L + o)) T n) :
    Budget (sCost h o) (toStill Γ ok fit ((((σ.left HX HY).right _ _).comp (simA Γ ok B A C)).absorb T)) n := by
  refine toStill_budget Γ ok fit h o (Simu.Cost.absorb (Simu.Cost.comp ?_ (simA_cost hL ok B h o)) (fun x => ?_) hT)
  · exact Simu.Cost.right _ (Simu.Cost.left _ (fun t a => budget_zero _ _) fun _ => Nat.le_refl _) fun n => by cases n <;> exact Nat.le_refl _
  · rcases x with (_ | _ | _) | _ <;> exact Nat.le_refl _

end Frm.Ad
