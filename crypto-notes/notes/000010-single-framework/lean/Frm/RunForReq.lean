import Frm.RunForDoor
import Frm.RunMore
namespace Frm
open Skel Skel.Prog Comp Classical
variable {Pt Pb In Sl X O HX HY A C A' C' : Type} {δ : Rat}

/-- 1 for each request of an honest party to the layer, and c for the calls of the adversary. -/
def reqCost (c : A → Nat) : BH Pt (Lab Sl In) X O ⊕ A → Nat | .inl (.opn ..) => 1 | .inl _ => 0 | .inr a => c a
/-- 1 for each activation of a party, and c for the calls at the adversary's interface of the layer. -/
def actCost (c : A → Nat) : SH Pt In HX ⊕ ((Pt × Act Sl In) ⊕ (A ⊕ HX)) → Nat
  | .inr (.inl _) => 1 | .inr (.inr (.inl a)) => c a | _ => 0
/-- An activation causes at most one request. -/
theorem toLayer_requests {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (P : Pol Pt) (uY : List HY) {c : A → Nat} {n : Nat}
    {D : Prog _ (SB Pb HY ⊕ (Unit ⊕ (C ⊕ HY))) Bool} (b : Budget (actCost c) D n) : Budget (reqCost c) (toLayer Γ P uY D) n := by
  have a : Budget (Sum.elim (pCost 0 1) (Sum.elim c fun _ => 0)) ((run Γ P).absorb D) n := fun t _ =>
    budget_map (Prog.Budget.via (fun t q => by
      rcases q with (x | a | i) | q | q | q
      · exact budget_map (budget_inL (budget_map (budget_inR (budget_call _ _)) _)) _
      · trivial
      · refine budget_map (budget_inL ?_) _
        exact ⟨Nat.le_refl 0, fun _ => True.intro⟩
      · refine budget_map (budget_inL ?_) _
        simp only [run]; split
        · trivial
        · exact budget_map ((party_budget hL 0 1 ..).mono (by simp [actCost])) _
      · exact budget_map (budget_inR (budget_call _ _)) _
      · exact budget_map (budget_inR (budget_call _ _)) _) b t) _
  exact fun t _ => budget_map (Prog.Budget.via (fun t q => by
    rcases q with (q | q) | q | q
    · cases q <;> exact budget_map (budget_inL (budget_call _ _)) _
    · exact fun _ _ => trivial
    · exact budget_map (budget_inR (budget_call _ _)) _
    · exact fun _ _ => trivial) a t) _
/-- **A bound that also counts the requests of honest parties** gives the premise of the theorems for one distinguisher, with
activations counted. -/
theorem at_of_requests {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (P : Pol Pt) (uY : List HY)
    {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {σ : Simu A' C' A C} {I} {c : A' → Nat} {n : Nat}
    (h : ∀ T, Budget (reqCost c) T n → RealizesAt T δ R σ I) {D} (b : Budget (actCost c) D n) :
    RealizesAt (toLayer Γ P uY D) δ R σ I := h _ (toLayer_requests hL P uY b)
theorem request_costs (c : A → Nat) (i : Pt) (r : Req Pt (Lab Sl In) X O) (x : Act Sl In) (a : A) :
    reqCost c (.inl (.opn i r)) = 1 ∧ reqCost c (.inl (.get i r)) = 0 ∧ actCost (HX := HX) c (.inr (.inl (i, x))) = 1 ∧
      actCost (Pt := Pt) (Sl := Sl) (In := In) (HX := HX) c (.inr (.inr (.inl a))) = c a := ⟨rfl, rfl, rfl, rfl⟩
end Frm
