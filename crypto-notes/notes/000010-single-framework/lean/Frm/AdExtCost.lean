import Frm.AdWCostAll
import Frm.AdExtTop
namespace Frm.Ad.Ext
open Skel Skel.Prog Comp Lean.Grind
section
variable {Pt Pb In Sl X X' O O' Out HX HY A' C' α β : Type} {Γ : Prg Pt Pb In Sl X O HX HY} {L c : Nat}
theorem map_budget (f : α → β) (p : HP HX HY α) {n} (h : Budget (fun _ => 1) p.prog n) : Budget (fun _ => 1) (Key.HP.map f p).prog n := by
  induction p generalizing n with
  | ret a => trivial
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
/-- **Calls of the EUF-CMA adversary for shares over an extension field**, as over the field of the scheme. -/
theorem cma_budget (E : Lift X X' O O') (hL : Γ.Calls L) (ok fit : List Pt → Prop) (B : BoxPar Pt X' O') (mk idx n)
    {sim : Sl → List Pb → In → Out → Prog HX HY (List O)} (hc : ∀ a p m o, Budget (fun _ => 1) (sim a p m o) c) (o0 : Out)
    (σ : Simu A' C' _ _) {T : GP Pt Pb In HX HY _ _ _} {qH qS} (h1 : Budget (tCost 1 (L + c)) T qH) (h2 : Budget (tCost 0 1) T qS) (p : Pb) :
    let Z := Ev.toCma (((E.sim _ _).comp (Std.simStd Γ (pol ok []) mk idx n sim)).absorb
      (toStill (E.prg Γ) ok fit ((((σ.left HX HY).right _ _).comp (simA (E.prg Γ) ok B _ _)).absorb T))) p
    Budget (Sum.elim (fun _ => 1) fun _ => 0) Z qH ∧ Budget (Sum.elim (fun _ => 0) fun _ => 1) Z qS := by
  have hE : (E.prg Γ).Calls L := fun a p m vs => map_budget _ _ (hL ..)
  have e : ∀ k, (E.sim (Pt := Pt) (Pb := Pb) (In := In) (Sl := Sl) (Std.SA Pt ⊕ HX) ((Pb ⊕ Bool) ⊕ HY)).Cost k k :=
    fun k _ q => budget_map (budget_call k q) _
  have s := Std.simStd_cost Γ (pol ok []) mk idx n hc o0
  have a : (fun q => sCost 1 c (.inr q)) = Std.oHash (Pt := Pt) (In := In) (Sl := Sl) (HX := HX) c := by
    funext q; rcases q with (_ | _ | _ | _) | _ | _ <;> rfl
  have b : (fun q => sCost 0 1 (.inr q)) = Std.oOpn (Pt := Pt) (In := In) (Sl := Sl) (HX := HX) := by
    funext q; rcases q with (_ | _ | _ | _) | _ | _ <;> rfl
  have e1 : (fun q => Ev.tHash (.inr q)) = Std.fHash (Pt := Pt) (In := In) (HX := HX) := by funext q; cases q <;> rfl
  have e2 : (fun q => Ev.tEval (.inr q)) = Std.fEval (Pt := Pt) (In := In) (HX := HX) := by funext q; cases q <;> rfl
  exact Ev.toCma_budget
    (Simu.Cost.absorb (e1 ▸ a ▸ (e _).comp s.1) (fun x => by cases x <;> simp [Ev.tHash, sCost])
      (reduction_budget hE ok fit B σ 1 c (by rwa [Nat.one_mul])))
    (Simu.Cost.absorb (e2 ▸ b ▸ (e _).comp s.2) (fun x => by cases x <;> simp [Ev.tEval, sCost])
      (reduction_budget hE ok fit B σ 0 1 (by rwa [Nat.zero_mul, Nat.zero_add]))) p
end
/-- The program of UOV and MAYO calls H at most once in a step, and Sim does not call it. -/
theorem oil_calls {K Sa Mat T U V Oil Pk HY Pt In : Type} [CommRing K] [Mod K Sa] [Mod K V] (M : Key.Mayo Sa Mat T U V Oil Pk HY) :
    (M.prog K (Pt := Pt) (In := In)).Calls 1 ∧
      ∀ a p m o, Budget (fun _ => 1) (Key.Mayo.sim (Pk := Pk) (Pt := Pt) (In := In) (Sa := Sa) (V := V) (HY := HY) K a p m o) 0 :=
  ⟨fun a p m vs => by
    simp only [Key.Mayo.prog]; split
    · trivial
    · exact ⟨Nat.le_refl _, fun _ => trivial⟩
    · trivial, fun _ _ _ _ => trivial⟩
end Frm.Ad.Ext
