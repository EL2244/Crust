import Frm.LateSumRuns
import Frm.DlVsServe
namespace Frm.Late.Sum
open Comp Classical Lean.Grind
open Frm.Arr (Rule sessions)
open Frm.Mac.Vs (ordinaryVs simVs vsum_ordinary serves_ordinary)
variable {Pt F Pb L In Sl X O HX HY A C : Type}

/-- If each request is a sum, the resource is the one for verified sums. -/
theorem mbox_sums (B : BoxPar Pt X O) : Ad.W.mbox (L := L) (Pb := Pb) (fun _ => true) B = Ad.vbox B := by
  unfold Ad.W.mbox Ad.vbox
  congr 1
  funext s q
  cases q <;> simp [Ad.W.Shown]

variable [Field F] [Mod F X] [Mod F O] {lam N f : Nat} {pt inv : Pt → F} {bad : List Pt} (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt)
  (Z : Par Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hq : Z.quo = whole) (h : Dl.Few f pt inv bad B.cor)
  (hQ : ∀ W, B.Q W → Dl.Big (f + 1) W) (hL : Lss.Linear F B) (n : Nat) (U : Mac.Vs.Lists Pt F X O lam N) (uY : List HY)
  {Y : Src Pt Pb X A C} (D : Dl.Born Y.init Y.hon Y.adv)
include hc hq h hQ hL
/-- **Late signer sets and resets on verified sums from the ordinary dealer**, among sets of f + 1 with at most f corrupt parties,
realize the ideal execution with error n |F|^(-lam) for n deliveries. -/
theorem ordinary_realizes (hM : Meets Γ P Z) (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) :
    Realizes (n * ((U.fld.length : Rat)⁻¹) ^ lam) (scheme Γ P Z uY (ordinaryVs f pt inv B n U D))
      (((((simVs _ f pt inv bad B.cor n U D.born).right (Dl Pt (Lab Sl In) X O) Unit).left HX HY).right (Ev Pt Sl In) Unit).comp
        (sim (fun _ => true) Γ P Z B A C)) (ideal Γ P B.x0 uY Y) :=
  sum_engine _ Γ P Z B uY (fun _ _ _ => rfl) hc (fun G φ a => (hL G φ a).reads) hq hM
    (mbox_sums B ▸ vsum_ordinary B h hQ hL hN n U D)
/-- **The same system runs its sessions** within n deliveries, through a network in which corrupt members follow the protocol. -/
theorem ordinary_complete (ρ : Rule Pt Pb In Sl O) (hn : ρ.cap = some n)
    (hρ : ∀ q l, ρ.may q l → Fits Γ q P Z B l ∧ Opens Γ B q) :
    Realizes 0 (sessions Γ P.cor ρ B.x0 uY Y) (netOn Γ P.cor ((Mac.Vs.relay B.cor).comp
      (((Mac.Vs.auAdder _ O lam (Dl.sham f pt inv []) (Frm.Sum.coOf (Dl.sham f pt inv [])) B.cor A C).left _ _).right _ _)))
      (scheme Γ P Z uY (ordinaryVs f pt inv B n U D)) :=
  complete_on Γ P Z B hc uY Y ⟨D.Ok, D.ok0, fun s x r i k => D.okS s x r k i, fun s q i => let ⟨o, e, _⟩ := D.read s q.1 q.2 i; ⟨o, e⟩⟩
    ρ hρ (by rw [hq, hn]; exact serves_ordinary h.dif hQ U D hL n)

end Frm.Late.Sum
