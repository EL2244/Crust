import Frm.DlArrMore
import Frm.InvOne
import Frm.SelDef
namespace Frm.Arr
open Skel Comp Lean.Grind
/-- The system of the configuration, followed by the simulator ρ, realizes F: on each resource D that gives the shares of S with
error δ (MAC openings run on Mac.dealt), and on the dealer of uniform sharings, with MACs if the configuration names them. -/
def Gives {K Pb In Sl X O HX HY A C A₂ C₂ : Type} [CommRing K] [Mod K X] [Mod K O] (a : Arr) (hf : a.form ≠ .gated) (w : World a)
    (E : Env a K X O) (Γ : Prg (Fin a.N) Pb In Sl X O HX HY) (uY : List HY) (S : Src (Fin a.N) Pb X A C) (ε : Rat)
    (ρ : Simu (IA (Fin a.N) In Sl HX A) (IC (Fin a.N) Pb In O HY C) A₂ C₂) (F : Res (SH (Fin a.N) In HX) (SB Pb HY) A₂ C₂) : Prop :=
  (∀ (A' C' : Type) (D : Src (Fin a.N) Pb (Fin a.N → X) A' C') τ δ, Realizes δ D τ ((Lss.deal (sh a w E) (cor a w) 0).on S) →
    let p := build a w E Γ uY S D τ fun e => (hf e).elim
    Realizes (err a E δ + ε) p.R (p.σ.comp ρ) F) ∧
  ∀ (Z : Dl.Born S.init S.hon S.adv) (u : List X), u.Nodup → (∀ x, x ∈ u) → (∀ lam n, a.eng = .macs lam n → Mac.Indep (E.keys lam) lam) →
    let p := Dl.onDealer w E S Z Γ uY u (fun e => (hf e).elim) fun e => (hf e).elim
    Realizes (err a E 0 + ε) p.R (p.σ.comp ρ) F
theorem gives {K Pb In Sl X O HX HY A C A₂ C₂ : Type} [CommRing K] [Mod K X] [Mod K O] {a : Arr} {hf : a.form ≠ .gated} {w : World a}
    {E : Env a K X O} {Γ : Prg (Fin a.N) Pb In Sl X O HX HY} {uY : List HY} {S : Src (Fin a.N) Pb X A C} {ε : Rat} {ρ}
    {F : Res (SH (Fin a.N) In HX) (SB Pb HY) A₂ C₂} (hv : a.valid = true) (hΓ : Fits a K (Lin K) Γ)
    (hF : Realizes ε (ideal Γ (target a w) 0 uY S) ρ F) : Gives a hf w E Γ uY S ε ρ F :=
  ⟨fun _ _ _ _ _ h => pick hv hΓ _ h (fun e => (hf e).elim) hF,
   fun Z _ hn hm hV => Dl.dealt_then w hv E hΓ S Z hn hm hV _ (fun e => (hf e).elim) (fun e => (hf e).elim) hF⟩
variable {a : Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ .gated) (w : World a) (n : Nat)

section
open Frm.Inv
variable {K G In HX HY : Type} [Field K] [Mod K G]
theorem cls_maps {Pt Ky Pk Sp : Type} {C : Inv.Cls Ky Pk Sp In (V K) (W K G) HX HY} (h : Forms C) : Key.Maps (C.prg (Pt := Pt)) (Lin K) :=
  fun s p m vs => by
  unfold Inv.Cls.prg; dsimp only; split
  · intro y φ e
    obtain ⟨ψ, k, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨c₁, c₂, c₃, B, rfl⟩ := h _ _ _ _ _ _ k
    exact form_lin c₁ c₂ c₃ B s
  · exact fun _ e => nomatch e
theorem cls_lin {Pt Ky Pk Sp : Type} {C : Inv.Cls Ky Pk Sp In (V K) (W K G) HX HY}
    (h : ∀ y s m z vs ψ a, C.nx y s m z vs = some ψ → Lin K [0, a + 1] fun v => ψ (v 0) (v (a + 1))) :
    Key.Maps (C.prg (Pt := Pt)) (Lin K) := fun s p m vs => by
  unfold Inv.Cls.prg; dsimp only; split
  · intro y φ e
    obtain ⟨ψ, k, rfl⟩ := Option.map_eq_some_iff.1 e
    exact h _ _ _ _ _ _ s k
  · exact fun _ e => nomatch e
end

section
variable {K X Y In HX HY : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sig.Sigma K X Y In HX HY) (E : Env a K X (Y × X))
include hv ho
/-- **Schnorr and each homomorphic sigma protocol**, depth two. -/
theorem sigma_pick (hd : a.cls.depthOne = false) {uY : List HY} (hU : uY ≠ []) :
    Gives a hf w E (Sig.late S) uY (Std.stdSrc S.gen (S.alg (Pt := Fin a.N)).pub (fun _ => Dist.unif S.uX) Sig.mkSlot n) 0
      (Std.simStd (Sig.late S) (target a w) Sig.mkSlot some n (Sig.simLate (K := K))) (S.alg.res (target a w) true uY) :=
  gives hv ⟨ho.symm, fun h => absurd (hd.symm.trans h) nofun, fun s p m vs => by
    unfold Sig.late; dsimp only; split
    · intro φ e; cases e; exact Sig.lin_com S s
    · intro y φ e; cases e; exact Sig.lin_resp s _
    · exact fun _ e => (nomatch e), rfl⟩  (Sig.late_realizes S (target a w) n hU)
end

section
open Frm.Pre
variable {K Pk Pp In I V Ch HX HY : Type} [CommRing K] [Mod K V]
include hv ho
/-- **Selection** (hash-based keys from a dealer), depth two: the game with presignatures. -/
theorem sel_pick (hd : a.cls.depthOne = false) (S : Sel Pk Pp In I V Ch HX HY) (h0 : S.v0 = 0) (E : Env a K (I → V) (I → V))
    {uY : List HY} (hU : uY ≠ []) :
    Gives a hf w E (S.prg (Fin a.N)) uY (preSrc (S.two (Fin a.N)) mkS n) 0 (simPre (S.prg (Fin a.N)) (target a w) mkS n selSim)
      (preRes (S.two (Fin a.N)) (target a w) uY) := by
  have z : (fun _ => S.v0 : I → V) = 0 := by rw [h0]; rfl
  have r := sel_realizes S (target a w) n hU
  rw [z] at r
  exact gives hv ⟨ho.symm, fun h => absurd (hd.symm.trans h) nofun, fun s p m vs => all_std (sel_lin (K := K) S h0 s p m vs), z⟩  r
end
end Frm.Arr
