import Frm.LateParty
namespace Frm.Late
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C : Type}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {P P' : Pol Pt} {Z : Par Pt} {B : BoxPar Pt X O} {uY : List HY} {S : Src Pt Pb X A C}

structure Top (Γ : Prg Pt Pb In Sl X O HX HY) (P P' : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) {σ : Type}
    (ps : Procs Pt Pb In Sl X O) (w : Wd Pt Pb In Sl X O HX HY σ) : Prop where
  inv : Inv Γ P Z B w
  good : ∀ i n k, Good Γ P P' Z w i k (ps (i, n) k)
  steady : ∀ j r v, Z.res j = false → (j, r, v) ∈ w.1.log → r.lab.2.2 = 0 → ps (j, 0) (r.lab.1, none) ≠ .idle
theorem Top.quiet {σ : Type} {ps} {w w' : Wd Pt Pb In Sl X O HX HY σ} (hB : BoxPar.Reads B) (h : Top Γ P P' Z B ps w) (e : Ext w w')
    (l : w'.1.log = w.1.log) (a : w'.1.allowed = w.1.allowed) (v : w'.1.vs = w.1.vs) (p : w'.2.1.ph = w.2.1.ph) :
    Top Γ P P' Z B ps w' := ⟨h.inv.quiet hB e l a v p, fun i n k => (h.good i n k).mono e, by rw [l]; exact h.steady⟩
noncomputable def aps (e : ESt Pt Pb In Sl X O) (i : Pt) : List (Appr Pt In) := e.appr.filter (·.1 = i)
abbrev LS (Pt Pb In Sl X O HX HY σ : Type) := ((Pt → List (Appr Pt In)) × Procs Pt Pb In Sl X O) × RS Pt Pb In Sl X O HX HY σ
abbrev IS (Pt Pb In Sl X O HX HY σ : Type) :=
  (Procs Pt Pb In Sl X O × SB' Pt In Sl X O) × (ESt Pt Pb In Sl X O × (σ × Table HX HY))
def Rel (Γ : Prg Pt Pb In Sl X O HX HY) (P P' : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) {σ : Type} (a : LS Pt Pb In Sl X O HX HY σ)
    (b : IS Pt Pb In Sl X O HX HY σ) : Prop := a = ((aps b.2.1, b.1.1), real (b.1.2, b.2)) ∧ Top Γ P P' Z B b.1.1 (b.1.2, b.2)
theorem ext_τ {σ : Type} (t : SB' Pt In Sl X O) (e : ESt Pt Pb In Sl X O) (s s' : σ) {τ τ' : Table HX HY} (h : TExt τ τ') :
    Ext (t, (e, (s, τ))) (t, (e, (s', τ'))) :=
  ⟨fun _ x => x, fun _ _ x => x, fun _ x => x, h, fun _ x => x, fun _ _ _ x => ⟨_, x, List.prefix_refl _⟩⟩
section
variable {H B' N D H₁ B₁ A₁ C₁ A₂ C₂ : Type} (R : Res H₁ B₁ A₁ C₁) (π : Proto H B' N D H₁ B₁)
theorem on_advL (t : π.τ) (s : R.σ) (n G) : ((π.on R).adv (t, s) (.inl n)).E G =
    ((π.net t n).run R.hon s).E fun r => G (.inl r.1.1, (r.1.2, r.2)) := (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem on_advR (t : π.τ) (s : R.σ) (a G) : ((π.on R).adv (t, s) (.inr a)).E G = (R.adv s a).E fun r => G (.inr r.1, (t, r.2)) :=
  E_map _ _ _
theorem on_init (G) : (π.on R).init.E G = R.init.E fun s => G (π.t0, s) := E_map _ _ _
theorem simu_init (T : Simu A₂ C₂ A₁ C₁) (G) : (T.on R).init.E G = R.init.E fun s => G (T.t0, s) := E_map _ _ _
end
noncomputable abbrev RR (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (uY : List HY) (S : Src Pt Pb X A C) :=
  scheme Γ P Z uY ((qbox B Z.quo).on S)
noncomputable abbrev II (Γ : Prg Pt Pb In Sl X O HX HY) (P P' : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (uY : List HY) (S : Src Pt Pb X A C) :=
  (sim Γ P Z B A C).on (ideal Γ P' B.x0 uY S)
section
variable (u : Procs Pt Pb In Sl X O × SB' Pt In Sl X O) (e : ESt Pt Pb In Sl X O) (s : S.σ) (τ : Table HX HY)
  (y : (Pt → List (Appr Pt In)) × Procs Pt Pb In Sl X O) (d : Dl Pt (Lab Sl In) X O) (b : BSt Pt Pb (Lab Sl In) X O)
  (G : OutC Pt In Sl X O HY C × LS Pt Pb In Sl X O HX HY S.σ → Rat)
theorem ihon (q) (G : _ × IS Pt Pb In Sl X O HX HY S.σ → Rat) : ((II Γ P P' Z B uY S).hon (u, (e, (s, τ))) q).E G =
    (((exec Γ P' B.x0).hon e q).run (Sum.low S uY) (s, τ)).E fun r => G (r.1.1, (u, (r.1.2, r.2))) :=
  (E_map _ (wrap (exec Γ P' B.x0).hon (Sum.low S uY) (e, (s, τ)) q) _).trans (E_wrap _ _ _ _ _ _)
theorem iadv (q) (G : _ × IS Pt Pb In Sl X O HX HY S.σ → Rat) : ((II Γ P P' Z B uY S).adv (u, (e, (s, τ))) q).E G =
    (((sim Γ P Z B A C).step u q).run (iad Γ P' B uY S) (e, (s, τ))).E fun r => G (r.1.1, (r.1.2, r.2)) :=
  E_wrap (sim Γ P Z B A C).step (iad Γ P' B uY S) u _ q G
theorem rhon (x : RS Pt Pb In Sl X O HX HY S.σ) (q) (G : _ × LS Pt Pb In Sl X O HX HY S.σ → Rat) : ((RR Γ P Z B uY S).hon (y, x) q).E G =
    (((run Γ P Z).hon y q).run (rst Z B uY S) x).E fun r => G (r.1.1, (r.1.2, r.2)) := E_wrap (run Γ P Z).hon (rst Z B uY S) y x q G
theorem radv_ev (x : RS Pt Pb In Sl X O HX HY S.σ) (q) : ((RR Γ P Z B uY S).adv (y, x) (.inl q)).E G =
    (((run Γ P Z).net y q).run (rst Z B uY S) x).E fun r => G (.inl r.1.1, (r.1.2, r.2)) :=
  on_advL ((proc.on ((qbox B Z.quo).on S)).par (oracle uY)) (run Γ P Z) y x q G
theorem radv_dl (l) : ((RR Γ P Z B uY S).adv (y, ((d, (b, s)), τ)) (.inr (.inl (.inl l)))).E G =
    G (.inr (.inl (.inl ())), (y, ((l, (b, s)), τ))) :=
  (on_advR ((proc.on ((qbox B Z.quo).on S)).par (oracle uY)) (run Γ P Z) y _ _ G).trans ((padv_l (proc.on ((qbox B Z.quo).on S)) (oracle uY) (d, (b, s)) τ _ _).trans
    ((on_advL ((qbox B Z.quo).on S) proc d (b, s) l _).trans (E_ret _ _ _ _)))
theorem radv_q (q) : ((RR Γ P Z B uY S).adv (y, ((d, (b, s)), τ)) (.inr (.inl (.inr (.inl q))))).E G =
    (((qbox B Z.quo).net b q).run S.hon s).E fun r => G (.inr (.inl (.inr (.inl r.1.1))), (y, ((d, (r.1.2, r.2)), τ))) :=
  (on_advR ((proc.on ((qbox B Z.quo).on S)).par (oracle uY)) (run Γ P Z) y _ _ G).trans ((padv_l (proc.on ((qbox B Z.quo).on S)) (oracle uY) (d, (b, s)) τ _ _).trans
    ((on_advR ((qbox B Z.quo).on S) proc d (b, s) _ _).trans (on_advL S (qbox B Z.quo) b s q _)))
theorem radv_src (a) : ((RR Γ P Z B uY S).adv (y, ((d, (b, s)), τ)) (.inr (.inl (.inr (.inr a))))).E G =
    (S.adv s a).E fun r => G (.inr (.inl (.inr (.inr r.1))), (y, ((d, (b, r.2)), τ))) :=
  (on_advR ((proc.on ((qbox B Z.quo).on S)).par (oracle uY)) (run Γ P Z) y _ _ G).trans ((padv_l (proc.on ((qbox B Z.quo).on S)) (oracle uY) (d, (b, s)) τ _ _).trans
    ((on_advR ((qbox B Z.quo).on S) proc d (b, s) _ _).trans (on_advR S (qbox B Z.quo) b s a _)))
theorem radv_hash (x) : ((RR Γ P Z B uY S).adv (y, ((d, (b, s)), τ)) (.inr (.inr x))).E G =
    (lazy uY τ x).E fun r => G (.inr (.inr r.1), (y, ((d, (b, s)), r.2))) :=
  (on_advR ((proc.on ((qbox B Z.quo).on S)).par (oracle uY)) (run Γ P Z) y _ _ G).trans (padv_r (proc.on ((qbox B Z.quo).on S)) (oracle uY) (d, (b, s)) τ x _)
end

end Frm.Late
