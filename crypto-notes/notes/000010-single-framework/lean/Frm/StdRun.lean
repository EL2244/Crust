import Frm.StdGen
namespace Frm.Std
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O Out HX HY α : Type}

section gen
variable {H B A C H' B' N D A' C' H₂ B₂ A₂ C₂ : Type}
theorem on_hon (π : Proto H' B' N D H B) (R : Res H B A C) (t s q f) : ((π.on R).sys.step (t, s) (.inl q)).E f =
    ((π.hon t q).run R.hon s).E fun r => f (.inl r.1.1, (r.1.2, r.2)) := by simp [wrap]
theorem on_net (π : Proto H' B' N D H B) (R : Res H B A C) (t s q f) : ((π.on R).sys.step (t, s) (.inr (.inl q))).E f =
    ((π.net t q).run R.hon s).E fun r => f (.inr (.inl r.1.1), (r.1.2, r.2)) := by simp [wrap]
theorem on_adv (π : Proto H' B' N D H B) (R : Res H B A C) (t s q f) : ((π.on R).sys.step (t, s) (.inr (.inr q))).E f =
    (R.adv s q).E fun r => f (.inr (.inr r.1), (t, r.2)) := by simp
theorem par_honL (R : Res H B A C) (Q : Res H₂ B₂ A₂ C₂) (s t q f) : ((R.par Q).hon (s, t) (.inl q)).E f =
    (R.hon s q).E fun r => f (.inl r.1, (r.2, t)) := by simp
theorem par_honR (R : Res H B A C) (Q : Res H₂ B₂ A₂ C₂) (s t q f) : ((R.par Q).hon (s, t) (.inr q)).E f =
    (Q.hon t q).E fun r => f (.inr r.1, (s, r.2)) := by simp
theorem sim_hon (S : Simu A' C' A C) (R : Res H B A C) (t s q f) : ((S.on R).sys.step (t, s) (.inl q)).E f =
    (R.hon s q).E fun r => f (.inl r.1, (t, r.2)) := by simp
theorem sim_adv (S : Simu A' C' A C) (R : Res H B A C) (t s q f) : ((S.on R).sys.step (t, s) (.inr q)).E f =
    ((S.step t q).run R.adv s).E fun r => f (.inr r.1.1, (r.1.2, r.2)) := by simp [wrap]
end gen

noncomputable def srcAns (pub : X → Pb) (mk : List Pt → Pb) (s : SSt Pt X) (i : Pt) : Nat → Option (Pb × X)
  | 0 => if i ∈ s.given then some (pub s.k, s.k) else none
  | g + 1 => if (g, i) ∈ s.handed then (s.slot g).map fun z => (mk z.1, z.2) else none
noncomputable def look1 (c : Cache Pb X) (g : Nat) : Option (Pb × X) → Option Pb × Cache Pb X
  | some x => ((c.keep g x g).map (·.1), c.keep g x)
  | none => (none, c)

abbrev RS (Pt Pb In Sl X O HX HY : Type) := ESt Pt Pb In Sl X O × (SSt Pt X × Table HX HY)
abbrev IS (Pt In Sl X O HX HY : Type) := MSt Pt In Sl O × (X × Table HX HY × List (Appr Pt In) × List Pt)
abbrev Ans (Pt Pb In O HY : Type) := SB Pb HY ⊕ (EC Pt Pb In O ⊕ ((Pb ⊕ Bool) ⊕ HY))
abbrev Qu (Pt In Sl HX : Type) := SH Pt In HX ⊕ (EA Pt In Sl ⊕ (SA Pt ⊕ HX))

section real
variable (gen : Dist X) (pub : X → Pb) (D : X → Dist X) (mk : List Pt → Pb) (n : Nat) (uY : List HY)
noncomputable def lowH : Step (SSt Pt X × Table HX HY) ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) :=
  ((stdSrc gen pub D mk n).par (oracle uY)).hon
theorem E_read (c : Cache Pb X) (i : Pt) (g : Nat) (s : SSt Pt X) (τ : Table HX HY) (G) :
    ((inL (read1 c i g)).run (lowH gen pub D mk n uY) (s, τ)).E G = G (look1 c g (srcAns pub mk s i g), (s, τ)) := by
  have e : ∀ F, (lowH gen pub D mk n uY (s, τ) (.inl (i, g))).E F = F (.inl (srcAns pub mk s i g), (s, τ)) := fun F => by
    cases g <;> exact (par_honL (stdSrc gen pub D mk n) (oracle uY) s τ _ F).trans (E_pure _ _)
  simp only [read1, inL, Prog.run, E_bind]
  rw [e]
  cases srcAns pub mk s i g <;> simp only [inL, Prog.run, E_pure, look1]
theorem E_H (U : Prog HX HY α) (s : SSt Pt X) (τ : Table HX HY) (G) :
    ((inR U).run (lowH gen pub D mk n uY) (s, τ)).E G = (U.run (lazy uY) τ).E fun r => G (r.1, (s, r.2)) :=
  E_inR (fun τ => (s, τ)) (fun τ q F => par_honR (stdSrc gen pub D mk n) (oracle uY) s τ q F) U τ G

variable (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (x0 : X)
noncomputable def rStep : Step (RS Pt Pb In Sl X O HX HY) (Qu Pt In Sl HX) (Ans Pt Pb In O HY) :=
  (ideal Γ P x0 uY (stdSrc gen pub D mk n)).sys.step
variable (e : ESt Pt Pb In Sl X O) (s : SSt Pt X) (τ : Table HX HY) (f : Ans Pt Pb In O HY × RS Pt Pb In Sl X O HX HY → Rat)
theorem r_hon (q) : (rStep gen pub D mk n uY Γ P x0 (e, (s, τ)) (.inl q)).E f =
    (((exec Γ P x0).hon e q).run (lowH gen pub D mk n uY) (s, τ)).E fun r => f (.inl r.1.1, (r.1.2, r.2)) :=
  on_hon (exec Γ P x0) ((stdSrc gen pub D mk n).par (oracle uY)) e (s, τ) q f
theorem r_net (q) : (rStep gen pub D mk n uY Γ P x0 (e, (s, τ)) (.inr (.inl q))).E f =
    (((exec Γ P x0).net e q).run (lowH gen pub D mk n uY) (s, τ)).E fun r => f (.inr (.inl r.1.1), (r.1.2, r.2)) :=
  on_net (exec Γ P x0) ((stdSrc gen pub D mk n).par (oracle uY)) e (s, τ) q f
theorem r_src (q) : (rStep gen pub D mk n uY Γ P x0 (e, (s, τ)) (.inr (.inr (.inl q)))).E f =
    ((stdSrc gen pub D mk n).adv s q).E fun r => f (.inr (.inr (.inl r.1)), (e, (r.2, τ))) :=
  (on_adv (exec Γ P x0) ((stdSrc gen pub D mk n).par (oracle uY)) e (s, τ) _ f).trans
    (padv_l (stdSrc gen pub D mk n) (oracle uY) s τ q _)
theorem r_hash (x) : (rStep gen pub D mk n uY Γ P x0 (e, (s, τ)) (.inr (.inr (.inr x)))).E f =
    (lazy uY τ x).E fun r => f (.inr (.inr (.inr r.1)), (e, (s, r.2))) :=
  (on_adv (exec Γ P x0) ((stdSrc gen pub D mk n).par (oracle uY)) e (s, τ) _ f).trans
    (padv_r (stdSrc gen pub D mk n) (oracle uY) s τ x _)
end real

section ideal
variable (F : Alg X Pb In Out HX HY) (P : Pol Pt) (once : Bool) (uY : List HY)
noncomputable def fAdv : Step (X × Table HX HY × List (Appr Pt In) × List Pt) (FA Pt In HX) (FC Pt Pb In Out HY) :=
  (F.res P once uY).adv
variable (k : X) (τ : Table HX HY) (l : List (Appr Pt In)) (gv : List Pt)
theorem E_liftH (U : Prog HX HY α) (G) : ((liftH U).run (fAdv F P once uY) (k, τ, l, gv)).E G =
    (U.run (lazy uY) τ).E fun r => G (r.1, (k, r.2, l, gv)) := by
  induction U generalizing τ with
  | ret x => simp only [liftH, Prog.run, E_pure]
  | ask x c ih =>
    simp only [liftH, Prog.run, E_bind]
    exact (E_map (fun r : HY × Table HX HY => ((.y r.1 : FC Pt Pb In Out HY), (k, r.2, l, gv))) (lazy uY τ x) _).trans
      (E_congr _ fun r => ih r.1 r.2)
  | coin d c ih => simp only [liftH, Prog.run, E_bind]; exact E_congr _ fun b => ih b τ
theorem E_getPub (c : Pb → FP Pt Pb In Out HX HY α) (G) : ((getPub c).run (fAdv F P once uY) (k, τ, l, gv)).E G =
    ((c (F.pub k)).run (fAdv F P once uY) (k, τ, l, gv)).E G := by
  simp only [getPub, Prog.run, E_bind]; exact E_pure ((.pub (F.pub k) : FC Pt Pb In Out HY), (k, τ, l, gv)) _
theorem E_appr (c : FC Pt Pb In Out HY → FP Pt Pb In Out HX HY α) (G) :
    ((Prog.ask .appr c).run (fAdv F P once uY) (k, τ, l, gv)).E G = ((c (.appr l)).run (fAdv F P once uY) (k, τ, l, gv)).E G := by
  simp only [Prog.run, E_bind]; exact E_pure ((.appr l : FC Pt Pb In Out HY), (k, τ, l, gv)) _
theorem E_give (i : Pt) (c : FC Pt Pb In Out HY → FP Pt Pb In Out HX HY α) (G) :
    ((Prog.ask (.give i) c).run (fAdv F P once uY) (k, τ, l, gv)).E G =
      ((c .unit).run (fAdv F P once uY) (k, τ, l, i :: gv)).E G := by
  simp only [Prog.run, E_bind]; exact E_pure ((.unit : FC Pt Pb In Out HY), (k, τ, l, i :: gv)) _
theorem E_eval {m : In} (h : P.Signed once l m) (c : FC Pt Pb In Out HY → FP Pt Pb In Out HX HY α) (G) :
    ((Prog.ask (.eval m) c).run (fAdv F P once uY) (k, τ, l, gv)).E G =
      ((F.eval k m).run (lazy uY) τ).E fun r => ((c (.out r.1)).run (fAdv F P once uY) (k, r.2, l, gv)).E G := by
  refine (E_ask _ _ _ _ _).trans ?_
  show (if P.Signed once l m then ((F.eval k m).run (lazy uY) τ).map
    (fun r => ((.out r.1 : FC Pt Pb In Out HY), (k, r.2, l, gv))) else .zero).E _ = _
  rw [if_pos h, E_map]
end ideal

section sim
variable (Γ : Prg Pt Pb In Sl X O HX HY) (F : Alg X Pb In Out HX HY) (P : Pol Pt) (mk : List Pt → Pb) (idx : Sl → Option Nat)
  (n : Nat) (sim : Sl → List Pb → In → Out → Prog HX HY (List O)) (uY : List HY)
noncomputable def iStep : Step (IS Pt In Sl X O HX HY) (Qu Pt In Sl HX) (Ans Pt Pb In O HY) :=
  ((simStd Γ P mk idx n sim).on (F.res P Γ.once uY)).sys.step
variable (s : MSt Pt In Sl O) (z : X × Table HX HY × List (Appr Pt In) × List Pt)
  (f : Ans Pt Pb In O HY × IS Pt In Sl X O HX HY → Rat)
theorem i_hon (q) : (iStep Γ F P mk idx n sim uY (s, z) (.inl q)).E f =
    ((F.res P Γ.once uY).hon z q).E fun r => f (.inl r.1, (s, r.2)) :=
  sim_hon (simStd Γ P mk idx n sim) (F.res P Γ.once uY) s z q f
theorem i_net (q) : (iStep Γ F P mk idx n sim uY (s, z) (.inr (.inl q))).E f =
    ((simE Γ P mk idx sim s q).run (fAdv F P Γ.once uY) z).E fun r => f (.inr (.inl r.1.1), (r.1.2, r.2)) :=
  (sim_adv (simStd Γ P mk idx n sim) (F.res P Γ.once uY) s z _ f).trans (E_run_map (fAdv F P Γ.once uY) _ _ _ _)
theorem i_src (q) : (iStep Γ F P mk idx n sim uY (s, z) (.inr (.inr (.inl q)))).E f =
    ((simS n s q).run (fAdv F P Γ.once uY) z).E fun r => f (.inr (.inr (.inl r.1.1)), (r.1.2, r.2)) :=
  (sim_adv (simStd Γ P mk idx n sim) (F.res P Γ.once uY) s z _ f).trans (E_run_map (fAdv F P Γ.once uY) _ _ _ _)
theorem i_hash (x) : (iStep Γ F P mk idx n sim uY (s, z) (.inr (.inr (.inr x)))).E f =
    (lazy uY z.2.1 x).E fun r => f (.inr (.inr (.inr r.1)), (s, (z.1, r.2, z.2.2))) :=
  (sim_adv (simStd Γ P mk idx n sim) (F.res P Γ.once uY) s z _ f).trans ((E_run_map (fAdv F P Γ.once uY) _ _ _ _).trans
    ((E_liftH F P Γ.once uY z.1 z.2.1 z.2.2.1 z.2.2.2 _ _).trans (E_call _ _ _ _)))
end sim

end Frm.Std
