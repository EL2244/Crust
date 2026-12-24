import Frm.PreInv
namespace Frm.Pre
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb Pp In X O Out HX HY α : Type} {uY : List HY}
  {Γ : Prg Pt Pb In Nat X O HX HY} {F : Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {P : Pol Pt} {n : Nat} {x0 : X}
  {sim : Nat → List Pb → In → Out → Prog HX HY (List O)}

noncomputable def ga (F : Two X Pb Pp In Out HX HY) (P : Pol Pt) (uY : List HY) :
    Step (GSt Pt Pp In X HX HY) (QA Pt In HX) (QC Pt Pb Pp In Out HY) := (preRes F P uY).adv
noncomputable def lh (F : Two X Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb) (n : Nat) (uY : List HY) :
    Step (PSt Pt Pp X × Table HX HY) ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) := ((preSrc F mk n).par (oracle uY)).hon
section
variable (u : GSt Pt Pp In X HX HY)
theorem ga_hash (x) : ga F P uY u (.hash x) = (lazy uY u.τ x).map fun r => (.y r.1, { u with τ := r.2 }) := rfl
theorem ga_give (i) : ga F P uY u (.give i) = .pure (.unit, { u with given := i :: u.given }) := rfl
theorem ga_pre (j) (h : u.slot j = none) :
    ga F P uY u (.pre j) = (F.pre (F.leaf j u.k)).map fun z => (.part z.1, { u with slot := put u.slot j (some z) }) := if_pos h
theorem ga_fin (j m z) (h : u.slot j = some z) (h' : j ∉ u.used ∧ P.Signed true u.appr m) : ga F P uY u (.fin j m) =
    ((F.fin u.k z.1 z.2 m).run (lazy uY) u.τ).map fun r => (.out r.1, { u with τ := r.2, used := j :: u.used }) := by
  show (match u.slot j with | some z => _ | none => _) = _
  rw [h]; exact if_pos h'
theorem E_liftH (p : Prog HX HY α) (G) :
    ((liftH p).run (ga F P uY) u).E G = (p.run (lazy uY) u.τ).E fun r => G (r.1, { u with τ := r.2 }) := by
  induction p generalizing u with
  | ret a => exact (E_ret _ _ _ _).trans (E_ret _ _ _ fun r => G (r.1, { u with τ := r.2 })).symm
  | ask x k ih =>
    rw [liftH, E_ask, ga_hash, E_map, E_ask]
    exact E_congr _ fun r => ih r.1 _
  | coin c k ih =>
    exact (E_coin _ _ _ _ _).trans ((E_congr _ fun b => ih b _).trans (E_coin _ _ _ _ fun r => G (r.1, { u with τ := r.2 })).symm)
theorem E_getPub (k : Pb → FP Pt Pb Pp In Out HX HY α) (G) :
    ((getPub k).run (ga F P uY) u).E G = ((k (F.pub u.k)).run (ga F P uY) u).E G := (E_ask _ _ _ _ _).trans (E_pure _ _)
theorem E_getAppr (k : List (Appr Pt In) → FP Pt Pb Pp In Out HX HY α) (G) :
    ((getAppr k).run (ga F P uY) u).E G = ((k u.appr).run (ga F P uY) u).E G := (E_ask _ _ _ _ _).trans (E_pure _ _)
end
section
variable (s : PSt Pt Pp X) (τ : Table HX HY)
noncomputable def rd (F : Two X Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb) (s : PSt Pt Pp X) (i : Pt) : Nat → Option (Pb × X)
  | 0 => if i ∈ s.given then some (F.pub s.k, s.k) else none
  | g + 1 => if (g, i) ∈ s.handed then (s.slot g).map fun z => (mk z.1 z.2.1, z.2.2) else none
theorem E_read (c : Cache Pb X) (i : Pt) (g : Nat) (G) : ((inL (read1 c i g)).run (lh F mk n uY) (s, τ)).E G =
    G (match rd F mk s i g with | some x => ((c.keep g x g).map (·.1), c.keep g x) | none => (none, c), (s, τ)) := by
  have : lh F mk n uY (s, τ) (.inl (i, g)) = (Dist.pure (rd F mk s i g, s)).map fun r => (.inl r.1, (r.2, τ)) := by
    cases g <;> rfl
  unfold read1
  rw [inL, E_ask, this, E_map, E_pure]
  cases rd F mk s i g <;> exact E_ret _ _ _ _
theorem E_hash (p : Prog HX HY α) (G) : ((inR p).run (lh F mk n uY) (s, τ)).E G = (p.run (lazy uY) τ).E fun r => G (r.1, (s, r.2)) :=
  E_inR (st := lh F mk n uY) (s1 := lazy uY) (fun τ => (s, τ)) (fun _ _ _ => E_map _ _ _) p τ G
end

noncomputable def lHon (Γ : Prg Pt Pb In Nat X O HX HY) (F : Two X Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb) (P : Pol Pt)
    (x0 : X) (n : Nat) (uY : List HY) : Step (LS Pt Pb Pp In X O HX HY) (SH Pt In HX) (SB Pb HY) :=
  (ideal Γ P x0 uY (preSrc F mk n)).hon
noncomputable def lAdv (Γ : Prg Pt Pb In Nat X O HX HY) (F : Two X Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb) (P : Pol Pt)
    (x0 : X) (n : Nat) (uY : List HY) :
    Step (LS Pt Pb Pp In X O HX HY) (EA Pt In Nat ⊕ (SA Pt ⊕ HX)) (EC Pt Pb In O ⊕ (SC Pb Pp ⊕ HY)) :=
  (ideal Γ P x0 uY (preSrc F mk n)).adv
noncomputable def rHon (Γ : Prg Pt Pb In Nat X O HX HY) (F : Two X Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb) (P : Pol Pt)
    (n : Nat) (uY : List HY) (sim : Nat → List Pb → In → Out → Prog HX HY (List O)) :
    Step (RS Pt Pb Pp In X O HX HY) (SH Pt In HX) (SB Pb HY) := ((simPre Γ P mk n sim).on (preRes F P uY)).hon
noncomputable def rAdv (Γ : Prg Pt Pb In Nat X O HX HY) (F : Two X Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb) (P : Pol Pt)
    (n : Nat) (uY : List HY) (sim : Nat → List Pb → In → Out → Prog HX HY (List O)) :
    Step (RS Pt Pb Pp In X O HX HY) (EA Pt In Nat ⊕ (SA Pt ⊕ HX)) (EC Pt Pb In O ⊕ (SC Pb Pp ⊕ HY)) :=
  ((simPre Γ P mk n sim).on (preRes F P uY)).adv
section
variable (e : ESt Pt Pb In Nat X O) (s : PSt Pt Pp X) (τ : Table HX HY) (t : MSt Pt Pb In O) (u : GSt Pt Pp In X HX HY)
theorem l_hash (x f) : (lHon Γ F mk P x0 n uY (e, (s, τ)) (.hash x)).E f = (lazy uY τ x).E fun r => f (.y r.1, (e, (s, r.2))) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_hash _ _ _ _).trans (E_call _ _ _ _)))
theorem l_approve (a f) : (lHon Γ F mk P x0 n uY (e, (s, τ)) (.approve a)).E f = f (.unit, ({ e with appr := a :: e.appr }, (s, τ))) :=
  (E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _)
theorem l_key (i f) : (lHon Γ F mk P x0 n uY (e, (s, τ)) (.key i)).E f =
    (fun x : Option Pb × Cache Pb X => f (.key x.1, ({ e with c := x.2 }, (s, τ))))
      (match rd F mk s i 0 with | some x => ((e.c.keep 0 x 0).map (·.1), e.c.keep 0 x) | none => (none, e.c)) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_read _ _ _ _ _ _))
theorem r_hash (x f) : (rHon Γ F mk P n uY sim (t, u) (.hash x)).E f = (lazy uY u.τ x).E fun r => f (.y r.1, (t, { u with τ := r.2 })) :=
  (E_map _ _ _).trans (E_map (fun r : HY × Table HX HY => ((.y r.1 : SB Pb HY), ({ u with τ := r.2 } : GSt Pt Pp In X HX HY))) (lazy uY u.τ x)
    fun x => f (x.1, (t, x.2)))
theorem r_approve (a f) : (rHon Γ F mk P n uY sim (t, u) (.approve a)).E f = f (.unit, (t, { u with appr := a :: u.appr })) :=
  (E_map _ _ _).trans (E_pure _ _)
theorem r_key (i f) : (rHon Γ F mk P n uY sim (t, u) (.key i)).E f = f (.key (if i ∈ u.given then some (F.pub u.k) else none), (t, u)) :=
  (E_map _ _ _).trans (E_pure _ _)
theorem l_src (q f) : (lAdv Γ F mk P x0 n uY (e, (s, τ)) (.inr (.inl q))).E f =
    ((preSrc F mk n).adv s q).E fun r => f (.inr (.inl r.1), (e, (r.2, τ))) :=
  (E_map _ _ _).trans (E_map (fun r : SC Pb Pp × PSt Pt Pp X => ((.inl r.1 : SC Pb Pp ⊕ HY), (r.2, τ))) ((preSrc F mk n).adv s q) _)
theorem l_orc (x f) : (lAdv Γ F mk P x0 n uY (e, (s, τ)) (.inr (.inr x))).E f =
    (lazy uY τ x).E fun r => f (.inr (.inr r.1), (e, (s, r.2))) :=
  (E_map _ _ _).trans (E_map (fun r : HY × Table HX HY => ((.inr r.1 : SC Pb Pp ⊕ HY), (s, r.2))) (lazy uY τ x) _)
theorem l_net (q f) : (lAdv Γ F mk P x0 n uY (e, (s, τ)) (.inl q)).E f =
    (((exec Γ P x0).net e q).run (lh F mk n uY) (s, τ)).E fun r => f (.inl r.1.1, (r.1.2, r.2)) :=
  (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem r_src (q f) : (rAdv Γ F mk P n uY sim (t, u) (.inr (.inl q))).E f =
    ((simS mk n t q).run (ga F P uY) u).E fun r => f (.inr (.inl r.1.1), (r.1.2, r.2)) :=
  (E_wrap _ _ _ _ _ _).trans (E_run_map _ _ _ _ _)
theorem r_orc (x f) : (rAdv Γ F mk P n uY sim (t, u) (.inr (.inr x))).E f =
    (lazy uY u.τ x).E fun r => f (.inr (.inr r.1), (t, { u with τ := r.2 })) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_liftH _ _ _).trans (E_call _ _ _ _)))
theorem r_net (q f) : (rAdv Γ F mk P n uY sim (t, u) (.inl q)).E f =
    ((simE Γ P sim t q).run (ga F P uY) u).E fun r => f (.inl r.1.1, (r.1.2, r.2)) :=
  (E_wrap _ _ _ _ _ _).trans (E_run_map _ _ _ _ _)
end
theorem avg {β : Type} {c : Rat} (hc : 0 ≤ c) (D : Dist β) (a b : β → Rat) (z : ∀ x, D.Supp x → a x ≤ b x + c) :
    D.E a ≤ D.E b + c := by
  refine Rat.le_trans (E_mono_supp z) ?_
  rw [E_add]
  have := D.E_le_const (f := fun _ => c) hc fun _ _ => Rat.le_refl
  grind

end Frm.Pre
