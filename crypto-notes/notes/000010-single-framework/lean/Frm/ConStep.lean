import Frm.ConDef
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Lss
variable {Pt In N Im Rep Msg S Pb HX HY A X : Type} (L : LPrg Pt In N Im Rep Msg S Pb HX HY)

abbrev LoS (Pt In Rep HX HY : Type) := List (Pt × Ctx Pt In Rep) × Table HX HY
abbrev PS (Pt In N Rep : Type) := Pt → List (Appr Pt In) × LSt Pt In N Rep
abbrev DS (Pt Pb S : Type) := Option (Pb × (Pt → S)) × List Pt
noncomputable abbrev Lo (P : Pol Pt) (In Rep : Type) {HX HY : Type} (uY : List HY) :=
  (tags P.cor (Ctx Pt In Rep)).par (oracle (HX := HX) uY)
variable (P : Pol Pt) (D : Dist (Pb × (Pt → S))) (Y : Split Pt A X Pb S) (uY : List HY)
noncomputable def loH : Step (LoS Pt In Rep HX HY) (TgH Pt (Ctx Pt In Rep) ⊕ HX) (Bool ⊕ HY) := (Lo P In Rep uY).hon
noncomputable def loA : Step (LoS Pt In Rep HX HY) (TA HX) (TC Pt In Rep HY) := (Lo P In Rep uY).adv
noncomputable def midH : Step (DS Pt Pb S × LoS Pt In Rep HX HY) (Pt ⊕ (TgH Pt (Ctx Pt In Rep) ⊕ HX)) (Option (Pb × S) ⊕ (Bool ⊕ HY)) :=
  ((dealer D P.cor).par (Lo P In Rep uY)).hon
noncomputable def held (dl : DS Pt Pb S) (i : Pt) : Option (Pb × S) := if i ∈ dl.2 then dl.1.map fun k => (k.1, k.2 i) else none

theorem mid_R {α : Type} (T : Prog (TgH Pt (Ctx Pt In Rep) ⊕ HX) (Bool ⊕ HY) α) (dl : DS Pt Pb S) (lo : LoS Pt In Rep HX HY) (G) :
    ((inR T).run (midH P D uY) (dl, lo)).E G = (T.run (loH P uY) lo).E fun r => G (r.1, (dl, r.2)) :=
  E_inR (st := midH P D uY) (s1 := loH P uY) (fun l => (dl, l)) (fun _ _ _ => E_map _ _ _) T lo G
theorem mid_L (i : Pt) (dl : DS Pt Pb S) (lo : LoS Pt In Rep HX HY) (G) :
    ((inL (call i)).run (midH P D uY) (dl, lo)).E G = G (held dl i, (dl, lo)) :=
  (E_inL (st := midH P D uY) (s1 := (dealer D P.cor).hon) (fun d => (d, lo)) (fun _ _ _ => E_map _ _ _) (call i) dl G).trans
    ((E_call _ _ _ _).trans (E_pure _ _))

section real
variable (s : PS Pt In N Rep) (dl : DS Pt Pb S) (lo : LoS Pt In Rep HX HY)
theorem r_hash (x : HX) (F) : ((real L P D uY).hon (s, (dl, lo)) (.hash x)).E F =
    ((inR (call x)).run (loH P uY) lo).E fun r => F (.y r.1, (s, (dl, r.2))) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (mid_R P D uY _ dl lo _))
theorem r_appr (a) (F) : ((real L P D uY).hon (s, (dl, lo)) (.approve a)).E F =
    F (.unit, (put s a.1 (a :: (s a.1).1, (s a.1).2), (dl, lo))) := (E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _)
theorem r_key (i) (F) : ((real L P D uY).hon (s, (dl, lo)) (.key i)).E F = F (.key ((held dl i).map (·.1)), (s, (dl, lo))) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (mid_L P D uY i dl lo _))
theorem r_net (i x) (F) : ((real L P D uY).adv (s, (dl, lo)) (.inl (i, x))).E F =
    (((parties L P).net s (i, x)).run (midH P D uY) (dl, lo)).E fun r => F (.inl r.1.1, (r.1.2, r.2)) :=
  (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem r_no (i x) (F) (h : P.cor i = true ∨ held dl i = none) :
    ((real L P D uY).adv (s, (dl, lo)) (.inl (i, x))).E F = F (.inl .no, (s, (dl, lo))) := by
  refine (r_net L P D uY s dl lo i x F).trans ?_
  by_cases c : P.cor i = true
  · exact (congrArg (fun T => (Prog.run (midH P D uY) T (dl, lo)).E _) (if_pos c)).trans (E_ret _ _ _ _)
  · refine (congrArg (fun T => (Prog.run (midH P D uY) T (dl, lo)).E _) (if_neg c)).trans ?_
    refine (E_run_bind _ _ _ _ _).trans ((mid_L P D uY i dl lo _).trans ?_)
    rw [h.resolve_left c]; exact E_ret _ _ _ _
theorem r_act (i x k) (F) (c : ¬ P.cor i = true) (h : held dl i = some k) :
    ((real L P D uY).adv (s, (dl, lo)) (.inl (i, x))).E F = ((act L P.ok i k (s i).1 (s i).2 x).run (loH P uY) lo).E fun r =>
      F (.inl r.1.1, (put s i ((s i).1, r.1.2), (dl, r.2))) := by
  refine (r_net L P D uY s dl lo i x F).trans ?_
  refine (congrArg (fun T => (Prog.run (midH P D uY) T (dl, lo)).E _) (if_neg c)).trans ?_
  refine (E_run_bind _ _ _ _ _).trans ((mid_L P D uY i dl lo _).trans ?_)
  rw [h]; exact (E_run_map _ _ _ _ _).trans (mid_R P D uY _ dl lo _)
theorem r_deal (d) (F) : ((real L P D uY).adv (s, (dl, lo)) (.inr (.inl d))).E F =
    ((dealer D P.cor).adv dl d).E fun r => F (.inr (.inl r.1), (s, (r.2, lo))) :=
  (E_map _ _ _).trans (E_map (fun r => (Sum.inl r.1, (r.2, lo))) ((dealer D P.cor).adv dl d) _)
theorem r_low (z) (F) : ((real L P D uY).adv (s, (dl, lo)) (.inr (.inr z))).E F =
    (loA P uY lo z).E fun r => F (.inr (.inr r.1), (s, (dl, r.2))) :=
  (E_map _ _ _).trans (E_map (fun r : TC Pt In Rep HY × LoS Pt In Rep HX HY => ((Sum.inr r.1 : Option (Pb ⊕ S) ⊕ _), (dl, r.2)))
    (loA P uY lo z) fun x => F (Sum.inr x.1, (s, x.2)))
end real

section machine
variable (c : CSt Pt In N Rep A X) (lo : LoS Pt In Rep HX HY)
noncomputable def mA : Step (CSt Pt In N Rep A X × LoS Pt In Rep HX HY) (CA Pt In Rep A ⊕ TA HX) (CC Pt In Im Msg Pb ⊕ TC Pt In Rep HY) :=
  (execC L P Y uY).adv
noncomputable def mH : Step (CSt Pt In N Rep A X × LoS Pt In Rep HX HY) (SH Pt In HX) (SB Pb HY) := (execC L P Y uY).hon
noncomputable def mNet (q : CA Pt In Rep A) : TP Pt In Rep HX HY (CC Pt In Im Msg Pb × CSt Pt In N Rep A X) := (machine L P Y).net c q
theorem m_call (q : CA Pt In Rep A) (G) : ((inL (call q)).run (mA L P Y uY) (c, lo)).E G =
    ((mNet L P Y c q).run (loH P uY) lo).E fun r => G (r.1.1, (r.1.2, r.2)) :=
  (E_inL (st := mA L P Y uY) (s1 := wrap (machine L P Y).net (loH P uY)) id (fun _ _ _ => E_map _ _ _) (call q) (c, lo) G).trans
    ((E_call _ _ _ _).trans (E_wrap _ _ _ _ _ _))
theorem m_low (z : TA HX) (G) : ((inR (call z)).run (mA L P Y uY) (c, lo)).E G = (loA P uY lo z).E fun r => G (r.1, (c, r.2)) :=
  (E_inR (st := mA L P Y uY) (s1 := loA P uY) (fun l => (c, l)) (fun _ _ _ => E_map _ _ _) (call z) lo G).trans (E_call _ _ _ _)
theorem m_hash (x : HX) (F) : (mH L P Y uY (c, lo) (.hash x)).E F = ((inR (call x)).run (loH P uY) lo).E fun r => F (.y r.1, (c, r.2)) :=
  (E_wrap _ _ _ _ _ _).trans (E_run_map _ _ _ _ _)
theorem m_appr (a) (F) : (mH L P Y uY (c, lo) (.approve a)).E F = F (.unit, ({ c with appr := a :: c.appr }, lo)) :=
  (E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _)
theorem m_key (i) (F) : (mH L P Y uY (c, lo) (.key i)).E F =
    F (.key (if i ∈ c.given then c.key.map fun k => Y.pub k.1 k.2 else none), (c, lo)) := (E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _)
theorem n_no (i x) (h : P.cor i = true ∨ i ∉ c.given ∨ c.key = none) : mNet L P Y c (.act i x) = .ret (.out .no, c) := by
  obtain ⟨k, g, a, st⟩ := c
  cases k with
  | none => rfl
  | some k => exact if_neg fun e => by rcases h with h | h | h <;> simp_all
theorem n_act (i x k) (h : P.cor i = false) (g : i ∈ c.given) (e : c.key = some k) : mNet L P Y c (.act i x) =
    (act L P.ok i (Y.pub k.1 k.2, Y.sh k.1 k.2 i) c.appr (c.st i) x).map fun r => (.out r.1, { c with st := put c.st i r.2 }) := by
  obtain ⟨k', gv, a, st⟩ := c
  cases e; exact if_pos ⟨h, g⟩
end machine

theorem act_congr (ok : List Pt → Prop) (i : Pt) (k : Pb × S) {l l' : List (Appr Pt In)}
    (h : ∀ W m, Approved l i W m ↔ Approved l' i W m) (s x) : act L ok i k l s x = act L ok i k l' s x := by
  cases x with
  | begin a W m r => simp only [act, h]
  | _ => rfl
theorem appr_cons (a : Appr Pt In) (l : List (Appr Pt In)) (i W m) :
    Approved (a :: l) i W m ↔ (a = (i, m, none) ∨ a = (i, m, some W)) ∨ Approved l i W m := by
  simp only [Approved, List.mem_cons]; grind

end Frm.Con
