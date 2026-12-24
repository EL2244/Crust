import Frm.KeyReshBadA
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Lean.Grind
variable {Pt Pb L X O A C K : Type} [CommRing K] [Mod K X] [Mod K O]
attribute [local irreducible] Dist.bind

variable (e : Code K X O) (D : Dist X) (p : Pb) (cor nw : Pt → Bool) (Q : List Pt → Prop) (S : Src Pt Pb X A C)
/-- The resharing over F_open on S beside a mask with the distribution D. -/
noncomputable abbrev resh (L : Type) := withResh (L := L) e cor nw Q ((box (linBox K cor Q)).on ((masked D p).on S))
abbrev ReSt (Pt Pb L X O σ : Type) := (Pt → Option (Pb × X)) × LoSt Pt Pb L X O σ
noncomputable def reA : Step (ReSt Pt Pb L X O S.σ) (OutA Pt Pb L X O A) (OutC Pt Pb L X O C) := (resh e D p cor nw Q S L).adv
noncomputable def reH : Step (ReSt Pt Pb L X O S.σ) (BH Pt L X O) (BB Pb O) := (resh e D p cor nw Q S L).hon
noncomputable def reS : Step (ReSt Pt Pb L X O S.σ) (BH Pt L X O ⊕ OutA Pt Pb L X O A) (BB Pb O ⊕ OutC Pt Pb L X O C) :=
  (resh e D p cor nw Q S L).sys.step
theorem reS_l (s q F) : (reS (L := L) e D p cor nw Q S s (.inl q)).E F = (reH e D p cor nw Q S s q).E fun r => F (.inl r.1, r.2) := E_map _ _ _
theorem reS_r (s q F) : (reS (L := L) e D p cor nw Q S s (.inr q)).E F = (reA e D p cor nw Q S s q).E fun r => F (.inr r.1, r.2) := E_map _ _ _
theorem reS_inR {α : Type} (P : Prog _ _ α) (s F) : ((inR P).run (reS (L := L) e D p cor nw Q S) s).E F = (P.run (reA e D p cor nw Q S) s).E F :=
  run_inR (resh e D p cor nw Q S L) P s F
theorem re_out {α : Type} (T : Prog _ _ α) (g) : (T.out (resh e D p cor nw Q S L).sys).E g = S.init.E fun s =>
    (T.run (reS e D p cor nw Q S) (fun _ => none, ((⟨fun _ => none, [], []⟩, ((none, []), s)), []))).E fun r => g r.1 :=
  (E_out _ _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_map2 _ _ _ _).trans (E_congr _ fun _ =>
      (E_map _ _ _).trans (E_pure _ _)))))
variable (ps : Pt → Option (Pb × X)) (b : BSt Pt Pb (RL Pt L X O) X O) (m : Mk Pt X) (s : S.σ) (tg : List (Pt × Tg Pt Pb X))
theorem re_src (a F) : (reA e D p cor nw Q S (ps, ((b, (m, s)), tg)) (.inr (.inl (.inr (.inr a))))).E F =
    (S.adv s a).E fun r => F (.inr (.inl (.inr (.inr r.1))), (ps, ((b, (m, r.2)), tg))) := (E_map2 _ _ _ _).trans (E_map2 _ _ _ _)
theorem re_mask (i F) : (reA e D p cor nw Q S (ps, ((b, (m, s)), tg)) (.inr (.inl (.inr (.inl i))))).E F =
    F (.inr (.inl (.inr (.inl ()))), (ps, ((b, ((m.1, i :: m.2), s)), tg))) :=
  (E_map2 _ _ _ _).trans ((E_map2 _ _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _)))
theorem re_log (F) : (reA e D p cor nw Q S (ps, ((b, (m, s)), tg)) (.inr (.inl (.inl .log)))).E F =
    F (.inr (.inl (.inl (.log b.log))), (ps, ((b, (m, s)), tg))) :=
  (E_map2 _ _ _ _).trans ((E_map _ _ _).trans (box_log (linBox K cor Q) (loH D p S) b _ _))
theorem re_allow {i r} (c : b.Asked i r ∧ ∀ j ∈ r.W, cor j = false → b.Asked j r) (F) :
    (reA e D p cor nw Q S (ps, ((b, (m, s)), tg)) (.inr (.inl (.inl (.allow i r))))).E F =
      F (.inr (.inl (.inl (.bit true))), (ps, ((⟨b.c, b.log, (i, r) :: b.allowed⟩, (m, s)), tg))) :=
  (E_map2 _ _ _ _).trans ((E_map _ _ _).trans ((box_allow (linBox K cor Q) (loH D p S) b _ i r _).trans (if_pos c)))
theorem re_act {i} (h : cor i = false) (a x F) : (reA (L := L) e D p cor nw Q S (ps, x) (.inl (i, a))).E F =
    ((step e nw Q i (ps i) a).run (loS K D p cor Q S) x).E fun r => F (.inl r.1.1, (put ps i r.1.2, r.2)) :=
  (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ((show _ = _ by simp only [reshare]; rw [if_neg (by simp [h])]).trans (E_run_map _ _ _ _ _)))
theorem re_hon (q x F) : (reH (L := L) e D p cor nw Q S (ps, (x, tg)) q).E F =
    ((above K cor nw Q (ps (who q)) q).run (boxH (linBox K cor Q) (loH D p S)) x).E fun r => F (r.1, (ps, (r.2, tg))) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (lo_inL D p cor Q S _ _ _ _))
variable {nw} {i : Pt} (o : nw i = false) (x : BSt Pt Pb (RL Pt L X O) X O × (Mk Pt X × S.σ))
include o
theorem re_opn {r : Req Pt L X O} (c : cor i = false ∧ i ∈ r.W ∧ Q r.W ∧ Lin K r.G r.fn) (F) :
    (reS e D p cor nw Q S (ps, (x, tg)) (.inl (.opn i r))).E F =
      (boxH (linBox K cor Q) (loH D p S) x (.opn i (tr false r))).E fun y => F (.inl y.1, (ps, (y.2, tg))) := by
  have u : above K cor nw Q (ps i) (.opn i r) = (call (.opn i (tr (nw i) r)) : LP Pt Pb L X O _) :=
    (if_pos c).trans (if_neg (by simp [o]))
  rw [reS_l, re_hon, who, u, o, E_call]
theorem re_info (g F) : (reS e D p cor nw Q S (ps, (x, tg)) (.inl (.info i g))).E F =
    (boxH (linBox K cor Q) (loH D p S) x (.info i (g + 1))).E fun y => F (.inl y.1, (ps, (y.2, tg))) := by
  have u : above (L := L) (O := O) K cor nw Q (ps i) (.info i g) = call (.info i (up (nw i) g)) := if_neg (by simp [o])
  rw [reS_l, re_hon, who, u, o, E_call]; rfl
theorem re_get {r : Req Pt L X O} (h : (i, tr false r) ∈ b.allowed) (z F) : (reS e D p cor nw Q S (ps, ((b, z), tg)) (.inl (.get i r))).E F =
    F (.inl (.val (some (r.fn fun g => b.c.val 0 (g + 1)))), (ps, ((b, z), tg))) := by
  rw [reS_l, re_hon]; simp only [above, who]
  rw [E_run_map, E_call, box_get, o, if_pos h]
  simp [shiftBy, add_zero K, tr, up, linBox]
theorem re_deal (h : cor i = false) (W F) : (reA (L := L) e D p cor nw Q S (ps, (x, tg)) (.inl (i, .deal W))).E F =
    (boxH (linBox K cor Q) (loH D p S) x (.opn i (rq e W))).E fun y =>
      F (.inl (match y.1 with | .bit b => b | _ => false), (put ps i (ps i), (y.2, tg))) := by
  rw [re_act _ _ _ _ _ _ _ _ h]; simp only [step]
  rw [if_neg (by simp [o]), E_run_map, lo_inL, E_call]; rfl
omit o in
theorem re_refused {r : Req Pt L X O} (c : ¬ cor i = false) (F) :
    (reS e D p cor nw Q S (ps, (x, tg)) (.inl (.opn i r))).E F = F (.inl (.bit false), (ps, (x, tg))) := by
  have u : above K cor nw Q (ps i) (.opn i r) = (.ret (.bit false) : LP Pt Pb L X O _) := if_neg fun z => c z.1
  rw [reS_l, re_hon, who, u, E_ret]
end Frm.Key
