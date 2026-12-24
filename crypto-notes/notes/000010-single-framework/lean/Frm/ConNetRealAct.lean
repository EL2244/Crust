import Frm.ConNetRealInv
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
variable {K X Y V In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
  (early : Bool) (P : Pol Pt) (Z : Shr Pt K) (f : V → Y) (uY : List HY)

noncomputable def actV (u : LR Pt In X Y HX HY) (a : Pt → X) (x : X) (i : Pt) (q : NA Pt In Y)
    (F : NC X Y × NS Pt In X Y HX HY → Rat) (n : CLab Pt In → X) : Rat :=
  ((signer S early Z.lam P.ok i (S.φ x) (a i + smul (Z.μ i) x) (fillP u.appr u.F.st n i).1 (fillP u.appr u.F.st n i).2 q).run
    (lowH P f uY) (fillC S u.F.cs n, (u.F.log, u.τ))).E fun r =>
      F (r.1.1, (put (fillP u.appr u.F.st n) i ((fillP u.appr u.F.st n i).1, r.1.2), ((u.key, u.given), r.2)))
theorem fillP_st (ap : List (Appr Pt In)) (st) (n : CLab Pt In → X) (i s) : (fillP ap st n i).2 s = (st s i).lift (n (i, s)) := rfl
theorem lift_idle {g : Rnd Pt Unit} {k : X} : g.lift k = .idle ↔ g = .idle := by cases g <;> simp [Rnd.lift]

variable {u : LR Pt In X Y HX HY} {l fx} (h : NInv u l fx) (a : Pt → X) (x : X) (i : Pt)
  (F : NC X Y × NS Pt In X Y HX HY → Rat) (F' : NC X Y × LR Pt In X Y HX HY → Rat)
  (hf : ∀ o u' l' fx', NInv u' l' fx' → (mixN S fx' l').E (fun n => F (o, fillN S u' n)) ≤ F' (o, u'))
include h hf
theorem act_no {q} (e : ∀ n, actV S early P Z f uY u a x i q F n = ((Prog.ret (NC.no, (fillP u.appr u.F.st n i).2)).run
    (lowH P f uY) (fillC S u.F.cs n, (u.F.log, u.τ))).E fun r =>
      F (r.1.1, (put (fillP u.appr u.F.st n) i ((fillP u.appr u.F.st n i).1, r.1.2), ((u.key, u.given), r.2)))) :
    (mixN S fx l).E (actV S early P Z f uY u a x i q F) ≤ (Dist.pure (.no, u)).E F' :=
  le2 (E_congr _ fun n => by rw [e, E_ret, fillP_same]; rfl) (E_pure _ _) (hf .no u l fx h)

theorem rnd_begin (s) : (mixN S fx l).E (actV S early P Z f uY u a x i (.begin s) F) ≤
    (lateAct S early P Z uY u a x i (.begin s)).E F' := by
  simp only [lateAct]
  split
  · next c =>
    have k := h.key i s; rw [c.1] at k
    have i2 : NInv { u with F := u.F.begin i s } ((i, s) :: l) fx :=
      h.step i s _ rfl (List.nodup_cons.2 ⟨k.1, h.nd⟩) ⟨List.mem_cons_self, k.2, by simp [Front.begin]⟩
        (fun c e => by simp [e]) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ e => app_keep _ e) fun z hz b => by
          rcases List.mem_append.1 hz with e | e
          · exact List.mem_cons_of_mem _ (h.cs z e b)
          · cases List.mem_singleton.1 e; exact List.mem_cons_self
    refine le2 (Eq.trans (E_congr _ fun n => ?_) (mix_cons S k.2 _).symm) (E_pure _ _) (hf _ _ _ _ i2)
    simp only [actV, signer]
    rw [if_pos ⟨by rw [fillP_st, lift_idle]; exact c.1, c.2.1, c.2.2.1, (fillP_appr _ _ _ _ _ _).2 c.2.2.2⟩, E_coin]
    refine E_congr _ fun v => (E_run_map _ _ _ _ _).trans ((low_com P f uY _ _ _ _ _).trans ?_)
    simp only [cmH, coms]
    refine (E_pure _ _).trans ?_
    have p := fillP_put u.appr u.F.st (n := n) (n' := setAt n (i, s) v) i s (.com () u.F.cs.length) fun c e => setAt_ne _ _ e
    rw [setAt_self] at p
    have q := fillC_new S u.F.cs n (i, s) v fun z hz b e => k.1 (e ▸ h.cs z hz b)
    have ln : (fillC S u.F.cs n).length = u.F.cs.length := List.length_map _
    simp only [ln, q]
    exact congrArg (fun z => F (_, (z, _))) p
  · next c =>
    refine act_no S early P Z f uY h a x i F F' hf fun n => ?_
    simp only [actV, signer]
    rw [if_neg fun z => c ⟨lift_idle.1 z.1, z.2.1, z.2.2.1, (fillP_appr _ _ _ _ _ _).1 z.2.2.2⟩]

theorem act_list (s L) : (mixN S fx l).E (actV S early P Z f uY u a x i (.list s L) F) ≤
    (lateAct S early P Z uY u a x i (.list s L)).E F' := by
  have k := h.key i s
  cases e : u.F.st s i
  case com z hd =>
    rw [e] at k
    simp only [lateAct, e]
    have ev : ∀ n G, ((test (.labels (s.2.1.map fun j => (L j, (j, s))))).run (lowH P f uY) (fillC S u.F.cs n, (u.F.log, u.τ))).E G =
        G (decide (u.F.Labels s L), _) := fun n G => low_labels P f uY _ _ _ _ G _ (decide_eq_true_iff.trans (fillC_labels S _ n s L))
    split
    · next c =>
      have i2 : NInv { u with F := u.F.list i s L } l fx :=
        h.step i s _ rfl h.nd ⟨k.1, k.2.1, c.2 ▸ k.2.2⟩ (fun _ _ => .rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ e => e) h.cs
      refine le2 (E_congr _ fun n => ?_) (E_pure _ _) (hf _ _ _ _ i2)
      simp only [actV, signer, fillP_st, e, Rnd.lift]
      rw [E_run_bind, ev, if_pos ⟨decide_eq_true c.1, c.2⟩, E_run_map, low_send]
      exact congrArg (fun z => F (_, (z, _))) (fillP_put u.appr u.F.st (n := n) (n' := n) i s (.listed () L) fun _ _ => rfl)
    · next c =>
      refine act_no S early P Z f uY h a x i F F' hf fun n => ?_
      simp only [actV, signer, fillP_st, e, Rnd.lift]
      rw [E_run_bind, ev, if_neg fun z => c ⟨of_decide_eq_true z.1, z.2⟩]
  all_goals
    simp only [lateAct, e]
    exact act_no S early P Z f uY h a x i F F' hf fun n => by simp only [actV, signer, fillP_st, e, Rnd.lift]

theorem act_open (s) : (mixN S fx l).E (actV S early P Z f uY u a x i (.opn s) F) ≤
    (lateAct S early P Z uY u a x i (.opn s)).E F' := by
  have k := h.key i s
  cases e : u.F.st s i
  case listed z L =>
    rw [e] at k
    simp only [lateAct, e]
    have ev : ∀ n G, ((echo (!early) s L).run (lowH P f uY) (fillC S u.F.cs n, (u.F.log, u.τ))).E G =
        G (decide (early = false → u.F.Echoed P s L), _) := fun n G =>
      low_echo P f uY _ _ _ _ s L G _ (decide_eq_true_iff.trans (by simp [Front.Echoed]))
    split
    · next c =>
      rw [mix_draw S h.nd k.1 k.2.1, E_map]
      refine E_mono _ fun v => ?_
      have i2 : NInv { u with F := u.F.show i s L (S.φ v), kk := put u.kk s (put (u.kk s) i v) } l (put fx (i, s) (some v)) :=
        h.step i s _ rfl h.nd ⟨k.1, by simp only [put_self]⟩ (fun _ _ => .rfl) (fun _ e => put_ne _ _ e)
          (fun j s' e => by
            by_cases b : s' = s
            · subst b; simp only [put_self]; exact put_ne _ _ fun z => e (by rw [z])
            · simp only [put_ne _ _ b])
          (fun c' e j b => by
            have : L i ≠ j := fun z => by rw [← z, k.2.2] at b; cases b; exact e rfl
            simp only [Front.show, List.getElem?_modify, b, this]; simp)
          fun z hz b => by
            obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hz
            simp only [Front.show, List.getElem?_modify] at hj
            cases w : u.F.cs[j]? with
            | none => rw [w] at hj; simp at hj
            | some w' =>
              rw [w] at hj
              by_cases t : L i = j
              · simp [t] at hj; rw [← hj] at b; cases b
              · simp [t] at hj; exact h.cs z (List.mem_iff_getElem?.2 ⟨j, hj ▸ w⟩) b
      refine le2 (E_congr_supp fun n hn => ?_) rfl (hf _ _ _ _ i2)
      have nv := mix_some S hn k.1 (put_self _ _ _)
      simp only [actV, signer, fillP_st, e, Rnd.lift]
      rw [E_run_bind, ev, if_pos (decide_eq_true c), E_run_map, low_com]
      simp only [cmH, coms]
      refine (E_pure _ _).trans ?_
      simp only [fillC_open S _ n k.2.2, nv]
      have p := fillP_put u.appr u.F.st (n := n) (n' := n) i s (.shown () L) fun _ _ => rfl
      rw [nv] at p
      exact congrArg (fun z => F (_, (z, _))) p
    · next c =>
      refine act_no S early P Z f uY h a x i F F' hf fun n => ?_
      simp only [actV, signer, fillP_st, e, Rnd.lift]
      rw [E_run_bind, ev, if_neg fun z => c (of_decide_eq_true z)]
  all_goals
    simp only [lateAct, e]
    exact act_no S early P Z f uY h a x i F F' hf fun n => by simp only [actV, signer, fillP_st, e, Rnd.lift]

theorem act_resp (s B) : (mixN S fx l).E (actV S early P Z f uY u a x i (.resp s B) F) ≤
    (lateAct S early P Z uY u a x i (.resp s B)).E F' := by
  have k := h.key i s
  cases e : u.F.st s i
  case shown z L =>
    rw [e] at k
    simp only [lateAct, e]
    have ev : ∀ n G, ((echo early s L).run (lowH P f uY) (fillC S u.F.cs n, (u.F.log, u.τ))).E G =
        G (decide (early = true → u.F.Echoed P s L), _) := fun n G =>
      low_echo P f uY _ _ _ _ s L G _ decide_eq_true_iff
    have ev' : ∀ n G, ((test (.values (s.2.1.map fun j => (L j, B j)))).run (lowH P f uY) (fillC S u.F.cs n, (u.F.log, u.τ))).E G =
        G (decide (u.F.Values s L B), _) := fun n G => low_values P f uY _ _ _ _ G _ (decide_eq_true_iff.trans (fillC_values S _ n s L B))
    split
    · next c =>
      rw [E_map]
      refine le2 ((E_congr_supp fun n hn => ?_).trans (E_comm _ (lazy uY u.τ (S.enc (S.φ x) (msum K s.2.1 B) s.2.2)) _)) rfl
        (E_mono _ fun r => hf _ { u with F := u.F.to i s (.done L), τ := r.2 } l fx
          (h.step i s _ rfl h.nd trivial (fun _ _ => .rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ e => e) h.cs))
      have nv := mix_some S hn k.1 k.2
      simp only [actV, signer, fillP_st, e, Rnd.lift]
      rw [E_run_bind, ev, E_run_bind, ev', if_pos ⟨decide_eq_true c.1, decide_eq_true c.2⟩, E_run_map, low_hash, nv]
      exact E_congr _ fun r =>
        congrArg (fun z => F (_, (z, _))) (fillP_put u.appr u.F.st (n := n) (n' := n) i s (.done L) fun _ _ => rfl)
    · next c =>
      refine act_no S early P Z f uY h a x i F F' hf fun n => ?_
      simp only [actV, signer, fillP_st, e, Rnd.lift]
      rw [E_run_bind, ev, E_run_bind, ev', if_neg fun z => c ⟨of_decide_eq_true z.1, of_decide_eq_true z.2⟩]
  all_goals
    simp only [lateAct, e]
    exact act_no S early P Z f uY h a x i F F' hf fun n => by simp only [actV, signer, fillP_st, e, Rnd.lift]

theorem act_late (q) : (mixN S fx l).E (actV S early P Z f uY u a x i q F) ≤ (lateAct S early P Z uY u a x i q).E F' := by
  cases q with
  | begin s => exact rnd_begin S early P Z f uY h a x i F F' hf s
  | list s L => exact act_list S early P Z f uY h a x i F F' hf s L
  | opn s => exact act_open S early P Z f uY h a x i F F' hf s
  | resp s B => exact act_resp S early P Z f uY h a x i F F' hf s B

end Frm.Con
