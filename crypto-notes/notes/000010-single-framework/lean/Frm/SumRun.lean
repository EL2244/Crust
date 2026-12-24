import Frm.SumLook
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C α : Type} (S : Src Pt Pb X A C) (uY : List HY) (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind)
  (P : Pol Pt) (B : BoxPar Pt X O) (Q' : GReq Pt (Lab Sl In) X O → Prop)
abbrev RA (Pt In Sl X O HX A : Type) := (Pt × Act Sl In O) ⊕ (((BN Pt (Lab Sl In) X O ⊕ GN Pt (Lab Sl In) X O) ⊕ A) ⊕ HX)
abbrev RC (Pt In Sl X O HY C : Type) := Unit ⊕ (((BD Pt (Lab Sl In) X O ⊕ GD Pt (Lab Sl In) X O) ⊕ C) ⊕ HY)
abbrev RT (Pt Pb In Sl X O HX HY σ : Type) := (Pt → PS Pt Pb In Sl X O) × RS Pt Pb In Sl X O HX HY σ
noncomputable def reI : Dist (RT Pt Pb In Sl X O HX HY S.σ) := (schemeS Γ kind P uY ((gbox B Q').on S)).init
noncomputable def reH : Step (RT Pt Pb In Sl X O HX HY S.σ) (SH Pt In HX) (SB Pb HY) := (schemeS Γ kind P uY ((gbox B Q').on S)).hon
noncomputable def reA : Step (RT Pt Pb In Sl X O HX HY S.σ) (RA Pt In Sl X O HX A) (RC Pt In Sl X O HY C) :=
  (schemeS Γ kind P uY ((gbox B Q').on S)).adv
theorem real_eq : schemeS Γ kind P uY ((gbox B Q').on S) = ⟨_, reI S uY Γ kind P B Q', reH S uY Γ kind P B Q', reA S uY Γ kind P B Q'⟩ := rfl
noncomputable def smS : SSt Pt Pb In Sl X O → RA Pt In Sl X O HX A → TP Pt Pb In Sl O HX HY A C (RC Pt In Sl X O HY C × SSt Pt Pb In Sl X O) :=
  (simS Γ kind P B Q' A C).step
theorem simS_eq : (simS Γ kind P B Q' A C).on (steered Γ kind none P B.x0 uY S) =
    ⟨SSt Pt Pb In Sl X O × TS Pt Pb In Sl X O HX HY S.σ, (texI S uY Γ kind none P B.x0).map fun z => ({}, z),
     fun s q => (texH S uY Γ kind none P B.x0 s.2 q).map fun r => (r.1, (s.1, r.2)),
     wrap (smS Γ kind P B Q') (texA S uY Γ kind none P B.x0)⟩ := rfl
variable (ps : Pt → PS Pt Pb In Sl X O) (c : Cache Pb X) (log : GLog Pt In Sl X O) (s : S.σ) (τ : Table HX HY)
theorem E_reI (G) : (reI S uY Γ kind P B Q').E G = (lowI S uY).E fun z => G (fun _ => {}, ((bx (fun _ => none) [], z.1), z.2)) := by
  show ((((S.init.map fun s => (bx (fun _ => none) [], s)).bind fun s => (Dist.pure ([] : Table HX HY)).map fun s₂ => (s, s₂)).map
    fun s => (fun _ => {}, s)).E G) = (S.init.bind fun s => (Dist.pure ([] : Table HX HY)).map fun s₂ => (s, s₂)).E _
  simp only [E_bind, E_map, E_pure]
theorem reH_hash (z x G) : (reH S uY Γ kind P B Q' (ps, (z, τ)) (.hash x)).E G = (lazy uY τ x).E fun r => G (.y r.1, (ps, (z, r.2))) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((rH_hash S uY B Q' ..).trans (E_call _ _ _ _)))
theorem reH_appr (z x G) : (reH S uY Γ kind P B Q' (ps, z) (.approve x)).E G =
    G (.unit, (put ps x.1 { ps x.1 with appr := x :: (ps x.1).appr }, z)) := (E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _)
theorem reH_key (i G) : (reH S uY Γ kind P B Q' (ps, ((bx c log, s), τ)) (.key i)).E G = (S.hon s (i, 0)).E fun r =>
    G (.key (after c 0 r.1).1, (ps, ((bx (after c 0 r.1).2 log, r.2), τ))) :=
  (E_wrap _ _ _ _ _ _).trans ((E_ask _ _ _ _ _).trans ((rH_box S uY B Q' ..).trans ((gH_info ..).trans (E_congr _ fun _ => E_ret _ _ _ _))))
theorem reA_act (z i x G) : (reA S uY Γ kind P B Q' (ps, z) (.inl (i, x))).E G = if P.cor i then G (.inl (), (ps, z)) else
    ((party Γ kind P.ok i (ps i) x).run (rH S uY B Q') z).E fun r => G (.inl (), (put ps i r.1, r.2)) := by
  refine (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ?_)
  simp only [runS]; split
  · exact E_ret _ _ _ _
  · exact E_run_map _ _ _ _ _
noncomputable def gA : Step (GS Pt Pb In Sl X O × S.σ) ((BN Pt (Lab Sl In) X O ⊕ GN Pt (Lab Sl In) X O) ⊕ A)
    ((BD Pt (Lab Sl In) X O ⊕ GD Pt (Lab Sl In) X O) ⊕ C) := ((gbox B Q').on S).adv
noncomputable def gN : GS Pt Pb In Sl X O → BN Pt (Lab Sl In) X O ⊕ GN Pt (Lab Sl In) X O →
    SP Pt Pb X ((BD Pt (Lab Sl In) X O ⊕ GD Pt (Lab Sl In) X O) × GS Pt Pb In Sl X O) := (gbox B Q').net
noncomputable def rA : Step (RS Pt Pb In Sl X O HX HY S.σ) (((BN Pt (Lab Sl In) X O ⊕ GN Pt (Lab Sl In) X O) ⊕ A) ⊕ HX)
    (((BD Pt (Lab Sl In) X O ⊕ GD Pt (Lab Sl In) X O) ⊕ C) ⊕ HY) := (((gbox B Q').on S).par (oracle uY)).adv
theorem reA_low (z q G) : (reA S uY Γ kind P B Q' (ps, z) (.inr q)).E G = (rA S uY B Q' z q).E fun r => G (.inr r.1, (ps, r.2)) := E_map _ _ _
theorem rA_l (z q G) : (rA S uY B Q' (z, τ) (.inl q)).E G = (gA S B Q' z q).E fun r => G (.inl r.1, (r.2, τ)) := E_map _ _ _
theorem rA_r (z x G) : (rA S uY B Q' (z, τ) (.inr x)).E G = (lazy uY τ x).E fun r => G (.inr r.1, (z, r.2)) := E_map _ _ _
theorem gA_l (g q G) : (gA S B Q' ((g : GS Pt Pb In Sl X O), s) (.inl q)).E G =
    ((gN B Q' g q).run S.hon s).E fun r => G (.inl r.1.1, (r.1.2, r.2)) := (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem gA_r (g a G) : (gA S B Q' ((g : GS Pt Pb In Sl X O), s) (.inr a)).E G = (S.adv s a).E fun r => G (.inr r.1, (g, r.2)) := E_map _ _ _
theorem reA_net (g q G) : (reA S uY Γ kind P B Q' (ps, ((g, s), τ)) (.inr (.inl (.inl q)))).E G =
    ((gN B Q' g q).run S.hon s).E fun r => G (.inr (.inl (.inl r.1.1)), (ps, ((r.1.2, r.2), τ))) := by rw [reA_low, rA_l, gA_l]
theorem reA_src (g a G) : (reA S uY Γ kind P B Q' (ps, ((g, s), τ)) (.inr (.inl (.inr a)))).E G =
    (S.adv s a).E fun r => G (.inr (.inl (.inr r.1)), (ps, ((g, r.2), τ))) := by rw [reA_low, rA_l, gA_r]
theorem reA_hash (z x G) : (reA S uY Γ kind P B Q' (ps, (z, τ)) (.inr (.inr x))).E G =
    (lazy uY τ x).E fun r => G (.inr (.inr r.1), (ps, (z, r.2))) := by rw [reA_low, rA_r]
theorem tex_src (Q : Prog A C α) (u G) : ((inR (inL Q)).run (texA S uY Γ kind none P B.x0) (u, (s, τ))).E G =
    (Q.run S.adv s).E fun r => G (r.1, (u, (r.2, τ))) :=
  (E_inR (st := texA S uY Γ kind none P B.x0) (s1 := lowA S uY) (fun z => (u, z)) (fun _ _ _ => E_map _ _ _) _ (s, τ) G).trans
    (E_inL (st := lowA S uY) (fun s => (s, τ)) (fun _ _ _ => E_map _ _ _) Q s _)

structure Inv (ps : Pt → PS Pt Pb In Sl X O) (t : SSt Pt Pb In Sl X O) (u : TSt Pt Pb In Sl X O) (τ : Table HX HY) : Prop where
  ph : ∀ i, (ps i).ph = t.ph i
  appr : ∀ i W m, Approved (ps i).appr i W m ↔ Approved u.e.appr i W m
  core : Core Γ kind P B u τ t.log t.len t.res
  pho : ∀ i a, PhOk Γ P u.e τ t.log i a (t.ph i a)
variable {Γ kind P B ps τ}
theorem Inv.grow {t u u' τ'} (h : Inv Γ kind P B ps t u τ) (r : Rds u u') (x : TExt τ τ') : Inv Γ kind P B ps t u' τ' :=
  ⟨h.ph, by rw [r.appr]; exact h.appr, h.core.mono r.g x r.ln, fun i a => (h.pho i a).mono r.g x fun _ z _ => z⟩
theorem Inv.step {t u u' τ' log' i a y} (h : Inv Γ kind P B ps t u τ) (r : Rds u u') (x : TExt τ τ')
    (co : Core Γ kind P B u' τ' log' t.len t.res) (po : PhOk Γ P u'.e τ' log' i a y)
    (n : ∀ j z, (j, z) ∈ log' → (j, z) ∈ t.log ∨ (j = i ∧ z.r.lab.1 = a)) :
    Inv Γ kind P B (put ps i { ps i with ph := put (ps i).ph a y }) { t with ph := put t.ph i (put (t.ph i) a y), log := log' } u' τ' := by
  refine ⟨fun j => ?_, fun j W m => ?_, co, fun j b => ?_⟩
  · by_cases e : j = i
    · subst e; simp only [put_self, h.ph]
    · simp only [put_ne _ _ e, h.ph]
  · rw [r.appr, ← h.appr]; by_cases e : j = i
    · subst e; simp only [put_self]
    · simp only [put_ne _ _ e]
  · by_cases e : j = i
    · subst e; simp only [put_self]
      by_cases e' : b = a
      · subst e'; rw [put_self]; exact po
      · rw [put_ne _ _ e']; exact (h.pho j b).mono r.g x fun z w k => (n j z w).elim id fun v => absurd (k.symm.trans v.2) e'
    · simp only [put_ne _ _ e]; exact (h.pho j b).mono r.g x fun z w _ => (n j z w).elim id fun v => absurd v.1 e
theorem Inv.same {t u u'} (h : Inv Γ kind P B ps t u τ) (r : Rds u u') (i : Pt) :
    Inv Γ kind P B (put ps i (ps i)) { t with ph := put t.ph i (t.ph i), log := t.log } u' τ := by
  rw [put_id, put_id]; exact h.grow r (TExt.refl _)
theorem party_le {t u} (h : Inv Γ kind P B ps t u τ) {i} (hi : P.cor i = false) (x : Act Sl In O) {F F'}
    (k : ∀ y y' u' s' τ' log', Inv Γ kind P B (put ps i y) { t with ph := put t.ph i y'.ph, log := log' } u' τ' →
      F (y, ((bx u'.e.c log', s'), τ')) ≤ F' (y', (log', (u', (s', τ'))))) :
    ((party Γ kind P.ok i (ps i) x).run (rH S uY B Q') ((bx u.e.c t.log, s), τ)).E F ≤
      ((party Γ kind P.ok i ⟨u.e.appr, t.ph i⟩ x).run (iH S uY Γ kind P B Q') (t.log, (u, (s, τ)))).E F' := by
  have po := fun a => h.pho i a
  cases x with
  | begin a m =>
    have po := po a
    simp only [party, h.ph]
    cases y : t.ph i a with
    | idle =>
      rw [y] at po; simp only [E_run_bind]
      refine infos_le S uY Γ kind P B Q' i τ t.log _ u s fun o u' s' r w => ?_
      cases z : o.bind fun p => (Γ.W a p).map (p, ·) with
      | none => simp only [E_ret]; exact k _ ⟨_, _⟩ _ _ _ _ (h.same r i)
      | some pw =>
        obtain ⟨p, W⟩ := pw
        obtain ⟨p', rfl, z⟩ := Option.bind_eq_some_iff.1 z
        obtain ⟨W', z, e⟩ := Option.map_eq_some_iff.1 z; cases e
        simp only [h.appr]; split
        · next c =>
          simp only [E_run_map, ← h.ph]
          refine advance_le S uY Q' s' (h.grow r (TExt.refl _)).core (fun τ' φ _ d => ⟨(w p rfl).1, z, c.1, c.2.1, hi, r.appr ▸ c.2.2,
            (w p rfl).2, fun _ _ v => by simp at v, d⟩) (fun y v e => absurd e (po y v)) fun y u'' s'' τ' log' r' x co p' n => ?_
          exact k _ ⟨_, _⟩ _ _ _ _ (by rw [h.ph]; exact h.ph i ▸ h.step (r.trans r') x co p' n)
        · simp only [E_ret]; exact k _ ⟨_, _⟩ _ _ _ _ (h.same r i)
    | _ => simp only [E_ret]; exact k _ ⟨_, _⟩ _ _ _ _ (h.same (Rds.refl u) i)
  | report a v =>
    have po := po a
    simp only [party, h.ph]
    cases y : t.ph i a with
    | «at» p W m cl φ =>
      rw [y] at po; simp only [E_run_map, ← h.ph]
      refine advance_le S uY Q' s h.core (fun τ' ψ x d => let c := po.1.mono Grow.refl x
        ⟨c.pb, c.hW, c.ok, c.mem, c.hon, c.appr, c.held, c.chain.snoc c.cur v, d⟩)
        (fun y w e => ⟨(po.2 y w e).1, (po.2 y w e).2.trans (List.prefix_append _ _)⟩) fun y u'' s'' τ' log' r' x co p' n => ?_
      exact k _ ⟨_, _⟩ _ _ _ _ (by rw [h.ph]; exact h.ph i ▸ h.step r' x co p' n)
    | _ => simp only [E_ret]; exact k _ ⟨_, _⟩ _ _ _ _ (h.same (Rds.refl u) i)

/-- **Parties that act on reported sums realize the ideal execution with reports**, for every one-time program and source. -/
theorem sums_steered (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (P : Pol Pt) (h1 : Γ.once = true) (B : BoxPar Pt X O)
    (hc : B.cor = P.cor) (hB : Reads B) (Q') (uY : List HY) (S : Src Pt Pb X A C) :
    Realizes 0 (schemeS Γ kind P uY ((gbox B Q').on S)) (simS Γ kind P B Q' A C) (steered Γ kind none P B.x0 uY S) := by
  unfold Realizes; rw [real_eq, simS_eq]
  refine sim0 (fun a b => a.2 = ((bx b.2.1.e.c b.1.log, b.2.2.1), b.2.2.2) ∧ Inv Γ kind P B a.1 b.1 b.2.1 b.2.2.2) ?_ ?_ ?_
  · exact fun f f' h _ => le2 (E_reI ..) ((E_map _ _ _).trans (E_texI ..)) (E_mono _ fun z => h _ _ ⟨rfl, fun _ => rfl, fun _ _ _ => Iff.rfl,
      ⟨fun _ x => (nomatch x), fun _ _ _ x => (nomatch x), fun _ => rfl⟩, fun _ _ _ x => nomatch x⟩)
  · rintro ⟨ps, _⟩ ⟨t, u, s, τ⟩ q ⟨rfl, I⟩ f f' h _
    dsimp only at I ⊢; rw [E_map]
    cases q with
    | hash x => rw [reH_hash, texH_hash]; exact E_mono_supp fun r z => h _ _ _ ⟨rfl, I.grow (Rds.refl u) (Run.lazy_ext z).2⟩
    | approve x =>
      rw [reH_appr, texH_appr]
      have g : Grow u.e { u.e with appr := x :: u.e.appr } := ⟨CExt.refl _, fun _ z => List.mem_cons_of_mem _ z, fun _ z => z⟩
      refine h _ _ _ ⟨rfl, fun j => ?_, fun j W m => ?_, I.core.mono (u' := { u with e := _ }) g (TExt.refl _) rfl,
        fun j a => (I.pho j a).mono g (TExt.refl _) fun _ z _ => z⟩
      · by_cases e : j = x.1
        · subst e; simp only [put_self, I.ph]
        · simp only [put_ne _ _ e, I.ph]
      · have := I.appr j W m
        by_cases e : j = x.1
        · subst e; simp only [put_self, Approved, List.mem_cons] at this ⊢; grind
        · have n : ∀ o, (j, m, o) ≠ x := fun o z => e (by rw [← z])
          simp only [put_ne _ _ e, Approved, List.mem_cons, n, false_or] at this ⊢; exact this
    | key i =>
      rw [reH_key, texH_key]
      exact E_mono _ fun r => h _ _ _ ⟨rfl, I.grow (u' := { u with e := { u.e with c := (after u.e.c 0 r.1).2 } })
        ⟨⟨after_ext _ _ _, fun _ z => z, fun _ z => z⟩, rfl, rfl⟩ (TExt.refl _)⟩
  · rintro ⟨ps, _⟩ ⟨t, u, s, τ⟩ q ⟨rfl, I⟩ f f' h _
    dsimp only at I ⊢; rw [E_wrap]
    rcases q with ⟨i, x⟩ | ((((_ | ⟨i, r⟩) | (_ | x)) | a) | x)
    · rw [reA_act]; simp only [smS, simS]; split
      · rw [E_ret]; exact h _ _ _ ⟨rfl, I⟩
      · next c =>
        rw [E_ask, tex_appr]; dsimp only; rw [E_run_map]
        refine Rat.le_trans (party_le S uY Q' s I (by simpa using c) x (F' := fun r => f' (.inl (),
          ({ t with ph := put t.ph i r.1.ph, log := r.2.1 }, r.2.2))) fun y y' u' s' τ' log' J => h _ _ _ ⟨rfl, J⟩) (le_of_eq' ?_)
        exact (E_run_via _ _ _ _ _ _).symm
    · rw [reA_net]; exact le2 ((E_run_map _ _ _ _ _).trans (E_ret _ _ _ _)) (E_ret _ _ _ _) (h _ _ _ ⟨rfl, I⟩)
    · rw [reA_net]
      refine le2 ((E_run_map _ _ _ _ _).trans ?_) (E_ret _ _ _ _) (h _ (ps, ((bx u.e.c t.log, s), τ)) _ ⟨rfl, I⟩)
      simp only [box]; rw [if_neg fun z => by obtain ⟨⟨_, w⟩, _⟩ := z; cases w]; exact E_ret _ _ _ _
    · rw [reA_net]; exact le2 (E_ret _ _ _ _) (E_ret _ _ _ _) (h _ _ _ ⟨rfl, I⟩)
    · rw [reA_net]; simp only [smS, simS, gN, gbox, bx, E_ret, hc]
      by_cases c : AllAsked P.cor t.log x
      · obtain ⟨ln, len, res, co, e⟩ := look_eq S uY h1 hB I.core c s
        rw [if_pos c, E_run_map, e]; simp only [c, true_and]
        exact h _ _ _ ⟨rfl, I.ph, I.appr, co, I.pho⟩
      · rw [if_neg c, E_ret]; simp only [c, false_and, if_false]; exact h _ _ _ ⟨rfl, I⟩
    · rw [reA_src]; simp only [smS, simS, E_run_map, tex_src, E_call]; exact E_mono _ fun r => h _ _ _ ⟨rfl, I⟩
    · rw [reA_hash]; simp only [smS, simS, E_run_map, tex_hash, E_call]
      exact E_mono_supp fun r z => h _ _ _ ⟨rfl, I.grow (Rds.refl u) (Run.lazy_ext z).2⟩

end Frm.Sum
