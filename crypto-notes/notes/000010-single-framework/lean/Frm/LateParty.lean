import Frm.LateStep
namespace Frm.Late
variable {Pt Pb In Sl X O HX HY A C : Type}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {P P' : Pol Pt} {Z : Par Pt} {B : BoxPar Pt X O} {uY : List HY} {S : Src Pt Pb X A C}
  {w : Wd Pt Pb In Sl X O HX HY S.σ}

theorem Post.trans {σ : Type} {w w' w'' : Wd Pt Pb In Sl X O HX HY σ} {N} (a : Post Γ P Z B w (fun _ _ => False) w')
    (b : Post Γ P Z B w' N w'') : Post Γ P Z B w N w'' :=
  ⟨b.1, a.2.1.trans b.2.1, b.2.2.1.trans a.2.2.1, fun j r v x z => (b.2.2.2 j r v x z).imp_left fun y => (a.2.2.2 j r v y z).elim id False.elim⟩
theorem Post.weak {σ : Type} {w w' : Wd Pt Pb In Sl X O HX HY σ} {N} (a : Post Γ P Z B w (fun _ _ => False) w') : Post Γ P Z B w N w' :=
  ⟨a.1, a.2.1, a.2.2.1, fun j r v x z => (a.2.2.2 j r v x z).imp_right False.elim⟩
theorem Post.refl {σ : Type} {w : Wd Pt Pb In Sl X O HX HY σ} {N} (h : Inv Γ P Z B w) : Post Γ P Z B w N w :=
  ⟨h, .refl w, rfl, fun _ _ _ x _ => .inl x⟩

theorem J.infos (hB : BoxPar.Reads B) (i : Pt) : ∀ (G : List Nat) {w : Wd Pt Pb In Sl X O HX HY S.σ}, Inv Γ P Z B w →
    J Γ P' Z B uY S w (infos i G) fun o w' => Post Γ P Z B w (fun _ _ => False) w' ∧ w'.1.log = w.1.log ∧
      ∀ p, o = some p → pubs w'.2.1.c G = some p ∧ ∀ g ∈ G, (i, g) ∈ w'.2.1.held
  | [], _, h => .ret ⟨.refl h, rfl, fun _ e => ⟨e, fun _ x => nomatch x⟩⟩
  | g :: G, w, h => (J.info i g).ask fun _ _ ⟨a, s', e1, e2⟩ => by
    subst e1 e2
    have po : Post Γ P Z B w (fun _ _ => False) (w.1, (rd w.2.1 i g a, (s', w.2.2.2))) := .grew hB h (grew_rd _ i g a)
    cases hp : ans w.2.1.c g a with
    | none => exact .ret ⟨po, rfl, fun _ e => nomatch e⟩
    | some p =>
      obtain ⟨hd, x, hx⟩ := rd_some (i := i) hp
      refine (J.infos hB i G po.1).map fun o w' ⟨a1, a2, a3⟩ => ⟨po.trans a1, a2, fun q e => ?_⟩
      obtain ⟨q', rfl, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨b1, b2⟩ := a3 q' rfl
      refine ⟨by simp only [pubs, a1.2.1.c _ _ hx, b1]; rfl, fun g' m => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact a1.2.1.held hd
      · exact b2 _ m

theorem J.advance (hc : B.cor = P.cor) (hc' : P'.cor = P.cor) (hB : BoxPar.Reads B) (hM : Meets Γ P Z) (h : Inv Γ P Z B w) {i a W m p vs}
    (has : Has Γ w i a p) (go : Go Γ P P' Z w a m vs) : J Γ P' Z B uY S w (advance Γ i a p W m vs) fun x w' =>
      Post Γ P Z B w (fun _ _ => False) w' ∧ Good Γ P P' Z w' i (Γ.name a m) x ∧ x ≠ .idle :=
  (J.hash _).bind fun o _ ⟨τ', a1, a2, e⟩ => by
    subst e
    have ex : Ext w (w.1, (w.2.1, (w.2.2.1, τ'))) :=
      ⟨fun _ x => x, fun _ _ x => x, fun _ x => x, a2, fun _ x => x, fun _ _ _ x => ⟨_, x, List.prefix_refl _⟩⟩
    have po : Post Γ P Z B w (fun _ _ => False) (w.1, (w.2.1, (w.2.2.1, τ'))) :=
      ⟨h.quiet hB ex rfl rfl rfl rfl, ex, rfl, fun _ _ _ x _ => .inl x⟩
    cases o with
    | none => exact .ret ⟨po, trivial, nofun⟩
    | some φ =>
      exact (J.step (W := W) hc hc' hB hM po.1 (has.mono ex) (go.mono ex) a1).ask fun _ w' q =>
        .ret ⟨po.trans q, ⟨rfl, (has.mono ex).mono q.2.1, .inr ⟨rfl, (go.mono ex).mono q.2.1⟩⟩, nofun⟩

def After (Γ : Prg Pt Pb In Sl X O HX HY) (P P' : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) {σ : Type} (w : Wd Pt Pb In Sl X O HX HY σ)
    (i : Pt) (s s' : Phs Pt Pb In Sl X O) (w' : Wd Pt Pb In Sl X O HX HY σ) : Prop :=
  Post Γ P Z B w (fun j r => j = i ∧ s' (r.lab.1, none) ≠ .idle) w' ∧ (∀ n, Good Γ P P' Z w' i n (s' n)) ∧ ∀ n, s n ≠ .idle → s' n ≠ .idle
theorem After.same {σ : Type} {w w' : Wd Pt Pb In Sl X O HX HY σ} {i s} (g : ∀ n, Good Γ P P' Z w i n (s n))
    (p : Post Γ P Z B w (fun _ _ => False) w') : After Γ P P' Z B w i s s w' := ⟨p.weak, fun n => (g n).mono p.2.1, fun _ x => x⟩
theorem After.put {σ : Type} {w w' : Wd Pt Pb In Sl X O HX HY σ} {i s n x} (g : ∀ n, Good Γ P P' Z w i n (s n))
    (p : Post Γ P Z B w (fun j r => j = i ∧ (r.lab.1, none) = n) w') (gx : Good Γ P P' Z w' i n x) (ne : x ≠ .idle) :
    After Γ P P' Z B w i s (put s n x) w' :=
  ⟨⟨p.1, p.2.1, p.2.2.1, fun j r v a z => (p.2.2.2 j r v a z).imp_right fun y => ⟨y.1, by rw [y.2, put_self]; exact ne⟩⟩,
   fun k => by
    by_cases c : k = n
    · subst c; rw [put_self]; exact gx
    · rw [put_ne _ _ c]; exact (g k).mono p.2.1,
   fun k y => by
    by_cases c : k = n
    · subst c; rw [put_self]; exact ne
    · rw [put_ne _ _ c]; exact y⟩

theorem J.party (hc : B.cor = P.cor) (hB : BoxPar.Reads B) (hM : Meets Γ P Z) (hP : Counts Γ.once In P P' Z) (h : Inv Γ P Z B w)
    {i n l s} (ci : P.cor i = false) (hl : l ⊆ w.2.1.appr) (g : ∀ k, Good Γ P P' Z w i k (s k))
    (st : Z.res i = false → ∀ r v, (i, r, v) ∈ w.1.log → r.lab.2.2 = 0 → s (r.lab.1, none) ≠ .idle) (x : Act Pt Sl In) :
    J Γ P' Z B uY S w (party Γ P.ok Z i n l s x) (After Γ P P' Z B w i s) := by
  cases x with
  | begin a W m =>
    rw [Late.party]; split
    · next idle =>
      refine (J.infos hB i _ h).bind fun o w' ⟨po, lg, hp⟩ => ?_
      cases o with
      | none => exact .ret (.same g po)
      | some p =>
        dsimp only; split
        · next c =>
          obtain ⟨⟨H, hH, u⟩, ok, iW, ap⟩ := c
          obtain ⟨p1, p2⟩ := hp p rfl
          have ap' : Z.Approved w'.2.1.appr i W m := approved_mono (fun _ y => po.2.1.appr (hl y)) ap
          have has : Has Γ w' i a p := ⟨p1, p2, H, hH⟩
          cases o : Γ.once with
          | true =>
            have nm : Γ.name a m = (a, none) := by simp [Prg.name, o]
            simp only [if_true]
            refine J.map (Q := fun x w'' => Post Γ P Z B w' (fun j r => j = i ∧ r.lab.1 = a) w'' ∧ x = .wait p m [] (Late.echo Γ a W m))
              ((J.echo hc hB po.1 ok ap' p1 hH u fun r0 r v y z e => st r0 r v (lg ▸ y) z (by rw [e, ← nm]; exact idle)).ask
                fun _ _ q => .ret ⟨q, rfl⟩) fun x w'' ⟨q, e⟩ => ?_
            subst e
            have q' := po.trans q
            exact .put g ⟨q'.1, q'.2.1, q'.2.2.1, fun j r v y z => (q'.2.2.2 j r v y z).imp_right fun b => ⟨b.1, by rw [b.2, nm]⟩⟩
              ⟨rfl, has.mono q.2.1, .inl ⟨o, rfl⟩⟩ nofun
          | false =>
            simp only [Bool.false_eq_true, if_false]
            have go : Go Γ P P' Z w' a m [] := ⟨fun t => absurd (o.symm.trans t) nofun, o ▸ (hP.2 _ W m ok).2 o i iW ci ap', .inl rfl⟩
            exact (J.advance hc hP.1 hB hM po.1 has go).map fun x w'' ⟨q, gx, ne⟩ => .put g (po.trans q).weak gx ne
        · exact .ret (.same g po)
    · exact .ret (.same g (.refl h))
  | next a m =>
    rw [Late.party]; split
    · next p m' vs r e =>
      have gd := g (Γ.name a m); rw [e] at gd
      obtain ⟨nm, has, kind⟩ := gd
      refine (J.get h i n r).ask fun x w' ⟨e1, e2⟩ => ?_
      subst e1
      rcases e2 with rfl | ⟨v, rfl, al, lg⟩
      · exact .ret (.same g (.refl h))
      · have go : Go Γ P P' Z w' a m' (if r.lab.2.2 = 0 then [] else vs ++ [v]) := by
          rcases kind with ⟨o, er⟩ | ⟨el, go⟩
          · have z : r.lab.2.2 = 0 := by rw [er]; rfl
            obtain ⟨V, -, iV, sub, q, all⟩ := h.allow i r al
            have em : r.lab.2.1 = m' := by rw [er]; rfl
            rw [if_pos z]
            refine ⟨fun _ => ⟨r.W, V, q, sub, ⟨i, iV, ci⟩, fun j b c => er ▸ all j b c⟩, ?_, .inl rfl⟩
            rw [o]
            refine (hP.2 _ r.W m' (h.echo _ _ _ lg z).2.1).1 o V q sub ⟨i, iV, ci⟩ fun j b c => ?_
            obtain ⟨v', y⟩ := all j b c
            exact em ▸ (h.echo _ _ _ y z).2.2.1
          · obtain ⟨u, hu, uk⟩ := h.step _ _ _ _ _ _ lg el
            rw [if_neg (by rw [el]; nofun)]
            refine ⟨go.1, go.2.1, .inr ⟨u, hu, ?_⟩⟩
            have pre : vs <+: u := go.2.2.elim (fun z => z ▸ List.nil_prefix) fun ⟨u', y, z⟩ => by
              rw [name_fst] at hu y; rw [hu] at y; cases y; exact z
            obtain ⟨z, rfl⟩ := pre
            cases z with
            | nil => simp at uk
            | cons y z => simp at uk; subst uk; exact ⟨z, by simp⟩
        exact (J.advance hc hP.1 hB hM h has go).map fun x w'' ⟨q, gx, ne⟩ => .put g q.weak (nm ▸ gx) ne
    · exact .ret (.same g (.refl h))

end Frm.Late
