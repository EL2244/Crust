import Frm.LateSumInv
namespace Frm.Late.Sum
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C α β : Type}
variable (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (uY : List HY) (S : Src Pt Pb X A C)

def blank (t : SB' Pt In Sl X O) : SB' Pt In Sl X O := { t with log := t.log.map fun x => (x.1, x.2.1, Γ.o0) }
def er {σ : Type} (w : Wd Pt Pb In Sl X O HX HY σ) : Wd Pt Pb In Sl X O HX HY σ := (blank Γ w.1, w.2)
noncomputable def ist : Step (Wd Pt Pb In Sl X O HX HY S.σ) (LH Pt In Sl X O HX) (BB Pb O ⊕ HY) := wrap (impl Γ B) (iad Γ P B uY S)
def J (w : Wd Pt Pb In Sl X O HX HY S.σ) (T : LP Pt Pb In Sl X O HX HY α) (Q : α → Wd Pt Pb In Sl X O HX HY S.σ → Prop) : Prop :=
  ∀ (f : α × RS Pt Pb In Sl X O HX HY S.σ → Rat) (f' : α × Wd Pt Pb In Sl X O HX HY S.σ → Rat),
    (∀ x w', Q x w' → f (x, real w') ≤ f' (x, er Γ w')) → (∀ r, 0 ≤ f' r) →
    (T.run (rst Z B uY S) (real w)).E f ≤ (T.run (ist Γ P B uY S) (er Γ w)).E f'
variable {Γ P Z B uY S} {w : Wd Pt Pb In Sl X O HX HY S.σ}
theorem J.ret {x : α} {Q} (h : Q x w) : J Γ P Z B uY S w (.ret x) Q := fun f f' hf _ => by
  rw [E_ret, E_ret]; exact hf _ _ h
theorem J.bind {T : LP Pt Pb In Sl X O HX HY α} {k : α → LP Pt Pb In Sl X O HX HY β} {Q Q'} (h : J Γ P Z B uY S w T Q)
    (hk : ∀ x w', Q x w' → J Γ P Z B uY S w' (k x) Q') : J Γ P Z B uY S w (T.bind k) Q' := fun f f' hf h0 => by
  rw [E_run_bind, E_run_bind]
  exact h _ _ (fun x w' q => hk x w' q f f' hf h0) fun r => E_nonneg _ h0
theorem J.map {T : LP Pt Pb In Sl X O HX HY α} {g : α → β} {Q Q'} (h : J Γ P Z B uY S w T Q)
    (hk : ∀ x w', Q x w' → Q' (g x) w') : J Γ P Z B uY S w (T.map g) Q' := h.bind fun x w' q => .ret (hk x w' q)
theorem J.ask {q} {k : _ → LP Pt Pb In Sl X O HX HY β} {Q Q'} (h : J Γ P Z B uY S w (call q) Q)
    (hk : ∀ x w', Q x w' → J Γ P Z B uY S w' (k x) Q') : J Γ P Z B uY S w (.ask q k) Q' := h.bind hk
theorem J.info (i : Pt) (g : Nat) : J Γ P Z B uY S w (call (.inl (.info i g))) fun x w' =>
    ∃ a s', x = .inl (.pub (ans w.2.1.c g a)) ∧ w' = (w.1, (rd w.2.1 i g a, (s', w.2.2.2))) := fun f f' hf _ => by
  obtain ⟨t, e, s, τ⟩ := w
  rw [E_call, E_call, real, rst_box _ _ _ _ _ (.info i g) rfl, ist, er, E_wrap]
  simp only [box, impl, Late.impl, SB'.box, E_run_map, E_read1, E_hold]
  exact E_mono _ fun r => hf _ _ ⟨r.1, r.2, rfl, rfl⟩
theorem J.hash (T : HP HX HY α) : J Γ P Z B uY S w (inR T.prog) fun x w' =>
    ∃ τ', At τ' T x ∧ TExt w.2.2.2 τ' ∧ w' = (w.1, (w.2.1, (w.2.2.1, τ'))) := by
  induction T generalizing w with
  | ret a => exact .ret ⟨_, rfl, fun _ _ h => h, rfl⟩
  | ask x k ih =>
    intro f f' hf h0
    obtain ⟨t, e, s, τ⟩ := w
    have l : ∀ G, (rst Z B uY S (real (t, (e, (s, τ)))) (.inr x)).E G =
        (lazy uY τ x).E fun r => G (.inr r.1, real (t, (e, (s, r.2)))) := fun G => E_map _ _ _
    have r : ∀ G, (ist Γ P B uY S (er Γ (t, (e, (s, τ)))) (.inr x)).E G =
        (lazy uY τ x).E fun r => G (.inr r.1, er Γ (t, (e, (s, r.2)))) := fun G => by
      rw [ist, er, E_wrap]; simp only [impl, Late.impl]; rw [E_ask, iad_hash]
      exact E_congr _ fun r => E_ret _ _ _ _
    rw [HP.prog, inR, E_ask, E_ask, l, r]
    refine E_mono_supp fun u hu => ih u.1 f f' (fun y w' ⟨τ', a, b, c⟩ => hf y w' ⟨τ', ⟨u.1, b _ _ (Run.lazy_ext hu).1, a⟩,
      fun _ _ z => b _ _ ((Run.lazy_ext hu).2 _ _ z), c⟩) h0
theorem J.get (h : Inv Γ P Z B w) (i : Pt) (n : Nat) (r : Req Pt (Lab Sl In) X O) :
    J Γ P Z B uY S w (call (.inl (.get i n r))) fun x w' => w' = w ∧ (x = .inl (.val none) ∨
      (x = .inl (.val (some (r.fn (w.2.1.c.val B.x0)))) ∧ Known Γ B w r)) := fun f f' hf _ => by
  obtain ⟨t, e, s, τ⟩ := w
  rw [E_call, E_call, real, ist, er, E_wrap]; simp only [impl, blank]; rw [E_ret]
  by_cases d : (i, n, r) ∈ t.dl
  · rw [rst_box t.dl _ _ _ (.get i n r) (.get i r) (if_pos d)]
    simp only [box, SB'.box, E_ret, d, true_and]
    split
    · next a =>
      have k := h.allow i r a
      obtain ⟨-, -, u, x, y⟩ := id k
      have hv := h.vs (Γ.name r.lab.1 r.lab.2.1)
      dsimp only at x y hv
      rw [hv, x]; simp only [Option.map_some, Option.getD_some, y]
      exact hf _ (t, (e, (s, τ))) ⟨rfl, .inr ⟨rfl, k⟩⟩
    · exact hf _ (t, (e, (s, τ))) ⟨rfl, .inl rfl⟩
  · refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ?_))) (?_ : f (.inl (.val none), real (t, (e, (s, τ)))) ≤ _)
    · have : (proc (Pb := Pb)).hon t.dl (.get i n r) = .ret (.val none, t.dl) := if_neg d
      rw [this]; exact E_ret _ _ _ _
    · simp only [d, false_and, if_false]; exact hf _ (t, (e, (s, τ))) ⟨rfl, .inl rfl⟩

def Post (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) {σ : Type} (w : Wd Pt Pb In Sl X O HX HY σ)
    (N : Pt → Req Pt (Lab Sl In) X O → Prop) (w' : Wd Pt Pb In Sl X O HX HY σ) : Prop :=
  Inv Γ P Z B w' ∧ Ext w w' ∧ w'.2.1.appr = w.2.1.appr ∧ ∀ j r v, (j, r, v) ∈ w'.1.log → r.lab.2.2 = 1 → (j, r, v) ∈ w.1.log ∨ N j r
theorem Post.grew (hB : BoxPar.Reads B) (h : Inv Γ P Z B w) {e s N} (g : Grew w.2.1 e) : Post Γ P Z B w N (w.1, (e, (s, w.2.2.2))) :=
  ⟨h.quiet hB (g.ext _ _ _) rfl rfl rfl g.ph, g.ext _ _ _, g.appr, fun _ _ _ m _ => .inl m⟩
theorem Post.trans {σ : Type} {w w' w'' : Wd Pt Pb In Sl X O HX HY σ} {N} (a : Post Γ P Z B w (fun _ _ => False) w')
    (b : Post Γ P Z B w' N w'') : Post Γ P Z B w N w'' :=
  ⟨b.1, a.2.1.trans b.2.1, b.2.2.1.trans a.2.2.1, fun j r v x z => (b.2.2.2 j r v x z).imp_left fun y => (a.2.2.2 j r v y z).elim id False.elim⟩
theorem Post.imp {σ : Type} {w w' : Wd Pt Pb In Sl X O HX HY σ} {N N'} (a : Post Γ P Z B w N w') (h : ∀ j r, N j r → N' j r) :
    Post Γ P Z B w N' w' := ⟨a.1, a.2.1, a.2.2.1, fun j r v x z => (a.2.2.2 j r v x z).imp_right (h j r)⟩
theorem Post.refl {σ : Type} {w : Wd Pt Pb In Sl X O HX HY σ} {N} (h : Inv Γ P Z B w) : Post Γ P Z B w N w :=
  ⟨h, .refl w, rfl, fun _ _ _ x _ => .inl x⟩

theorem J.opn (hc : B.cor = P.cor) (hB : BoxPar.Reads B) (h : Inv Γ P Z B w) {i a W m p vs φ} (cx : Ctx Γ P Z w i a p W m) (pr : Prior Γ w a m vs)
    (hτ : At w.2.2.2 (Γ.next a p m vs) (some φ))
    (fresh : vs = [] → Γ.once = true → Z.res i = false → ∀ r v, (i, r, v) ∈ w.1.log → r.lab.2.2 = 1 → r.lab.1 ≠ a) :
    J Γ P Z B uY S w (call (.inl (.opn i ⟨(a, m, vs.length + 1), W, Γ.G a, φ⟩))) fun _ =>
      Post Γ P Z B w fun j r => j = i ∧ r.lab.1 = a ∧ vs = [] := fun f f' hf _ => by
  obtain ⟨t, e, s, τ⟩ := w
  rw [E_call, E_call, real, rst_box _ _ _ _ _ (.opn i _) rfl, ist, er, E_wrap]
  simp only [box, impl, SB'.box]
  split
  · next c =>
    rw [E_run_map, E_run_map]
    refine reads_le i τ (Γ.G a) e s _ _ fun b e' s' gr all => ?_
    cases b with
    | false => exact hf _ (t, (e', (s', τ))) (.grew hB h gr)
    | true =>
      have z : vs.length + 1 = 1 → vs = [] := fun k => List.eq_nil_of_length_eq_zero (by omega)
      have ex : Ext (t, (e, (s, τ))) (logged t i ⟨(a, m, vs.length + 1), W, Γ.G a, φ⟩ (φ (e'.c.val B.x0)) t.vs e' s' τ) :=
        ⟨fun _ x => List.mem_cons_of_mem _ x, gr.c, gr.held, fun _ _ x => x, (gr.ext s s' τ (t := t)).appr, (gr.ext s s' τ (t := t)).ph⟩
      refine hf (.inl (.bit true)) (logged t i ⟨(a, m, vs.length + 1), W, Γ.G a, φ⟩ (φ (e'.c.val B.x0)) t.vs e' s' τ)
        ⟨h.grow hB ex rfl gr.ph (fun j r v x => ?_) (fun _ _ x => .inl x) fun j r v r' v' o rj x x' k k' y => ?_, ex, gr.appr,
          fun j r v x k => ?_⟩
      · rcases List.mem_cons.1 x with x | x
        · cases x; exact .inr ⟨hc ▸ c.1, c.2.2.2, a, p, m, vs, rfl, rfl, cx.mono ex, hτ, pr.mono ex⟩
        · exact .inl x
      · rcases List.mem_cons.1 x with x | x <;> rcases List.mem_cons.1 x' with x' | x'
        · cases x; cases x'; rfl
        · cases x; exact absurd y.symm (fresh (z k) o rj _ _ x' k')
        · cases x'; exact absurd y (fresh (z k') o rj _ _ x k)
        · exact h.one j r v r' v' o rj x x' k k' y
      · rcases List.mem_cons.1 x with x | x
        · cases x; exact .inr ⟨rfl, rfl, z k⟩
        · exact .inl x
  · rw [E_ret, E_ret]; exact hf _ (t, (e, (s, τ))) (.refl h)

theorem J.infos (hB : BoxPar.Reads B) (i : Pt) : ∀ (G : List Nat) {w : Wd Pt Pb In Sl X O HX HY S.σ}, Inv Γ P Z B w →
    J Γ P Z B uY S w (infos i G) fun o w' => Post Γ P Z B w (fun _ _ => False) w' ∧ w'.1.log = w.1.log ∧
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
theorem J.advance (hc : B.cor = P.cor) (hB : BoxPar.Reads B) (h : Inv Γ P Z B w) {i a W m p vs} (cx : Ctx Γ P Z w i a p W m) (pr : Prior Γ w a m vs)
    (fresh : vs = [] → Γ.once = true → Z.res i = false → ∀ r v, (i, r, v) ∈ w.1.log → r.lab.2.2 = 1 → r.lab.1 ≠ a) :
    J Γ P Z B uY S w (advance Γ i a p W m vs) fun x w' =>
      Post Γ P Z B w (fun j r => j = i ∧ r.lab.1 = a ∧ vs = []) w' ∧ Good Γ P Z w' i (Γ.name a m) x ∧ x ≠ .idle :=
  (J.hash _).bind fun o _ ⟨τ', a1, a2, e⟩ => by
    subst e
    have ex : Ext w (w.1, (w.2.1, (w.2.2.1, τ'))) :=
      ⟨fun _ x => x, fun _ _ x => x, fun _ x => x, a2, fun _ x => x, fun _ _ _ x => ⟨_, x, List.prefix_refl _⟩⟩
    have po : Post Γ P Z B w (fun _ _ => False) (w.1, (w.2.1, (w.2.2.1, τ'))) :=
      ⟨h.quiet hB ex rfl rfl rfl rfl, ex, rfl, fun _ _ _ x _ => .inl x⟩
    cases o with
    | none => exact .ret ⟨po.imp nofun, trivial, nofun⟩
    | some φ =>
      exact (J.opn hc hB po.1 (cx.mono ex) (pr.mono ex) a1 fresh).ask fun _ w' q =>
        .ret ⟨po.trans q, ⟨rfl, (cx.mono ex).mono q.2.1, rfl, (pr.mono ex).mono q.2.1⟩, nofun⟩

def After (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) {σ : Type} (w : Wd Pt Pb In Sl X O HX HY σ)
    (i : Pt) (s s' : Phs Pt Pb In Sl X O) (w' : Wd Pt Pb In Sl X O HX HY σ) : Prop :=
  Post Γ P Z B w (fun j r => j = i ∧ (Γ.once = true → s' (r.lab.1, none) ≠ .idle)) w' ∧ (∀ n, Good Γ P Z w' i n (s' n)) ∧
    ∀ n, s n ≠ .idle → s' n ≠ .idle
theorem After.same {σ : Type} {w w' : Wd Pt Pb In Sl X O HX HY σ} {i s} (g : ∀ n, Good Γ P Z w i n (s n))
    (p : Post Γ P Z B w (fun _ _ => False) w') : After Γ P Z B w i s s w' := ⟨p.imp nofun, fun n => (g n).mono p.2.1, fun _ x => x⟩
theorem After.put {σ : Type} {w w' : Wd Pt Pb In Sl X O HX HY σ} {i s n x} (g : ∀ n, Good Γ P Z w i n (s n))
    (p : Post Γ P Z B w (fun j r => j = i ∧ (Γ.once = true → (r.lab.1, none) = n)) w') (gx : Good Γ P Z w' i n x) (ne : x ≠ .idle) :
    After Γ P Z B w i s (put s n x) w' :=
  ⟨p.imp fun _ _ y => ⟨y.1, fun o => by rw [y.2 o, put_self]; exact ne⟩,
   fun k => by
    by_cases c : k = n
    · subst c; rw [put_self]; exact gx
    · rw [put_ne _ _ c]; exact (g k).mono p.2.1,
   fun k y => by
    by_cases c : k = n
    · subst c; rw [put_self]; exact ne
    · rw [put_ne _ _ c]; exact y⟩
theorem J.party (hc : B.cor = P.cor) (hB : BoxPar.Reads B) (h : Inv Γ P Z B w) {i n l s} (hl : l ⊆ w.2.1.appr) (g : ∀ k, Good Γ P Z w i k (s k))
    (st : Γ.once = true → Z.res i = false → ∀ r v, (i, r, v) ∈ w.1.log → r.lab.2.2 = 1 → s (r.lab.1, none) ≠ .idle) (x : Act Pt Sl In) :
    J Γ P Z B uY S w (party Γ P.ok Z i n l s x) (After Γ P Z B w i s) := by
  cases x with
  | begin a W m =>
    have nm : Γ.once = true → Γ.name a m = (a, none) := fun o => by simp [Prg.name, o]
    rw [Sum.party]; split
    · next idle =>
      refine (J.infos hB i _ h).bind fun o w' ⟨po, lg, hp⟩ => ?_
      cases o with
      | none => exact .ret (.same g po)
      | some p =>
        dsimp only; split
        · next c =>
          obtain ⟨p1, p2⟩ := hp p rfl
          exact (J.advance hc hB po.1 ⟨p1, p2, c.1, c.2.1, c.2.2.1, approved_mono (fun _ y => po.2.1.appr (hl y)) c.2.2.2⟩ (.inl rfl)
            fun _ o r0 r v y z e => st o r0 r v (lg ▸ y) z (by rw [e, ← nm o]; exact idle)).map fun x w'' ⟨q, gx, ne⟩ =>
              .put g ((po.trans q).imp fun _ _ y => ⟨y.1, fun o => by rw [y.2.1, nm o]⟩) gx ne
        · exact .ret (.same g po)
    · exact .ret (.same g (.refl h))
  | next a m =>
    rw [Sum.party]; split
    · next p m' vs r e =>
      have gd := g (Γ.name a m); rw [e] at gd
      obtain ⟨nm, cx, el, pr⟩ := gd
      refine (J.get h i n r).ask fun x w' ⟨e1, e2⟩ => ?_
      subst e1
      rcases e2 with rfl | ⟨rfl, -, -, u, hu, uk⟩
      · exact .ret (.same g (.refl h))
      · rw [el] at hu uk
        have pr' : Prior Γ w' a m' (vs ++ [r.fn (w'.2.1.c.val B.x0)]) := by
          refine .inr ⟨u, hu, ?_⟩
          have pre : vs <+: u := pr.elim (fun z => z ▸ List.nil_prefix) fun ⟨u', y, z⟩ => by cases hu.symm.trans y; exact z
          obtain ⟨z, rfl⟩ := pre
          cases z with
          | nil => simp at uk
          | cons y z => simp at uk; subst uk; exact ⟨z, by simp⟩
        exact (J.advance hc hB h cx pr' fun z => by simp at z).map fun x w'' ⟨q, gx, ne⟩ =>
          .put g (q.imp fun _ _ y => by simp at y) (nm ▸ gx) ne
    · exact .ret (.same g (.refl h))

end Frm.Late.Sum
