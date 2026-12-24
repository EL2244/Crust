import Frm.LateSumStep
namespace Frm.Late.Sum
open Skel Skel.Prog Skel.Dist Comp Classical
open Frm.Ad (All)
open Frm.Ad.W (Shown mbox)
variable {Pt Pb In Sl X O HX HY A C A' C' : Type} {δ : Rat} {sum : Lab Sl In → Bool}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {Z : Par Pt} {B : BoxPar Pt X O} {uY : List HY} {S : Src Pt Pb X A C}

structure Top (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) {σ : Type}
    (ps : Procs Pt Pb In Sl X O) (w : Wd Pt Pb In Sl X O HX HY σ) : Prop where
  inv : Inv Γ P Z B w
  good : ∀ i n k, Good Γ P Z w i k (ps (i, n) k)
  steady : ∀ j r v, Γ.once = true → Z.res j = false → (j, r, v) ∈ w.1.log → r.lab.2.2 = 1 → ps (j, 0) (r.lab.1, none) ≠ .idle
theorem Top.of {σ : Type} {ps} {w w' : Wd Pt Pb In Sl X O HX HY σ} (h : Top Γ P Z B ps w) (i : Inv Γ P Z B w') (e : Ext w w')
    (l : w'.1.log = w.1.log) : Top Γ P Z B ps w' := ⟨i, fun i n k => (h.good i n k).mono e, by rw [l]; exact h.steady⟩
theorem Top.quiet {σ : Type} {ps} {w w' : Wd Pt Pb In Sl X O HX HY σ} (hB : BoxPar.Reads B) (h : Top Γ P Z B ps w) (e : Ext w w')
    (l : w'.1.log = w.1.log) (a : w'.1.allowed = w.1.allowed) (v : w'.1.vs = w.1.vs) (p : w'.2.1.ph = w.2.1.ph) :
    Top Γ P Z B ps w' := h.of (h.inv.quiet hB e l a v p) e l
def Rel (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) {σ : Type} (a : LS Pt Pb In Sl X O HX HY σ)
    (b : IS Pt Pb In Sl X O HX HY σ) : Prop :=
  ∃ t, b.1.2 = blank Γ t ∧ a = ((aps b.2.1, b.1.1), real (t, b.2)) ∧ Top Γ P Z B b.1.1 (t, b.2)
noncomputable abbrev RR (sum : Lab Sl In → Bool) (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O)
    (uY : List HY) (S : Src Pt Pb X A C) := scheme Γ P Z uY ((mbox sum B).on S)
noncomputable abbrev II (sum : Lab Sl In → Bool) (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O)
    (uY : List HY) (S : Src Pt Pb X A C) := (sim sum Γ P Z B A C).on (ideal Γ P B.x0 uY S)
theorem mem_blank {t : SB' Pt In Sl X O} {j r} : (∃ v, (j, r, v) ∈ (blank Γ t).log) ↔ ∃ v, (j, r, v) ∈ t.log :=
  ⟨fun ⟨_, h⟩ => by obtain ⟨⟨_, _, y⟩, a, e⟩ := List.mem_map.1 h; cases e; exact ⟨y, a⟩, fun ⟨_, a⟩ => ⟨_, List.mem_map.2 ⟨_, a, rfl⟩⟩⟩

theorem hon_le (hB : BoxPar.Reads B) (a b q) (h : Rel Γ P Z B a b) (f : _ × LS Pt Pb In Sl X O HX HY S.σ → Rat)
    (f' : _ × IS Pt Pb In Sl X O HX HY S.σ → Rat) (hf : ∀ x t t', Rel Γ P Z B t t' → f (x, t) ≤ f' (x, t')) :
    ((RR sum Γ P Z B uY S).hon a q).E f ≤ ((II sum Γ P Z B uY S).hon b q).E f' := by
  obtain ⟨⟨ps, _⟩, e, s, τ⟩ := b
  obtain ⟨t, rfl, rfl, h⟩ := h
  refine le2 (rhon (Γ := Γ) (P := P) (Z := Z) (uY := uY) (aps e, ps) (real (t, (e, (s, τ)))) q f)
    (ihon (P := P) (Z := Z) (ps, blank Γ t) e s τ q f') ?_
  cases q with
  | hash x =>
    have l : ∀ G, ((inR (call x)).run (rst Z B uY S) (real (t, (e, (s, τ))))).E G =
        ((call x).run (lazy uY) τ).E fun r => G (r.1, real (t, (e, (s, r.2)))) := fun G =>
      E_inR (st := rst Z B uY S) (s1 := lazy uY) (fun τ => real (t, (e, (s, τ)))) (fun _ _ _ => E_map _ _ _) _ τ G
    simp only [Late.run, exec, E_run_map, l, low_inR, E_call]
    exact E_mono_supp fun r hr => hf _ _ ((ps, blank Γ t), (e, (s, r.2)))
      ⟨t, rfl, rfl, h.quiet hB (ext_τ _ _ _ _ (Run.lazy_ext hr).2) rfl rfl rfl rfl⟩
  | approve x =>
    simp only [Late.run, exec, E_ret]
    refine hf _ _ ((ps, blank Γ t), ({ e with appr := x :: e.appr }, (s, τ))) ⟨t, rfl, ?_, h.quiet hB ⟨fun _ y => y, fun _ _ y => y,
      fun _ y => y, fun _ _ y => y, fun _ y => List.mem_cons_of_mem _ y, fun _ _ _ y => ⟨_, y, List.prefix_refl _⟩⟩ rfl rfl rfl rfl⟩
    have : put (aps e) x.1 (x :: aps e x.1) = aps { e with appr := x :: e.appr } := funext fun i => by
      unfold put aps; split
      · next c => subst c; simp
      · next c => simp [Ne.symm c]
    rw [this]; rfl
  | key i =>
    simp only [Late.run, exec, E_ask, E_ret, E_run_map, low_inL, real]
    rw [rst_box _ _ _ _ (.info i 0) (.info i 0) rfl]
    simp only [box, SB'.box, E_run_map, E_read1]
    refine E_mono _ fun r => hf _ _ ((ps, blank Γ t), ({ e with c := (rd e i 0 r.1).c }, (r.2, τ))) ⟨t, rfl, rfl, h.quiet hB
      ⟨fun _ y => y, (grew_rd e i 0 _).c, fun _ y => y, fun _ _ y => y, fun _ y => y, fun _ _ _ y => ⟨_, y, List.prefix_refl _⟩⟩ rfl rfl rfl rfl⟩

theorem adv_le (h1 : Γ.once = true → ∀ a m, sum (a, m, 1) = true) (hc : B.cor = P.cor) (hB : BoxPar.Reads B) (hq : Z.quo = whole)
    (hM : Meets Γ P Z) (a b q) (h : Rel Γ P Z B a b)
    (f : OutC Pt In Sl X O HY C × LS Pt Pb In Sl X O HX HY S.σ → Rat) (f' : _ × IS Pt Pb In Sl X O HX HY S.σ → Rat)
    (hf : ∀ x t t', Rel Γ P Z B t t' → f (x, t) ≤ f' (x, t')) (h0 : ∀ r, 0 ≤ f' r) :
    ((RR sum Γ P Z B uY S).adv a q).E f ≤ ((II sum Γ P Z B uY S).adv b q).E f' := by
  obtain ⟨⟨ps, _⟩, e, s, τ⟩ := b
  obtain ⟨t, rfl, rfl, h⟩ := h
  let M := (mbox sum B).on S
  let U := (proc.on M).par (oracle (HX := HX) uY)
  have same : Rel Γ P Z B ((aps e, ps), real (t, (e, (s, τ)))) ((ps, blank Γ t), (e, (s, τ))) := ⟨t, rfl, rfl, h⟩
  refine Rat.le_trans ?_ (le_of_eq' (E_wrap (sim sum Γ P Z B A C).step (iad Γ P B uY S) (ps, blank Γ t) (e, (s, τ)) q f').symm)
  rcases q with q | (l | (q | q)) | x
  · have ev : ((RR sum Γ P Z B uY S).adv ((aps e, ps), real (t, (e, (s, τ)))) (.inl q)).E f =
        (((run Γ P Z).net (aps e, ps) q).run (rst Z B uY S) (real (t, (e, (s, τ))))).E fun r => f (.inl r.1.1, (r.1.2, r.2)) :=
      on_advL U (run Γ P Z) (aps e, ps) (real (t, (e, (s, τ)))) q f
    refine Rat.le_trans (le_of_eq' ev) ?_
    cases q with
    | act i n x =>
      simp only [run, sim]
      split
      · next c =>
        rw [E_run_map, E_ask, iad_net]
        simp only [exec, E_ret, E_run_map]
        refine Rat.le_trans (J.party (n := n) hc hB h.inv (fun _ y => (List.mem_filter.1 y).1) (h.good i n) (fun o r0 r v y z => ?_) x _
          (fun r => f' (.inl (), ((put ps (i, n) r.1, r.2.1), r.2.2))) (fun y w ⟨po, g, ne⟩ => ?_) fun _ => h0 _)
          (le_of_eq' (E_run_via _ _ _ _ _ fun r => f' (.inl (), ((put ps (i, n) r.1, r.2.1), r.2.2))).symm)
        · obtain rfl : n = 0 := c.2.resolve_left (by simp [r0]); exact h.steady i r v o r0 y z
        · refine hf _ _ ((_, blank Γ w.1), w.2) ⟨w.1, rfl, by
            rw [show aps w.2.1 = aps e from funext fun _ => by rw [aps, aps, po.2.2.1]], po.1, fun j k l => ?_, fun j r v o rj a z => ?_⟩
          · by_cases c : (j, k) = (i, n)
            · cases c; dsimp only; rw [put_self]; exact g l
            · dsimp only; rw [put_ne _ _ c]; exact (h.good j k l).mono po.2.1
          · dsimp only
            rcases po.2.2.2 j r v a z with b | ⟨rfl, b⟩
            · by_cases c : (j, 0) = (i, n)
              · cases c; rw [put_self]; exact ne _ (h.steady _ r v o rj b z)
              · rw [put_ne _ _ c]; exact h.steady j r v o rj b z
            · obtain rfl : n = 0 := c.2.resolve_left (by simp [rj]); rw [put_self]; exact b o
      · rw [E_ret, E_ret]; exact hf _ _ _ same
    | copy i n n' =>
      simp only [run, sim, E_ret]
      refine hf _ _ ((copied Z.res ps i n n', blank Γ t), (e, (s, τ))) ⟨t, rfl, rfl, h.inv, fun j k l => ?_, fun j r v o rj a z => ?_⟩
      · dsimp only; unfold copied; split
        · by_cases c : (j, k) = (i, n')
          · cases c; rw [put_self]; exact h.good _ _ _
          · rw [put_ne _ _ c]; exact h.good _ _ _
        · exact h.good _ _ _
      · dsimp only; unfold copied; split
        · next c => rw [put_ne _ _ fun y => by cases y; rw [rj] at c; cases c]; exact h.steady j r v o rj a z
        · exact h.steady j r v o rj a z
  · refine Rat.le_trans (le_of_eq' ((on_advR U (run Γ P Z) (aps e, ps) _ _ f).trans ((padv_l (proc.on M) (oracle uY) _ τ _ _).trans
      ((on_advL M proc t.dl (t.box e.c, s) l _).trans (E_ret _ _ _ _))))) ?_
    simp only [sim, E_ret]
    exact hf _ _ ((ps, blank Γ { t with dl := l }), (e, (s, τ))) ⟨_, rfl, rfl, h.quiet hB ⟨fun _ y => y, fun _ _ y => y, fun _ y => y,
      fun _ _ y => y, fun _ y => y, fun _ _ _ y => ⟨_, y, List.prefix_refl _⟩⟩ rfl rfl rfl rfl⟩
  · refine Rat.le_trans (le_of_eq' ((on_advR U (run Γ P Z) (aps e, ps) _ _ f).trans ((padv_l (proc.on M) (oracle uY) _ τ _ _).trans
      ((on_advR M proc t.dl (t.box e.c, s) _ _).trans (on_advL S (mbox sum B) (t.box e.c) s q _))))) ?_
    have all : ∀ r, All B.cor (blank Γ t).log r ↔ All P.cor t.log r := fun r => by unfold All; simp only [mem_blank, hc]
    cases q with
    | log =>
      simp only [mbox, Ad.vbox, sim, E_ret, blank, SB'.box, List.map_map]; exact hf _ _ _ same
    | allow i r =>
      simp only [mbox, Ad.vbox, sim, mem_blank, all]
      by_cases c : (∃ v, (i, r, v) ∈ t.log) ∧ All P.cor t.log r
      · obtain ⟨v, lg⟩ := c.1
        obtain ⟨vs', ph', I, ex, kn, ev⟩ := fetch (uY := uY) hq hB hM h.inv lg fun _ _ => c.2
        rw [if_pos c, if_pos (show (t.box e.c).Asked i r ∧ All B.cor (t.box e.c).log r from ⟨c.1, hc ▸ c.2⟩), E_ret, E_run_map]
        refine le2 rfl (ev _) (hf _ _ ((ps, blank Γ { t with vs := vs', allowed := (i, r) :: t.allowed }), ({ e with ph := ph' }, (s, τ)))
          ⟨_, rfl, rfl, h.of ⟨I.vs, I.log, fun j r' y => ?_, I.one, I.line⟩ ⟨ex.1, ex.2, ex.3, ex.4, ex.5, ex.6⟩ rfl⟩)
        rcases List.mem_cons.1 y with y | y
        · cases y; exact kn
        · exact I.allow j r' y
      · rw [if_neg c, if_neg (show ¬ ((t.box e.c).Asked i r ∧ All B.cor (t.box e.c).log r) from fun x => c ⟨x.1, hc ▸ x.2⟩), E_ret, E_ret]
        exact hf _ _ _ same
    | look r =>
      have sh : Shown sum B.cor (blank Γ t).log r ↔ Shown sum P.cor t.log r := by unfold Shown; rw [all]; simp only [mem_blank, hc]
      simp only [mbox, sim, sh, E_ret, SB'.box]
      rw [hc]
      by_cases c : Shown sum P.cor t.log r
      · have : ∃ j v, (j, r, v) ∈ t.log ∧ (Γ.once = true → r.lab.2.2 = 1 → All P.cor t.log r) := by
          unfold Shown at c; split at c
          · obtain ⟨j, a, b⟩ := c.2; obtain ⟨v, y⟩ := c.1 j a b; exact ⟨j, v, y, fun _ _ => c⟩
          · next ns =>
            obtain ⟨j, -, -, v, y⟩ := c
            exact ⟨j, v, y, fun o z => absurd (by rw [show r.lab = (r.lab.1, r.lab.2.1, 1) from by rw [← z]]; exact h1 o _ _) ns⟩
        obtain ⟨j, v, lg, fi⟩ := this
        obtain ⟨vs', ph', I, ex, -, ev⟩ := fetch (uY := uY) hq hB hM h.inv lg fi
        rw [if_pos c, if_pos c, E_run_map]
        exact le2 rfl (ev _) (hf _ _ ((ps, blank Γ { t with vs := vs' }), ({ e with ph := ph' }, (s, τ))) ⟨_, rfl, rfl, h.of I ex rfl⟩)
      · rw [if_neg c, if_neg c, E_ret]; exact hf _ _ _ same
  · refine Rat.le_trans (le_of_eq' ((on_advR U (run Γ P Z) (aps e, ps) _ _ f).trans ((padv_l (proc.on M) (oracle uY) _ τ _ _).trans
      ((on_advR M proc t.dl (t.box e.c, s) _ _).trans (on_advR S (mbox sum B) (t.box e.c) s q _))))) ?_
    simp only [sim, E_ask, iad_src, E_ret]
    exact E_mono _ fun r => hf _ _ ((ps, blank Γ t), (e, (r.2, τ))) ⟨t, rfl, rfl, h.quiet hB (ext_τ _ _ _ _ fun _ _ y => y) rfl rfl rfl rfl⟩
  · refine Rat.le_trans (le_of_eq' ((on_advR U (run Γ P Z) (aps e, ps) _ _ f).trans
      (padv_r (proc.on M) (oracle uY) (t.dl, (t.box e.c, s)) τ x _))) ?_
    simp only [sim, E_ask, iad_hash, E_ret]
    exact E_mono_supp fun r hr => hf _ _ ((ps, blank Γ t), (e, (s, r.2)))
      ⟨t, rfl, rfl, h.quiet hB (ext_τ _ _ _ _ (Run.lazy_ext hr).2) rfl rfl rfl rfl⟩

variable (sum Γ P Z B) (h1 : Γ.once = true → ∀ a m, sum (a, m, 1) = true) (hc : B.cor = P.cor) (hB : BoxPar.Reads B) (hq : Z.quo = whole)
  (hM : Meets Γ P Z) (uY)
include h1 hc hB hq hM
/-- **Late signer sets and resets with a sum in place of the echo**, for every program with `Z.quo = whole` whose one-shot labels are all summed. -/
theorem sum_realizes (S : Src Pt Pb X A C) :
    Realizes 0 (scheme Γ P Z uY ((mbox sum B).on S)) (sim sum Γ P Z B A C) (ideal Γ P B.x0 uY S) :=
  Le.of_sim (R := RR sum Γ P Z B uY S) (R' := II sum Γ P Z B uY S) (Rel Γ P Z B)
    (fun f f' hf _ => le2 (rinit (Γ := Γ) (P := P) (Z := Z) (B := B) (uY := uY) f) (iinit (P := P) (Z := Z) f')
      (E_mono _ fun s => hf _ ((fun _ _ => .idle, {}), ({}, (s, []))) ⟨{}, rfl, rfl, ⟨fun _ => rfl, nofun, nofun, nofun, nofun⟩,
        fun _ _ _ => trivial, nofun⟩))
    (fun a b q h f f' hf _ => hon_le hB a b q h f f' hf) fun a b q h f f' hf h0 => adv_le h1 hc hB hq hM a b q h f f' hf h0
/-- The same on any MPC layer for verified sums and openings. -/
theorem sum_engine {S : Src Pt Pb X A C} {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {σ} (h : Realizes δ R σ ((mbox sum B).on S)) :
    Realizes δ (scheme Γ P Z uY R)
      ((((σ.right (Dl Pt (Lab Sl In) X O) Unit).left HX HY).right (Ev Pt Sl In) Unit).comp (sim sum Γ P Z B A C)) (ideal Γ P B.x0 uY S) :=
  (((h.under proc).parL (oracle uY)).serial (run Γ P Z) (sum_realizes sum Γ P Z B uY h1 hc hB hq hM S)).mono (le_of_eq' (Rat.add_zero δ))

end Frm.Late.Sum
