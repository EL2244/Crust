import Frm.LateTop
namespace Frm.Late
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C : Type}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {P P' : Pol Pt} {Z : Par Pt} {B : BoxPar Pt X O} {uY : List HY} {S : Src Pt Pb X A C}

theorem hon_le (hB : BoxPar.Reads B) (a b q) (h : Rel Γ P P' Z B a b) (f : _ × LS Pt Pb In Sl X O HX HY S.σ → Rat)
    (f' : _ × IS Pt Pb In Sl X O HX HY S.σ → Rat) (hf : ∀ x t t', Rel Γ P P' Z B t t' → f (x, t) ≤ f' (x, t')) :
    ((RR Γ P Z B uY S).hon a q).E f ≤ ((II Γ P P' Z B uY S).hon b q).E f' := by
  obtain ⟨⟨ps, t⟩, e, s, τ⟩ := b
  obtain ⟨rfl, h⟩ := h
  refine le2 (rhon (aps e, ps) (real (t, (e, (s, τ)))) q f) (ihon (ps, t) e s τ q f') ?_
  cases q with
  | hash x =>
    have l : ∀ G, ((inR (call x)).run (rst Z B uY S) (real (t, (e, (s, τ))))).E G =
        ((call x).run (lazy uY) τ).E fun r => G (r.1, real (t, (e, (s, r.2)))) := fun G =>
      E_inR (st := rst Z B uY S) (s1 := lazy uY) (fun τ => real (t, (e, (s, τ)))) (fun _ _ _ => E_map _ _ _) _ τ G
    simp only [run, exec, E_run_map, l, low_inR, E_call]
    exact E_mono_supp fun r hr => hf _ _ ((ps, t), (e, (s, r.2))) ⟨rfl, h.quiet hB (ext_τ _ _ _ _ (Run.lazy_ext hr).2) rfl rfl rfl rfl⟩
  | approve x =>
    simp only [run, exec, E_ret]
    refine hf _ _ ((ps, t), ({ e with appr := x :: e.appr }, (s, τ))) ⟨?_, h.quiet hB ⟨fun _ y => y, fun _ _ y => y, fun _ y => y,
      fun _ _ y => y, fun _ y => List.mem_cons_of_mem _ y, fun _ _ _ y => ⟨_, y, List.prefix_refl _⟩⟩ rfl rfl rfl rfl⟩
    have : put (aps e) x.1 (x :: aps e x.1) = aps { e with appr := x :: e.appr } := funext fun i => by
      unfold put aps; split
      · next c => subst c; simp
      · next c => simp [Ne.symm c]
    rw [this]; rfl
  | key i =>
    simp only [run, exec, E_ask, E_ret, E_run_map, low_inL, real]
    rw [rst_box _ _ _ _ (.info i 0) (.info i 0) rfl]
    simp only [box, SB'.box, E_run_map, E_read1]
    refine E_mono _ fun r => hf _ _ ((ps, t), ({ e with c := (rd e i 0 r.1).c }, (r.2, τ))) ⟨rfl, h.quiet hB
      ⟨fun _ y => y, (grew_rd e i 0 _).c, fun _ y => y, fun _ _ y => y, fun _ y => y, fun _ _ _ y => ⟨_, y, List.prefix_refl _⟩⟩ rfl rfl rfl rfl⟩

theorem act_le (hc : B.cor = P.cor) (hB : BoxPar.Reads B) (hM : Meets Γ P Z) (hP : Counts Γ.once In P P' Z) {ps t e s τ}
    (h : Top Γ P P' Z B ps (t, (e, (s, τ)))) {i n} (run : Runs P.cor Z.res i n) (x) (f : Phs Pt Pb In Sl X O × _ → Rat) (f')
    (hf : ∀ y w, Top Γ P P' Z B (put ps (i, n) y) w → w.2.1.appr = e.appr → f (y, real w) ≤ f' (y, w)) (h0 : ∀ r, 0 ≤ f' r) :
    ((party Γ P.ok Z i n (aps e i) (ps (i, n)) x).run (rst Z B uY S) (real (t, (e, (s, τ))))).E f ≤
      ((party Γ P.ok Z i n (aps e i) (ps (i, n)) x).run (ist Γ P' B uY S) (t, (e, (s, τ)))).E f' := by
  refine J.party hc hB hM hP h.inv run.1 (fun _ y => (List.mem_filter.1 y).1) (h.good i n) (fun r0 r v y z => ?_) x f f'
    (fun y w ⟨po, g, ne⟩ => hf y w ⟨po.1, fun j k l => ?_, fun j r v rj a z => ?_⟩ po.2.2.1) h0
  · obtain rfl : n = 0 := run.2.resolve_left (by simp [r0]); exact h.steady i r v r0 y z
  · by_cases c : (j, k) = (i, n)
    · cases c; rw [put_self]; exact g l
    · rw [put_ne _ _ c]; exact (h.good j k l).mono po.2.1
  · rcases po.2.2.2 j r v a z with b | ⟨rfl, b⟩
    · by_cases c : (j, 0) = (i, n)
      · cases c; rw [put_self]; exact ne _ (h.steady _ r v rj b z)
      · rw [put_ne _ _ c]; exact h.steady j r v rj b z
    · obtain rfl : n = 0 := run.2.resolve_left (by simp [rj]); rw [put_self]; exact b

theorem adv_le (hc : B.cor = P.cor) (hB : BoxPar.Reads B) (hM : Meets Γ P Z) (hP : Counts Γ.once In P P' Z) (a b q) (h : Rel Γ P P' Z B a b)
    (f : OutC Pt In Sl X O HY C × LS Pt Pb In Sl X O HX HY S.σ → Rat) (f' : _ × IS Pt Pb In Sl X O HX HY S.σ → Rat)
    (hf : ∀ x t t', Rel Γ P P' Z B t t' → f (x, t) ≤ f' (x, t')) (h0 : ∀ r, 0 ≤ f' r) :
    ((RR Γ P Z B uY S).adv a q).E f ≤ ((II Γ P P' Z B uY S).adv b q).E f' := by
  obtain ⟨⟨ps, t⟩, e, s, τ⟩ := b
  obtain ⟨rfl, h⟩ := h
  refine Rat.le_trans ?_ (le_of_eq' (iadv (ps, t) e s τ q f').symm)
  rcases q with (⟨i, n, x⟩ | ⟨i, n, n'⟩) | (l | (q | q)) | x
  · refine Rat.le_trans (le_of_eq' (radv_ev (aps e, ps) f (real (t, (e, (s, τ)))) _)) ?_
    simp only [run, sim]
    split
    · next c =>
      rw [E_run_map, E_ask, iad_net]
      simp only [exec, E_ret, E_run_map]
      refine Rat.le_trans (act_le hc hB hM hP h c x _ (fun r => f' (.inl (), ((put ps (i, n) r.1, r.2.1), r.2.2))) (fun y w a z => ?_)
        fun _ => h0 _) (le_of_eq' (E_run_via _ _ _ _ _ fun r => f' (.inl (), ((put ps (i, n) r.1, r.2.1), r.2.2))).symm)
      exact hf _ _ ((_, w.1), w.2) ⟨by rw [show aps w.2.1 = aps e from funext fun _ => by rw [aps, aps, z]], a⟩
    · rw [E_ret, E_ret]; exact hf _ _ ((ps, t), (e, (s, τ))) ⟨rfl, h⟩
  · refine Rat.le_trans (le_of_eq' (radv_ev (aps e, ps) f (real (t, (e, (s, τ)))) _)) ?_
    simp only [run, sim, E_ret]
    refine hf _ _ ((copied Z.res ps i n n', t), (e, (s, τ))) ⟨rfl, h.inv, fun j k l => ?_, fun j r v rj a z => ?_⟩
    · dsimp only; unfold copied; split
      · by_cases c : (j, k) = (i, n')
        · cases c; rw [put_self]; exact h.good _ _ _
        · rw [put_ne _ _ c]; exact h.good _ _ _
      · exact h.good _ _ _
    · dsimp only; unfold copied; split
      · next c => rw [put_ne _ _ fun y => by cases y; rw [rj] at c; cases c]; exact h.steady j r v rj a z
      · exact h.steady j r v rj a z
  · refine Rat.le_trans (le_of_eq' (radv_dl s τ (aps e, ps) t.dl (t.box e.c) f l)) ?_
    simp only [sim, E_ret]
    exact hf _ _ ((ps, { t with dl := l }), (e, (s, τ))) ⟨rfl, h.quiet hB ⟨fun _ y => y, fun _ _ y => y, fun _ y => y, fun _ _ y => y,
      fun _ y => y, fun _ _ _ y => ⟨_, y, List.prefix_refl _⟩⟩ rfl rfl rfl rfl⟩
  · refine Rat.le_trans (le_of_eq' (radv_q s τ (aps e, ps) t.dl (t.box e.c) f q)) ?_
    cases q with
    | log => simp only [qbox, sim, E_ret]; exact hf _ _ ((ps, t), (e, (s, τ))) ⟨rfl, h⟩
    | allow i r V =>
      simp only [qbox, sim]
      by_cases c : Arrives (Pb := Pb) B.cor Z.quo (t.box fun _ => none) i r V
      · rw [if_pos c, if_pos (show Arrives B.cor Z.quo (t.box e.c) i r V from c), E_ret, E_ret]
        refine hf _ _ ((ps, { t with allowed := (i, r) :: t.allowed }), (e, (s, τ))) ⟨rfl, ⟨h.inv.vs, h.inv.log, fun j r' y => ?_,
          h.inv.echo, h.inv.one, h.inv.step, h.inv.line⟩, fun j k l => (h.good j k l).mono ⟨fun _ y => y, fun _ _ y => y, fun _ y => y,
          fun _ _ y => y, fun _ y => y, fun _ _ _ y => ⟨_, y, List.prefix_refl _⟩⟩, h.steady⟩
        rcases List.mem_cons.1 y with y | y
        · cases y; exact ⟨V, c.1, c.2.1, c.2.2.1, c.2.2.2.1, fun j b d => c.2.2.2.2 j b (hc ▸ d)⟩
        · exact h.inv.allow j r' y
      · rw [if_neg c, if_neg (show ¬ Arrives B.cor Z.quo (t.box e.c) i r V from c), E_ret, E_ret]
        exact hf _ _ ((ps, t), (e, (s, τ))) ⟨rfl, h⟩
  · refine Rat.le_trans (le_of_eq' (radv_src s τ (aps e, ps) t.dl (t.box e.c) f q)) ?_
    simp only [sim, E_ask, iad_src, E_ret]
    exact E_mono _ fun r => hf _ _ ((ps, t), (e, (r.2, τ))) ⟨rfl, h.quiet hB (ext_τ _ _ _ _ fun _ _ y => y) rfl rfl rfl rfl⟩
  · refine Rat.le_trans (le_of_eq' (radv_hash s τ (aps e, ps) t.dl (t.box e.c) f x)) ?_
    simp only [sim, E_ask, iad_hash, E_ret]
    exact E_mono_supp fun r hr => hf _ _ ((ps, t), (e, (s, r.2))) ⟨rfl, h.quiet hB (ext_τ _ _ _ _ (Run.lazy_ext hr).2) rfl rfl rfl rfl⟩

theorem rinit (f : LS Pt Pb In Sl X O HX HY S.σ → Rat) : (RR Γ P Z B uY S).init.E f =
    S.init.E fun s => f ((fun _ => [], fun _ _ => .idle), (([], (⟨fun _ => none, [], []⟩, s)), [])) :=
  (on_init ((proc.on ((qbox B Z.quo).on S)).par (oracle uY)) (run Γ P Z) f).trans ((par_init (proc.on ((qbox B Z.quo).on S)) (oracle uY) _).trans ((on_init ((qbox B Z.quo).on S) proc _).trans
    ((on_init S (qbox B Z.quo) _).trans (E_congr _ fun _ => E_pure _ _))))
theorem iinit (f : IS Pt Pb In Sl X O HX HY S.σ → Rat) : (II Γ P P' Z B uY S).init.E f =
    S.init.E fun s => f ((fun _ _ => .idle, {}), ({}, (s, []))) :=
  (simu_init (ideal Γ P' B.x0 uY S) (sim Γ P Z B A C) f).trans ((on_init (S.par (oracle uY)) (exec Γ P' B.x0) _).trans
    ((par_init S (oracle uY) _).trans (E_congr _ fun _ => E_pure _ _)))

/-- **Late signer sets, resets and quorum delivery, for every program.** -/
theorem quorum_realizes (Γ : Prg Pt Pb In Sl X O HX HY) (P P' : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor)
    (hB : BoxPar.Reads B) (hM : Meets Γ P Z) (hP : Counts Γ.once In P P' Z) (uY : List HY) (S : Src Pt Pb X A C) :
    Realizes 0 (scheme Γ P Z uY ((qbox B Z.quo).on S)) (sim Γ P Z B A C) (ideal Γ P' B.x0 uY S) :=
  Le.of_sim (R := RR Γ P Z B uY S) (R' := II Γ P P' Z B uY S) (Rel Γ P P' Z B) (fun f f' hf _ => le2 (rinit f) (iinit f')
      (E_mono _ fun s => hf _ ((fun _ _ => .idle, {}), ({}, (s, []))) ⟨rfl, ⟨fun _ => rfl, nofun, nofun, nofun, nofun, nofun, nofun⟩,
        fun _ _ _ => trivial, nofun⟩))
    (fun a b q h f f' hf _ => hon_le hB a b q h f f' hf) fun a b q h f f' hf h0 => adv_le hc hB hM hP a b q h f f' hf h0

end Frm.Late
