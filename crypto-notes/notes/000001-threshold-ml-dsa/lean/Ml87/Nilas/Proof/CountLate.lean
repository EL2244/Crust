import Ml87.Nilas.Proof.CountStep
import Ml87.Nilas.Proof.CountDesk
import Ml87.Nilas.Proof.LeakTop
-- A copy of `Nilas.Proof.CountLate` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The verdicts, and `FromLate` -/
noncomputable section
namespace Nilas.Count
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan Nilas.Steps Nilas.Leak
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {g : Table P I} {u : ℕ} {X : ℕ → ℕ → Prop}
  {s : Held P I} {c : VBox P U} {d : Desk P I} {st : ShortLived.State (signer P)} {D : Finset ℕ}

theorem noDraw_verdictFew (out : Output I) (s : Held P I) : NoDraw (verdictFew P I U {u} out s) := by
  have hh (y) : NoDraw (hashH (IK := I.PK) (b := P.b) y) := noDraw_call _
  exact noDraw_map _ (noDraw_bind (noDraw_bind (noDraw_mapM fun sg => (noDraw_accepts hh ..).2) fun _ => trivial) fun _ =>
    noDraw_bind (noDraw_certVouch _ _) fun v => noDraw_bind (noDraw_mapM fun sg => noDraw_map _ (noDraw_accepts hh ..).1)
      fun _ => noDraw_bind (noDraw_bind (noDraw_digest _ _) fun _ => trivial) fun _ => trivial)
theorem few_facts (o : (x : Point I.PK P.b) → x.Ans) {out} (h : eval o (verdictFew P I U {u} out s) = true) :
    let pk := out.c.pk s.1.1; let m := formatted out.ctx out.M; let v : Vouch := ⟨o (.list out.L), out.c.S, pk, out.c.terms⟩
    (∀ sg ∈ out.sigs, eval o (accepts hashH 75 pk m sg)) ∧ (out.sigs.map fun sg => (eval o (recompute hashH pk m sg)).2.1).Nodup ∧
      Alive s.1.1 s.2 v (tried · (muAt o pk m) < out.sigs.length) u := by
  simp only [verdictFew, passesIf, tests, amongFew, muOf, eval_bind, eval_mapM, eval_map, eval_pure, eval_mu, certVouch, Nilas.G,
    eval_call, decide_eq_true_iff] at h
  obtain ⟨k, -, nd, -, _, e, win⟩ := h
  cases mem_singleton.1 e
  exact ⟨fun sg hs => k.2.2.2 _ (List.mem_map_of_mem hs), nd, win⟩
theorem core_winsN (h : Match g X u s c d st) (K : Kept u d st.sessions D) {out : Output I}
    (w : eval (seen g c.cells) (verdictFew P I U {u} out s) = true) :
    fixed (hashAt g) (coreLastN P (formatted out.ctx out.M, out.sigs) ((s.1.1, st), D)) true = 1 := by
  obtain ⟨acc, nd, r, hr, -, hv, few⟩ := few_facts _ w
  obtain ⟨D', msgs, lv⟩ := h.live r hr
  obtain ⟨r', hr', wp⟩ := h.pair hr
  have a : Counts r d.slots st.sessions D := (K.2 r' hr').of_wipe wp.symm
  unfold Run.vouch at hv
  split at hv
  swap
  · cases hv
  next o t ho ht =>
  obtain ⟨-, -, -, -, pd, -, -, key⟩ := lv.opened o ho
  have pk : PK.of s.1.1 t = out.c.pk s.1.1 := congrArg Vouch.pk (Option.some.inj hv)
  have hh (y : Bytes) : NoDraw (call y : Prg _) := noDraw_call _
  rw [coreLastN, key t ht, winsWith, fixed_eval]
  swap
  · exact noDraw_map _ (noDraw_bind (noDraw_mapM fun sg => (noDraw_accepts hh ..).2)
      fun _ => noDraw_bind (noDraw_mapM fun sg => noDraw_map _ (noDraw_accepts hh ..).1) fun _ => noDraw_bind
        (noDraw_bind (hh _) fun _ => noDraw_bind (hh _) fun _ => trivial) fun _ => trivial)
  simp only [eval_bind, eval_map, eval_mapM, points, eval_pure, pk, hash_accepts c.cells, hash_recompute c.cells, hash_digest]
  rw [decide_eq_true, PMF.pure_apply_self]
  refine ⟨fun x hx => ?_, nd, lt_of_le_of_lt (le_trans (card_le_card fun k hk => ?_) (a.few _)) few⟩
  · obtain ⟨sg, hs, rfl⟩ := List.mem_map.1 hx; exact acc sg hs
  · obtain ⟨-, e, he, hm⟩ := mem_filter.1 hk
    unfold Answered.within at he
    split_ifs at he with q
    · exact mem_filter.2 ⟨q, e, he, hm⟩
    · cases he
theorem left_lastFew (out : Output I) (E : ∀ b : VBox P U, Decidable (¬ b.lost)) : fixed g (((verdictFew P I U {u} out s).via
      (routeOwn P I U)).serve (under Point.Ans (Veiled.lateHost (mine P U u))) c >>= fun r => second (pure (r.1 && @decide _ (E r.2))))
      true ≠ 0 → ¬ c.lost ∧ eval (seen g c.cells) (verdictFew P I U {u} out s) = true := by
  obtain ⟨L, e, k⟩ := left_eval g u (noDraw_verdictFew (U := U) (u := u) out s) c
  unfold left at e
  rw [fixed_bind, e, PMF.pure_bind]
  intro n
  have := (PMF.mem_support_pure_iff ..).1 ((PMF.mem_support_iff ..).2 n)
  rw [eq_comm, Bool.and_eq_true, decide_eq_true_iff] at this
  exact ⟨(k this.2).1, this.1⟩
theorem first_quiet (n U u a) : ((coreLayerC P I n U u).first a).Calls (asksAnswer P I) 0 :=
  Prog.Calls.bind_le (a := n * 0) (b := 0) (Prog.Calls.each fun _ => quiet_via
    (fun y => Prog.Calls.call (o := asksAnswer P I) (.inl (.hash y))) _) (fun _ => trivial) le_rfl
theorem startsN (n : ℕ) (F : _ × Held P I × VBox P U → ℝ≥0∞) (F' : _ × ((Rho × Mat) × Desk P I) × CoreN P → ℝ≥0∞)
    (H : ∀ i s t, (t.1.1 = s.1.1.1 ∧ t.2.1.1 = s.1.1.1 ∧ Match g (Exposed s.1.2) u s.1 s.2 t.1.2 t.2.1.2) ∧
      Kept u t.1.2 t.2.1.2.sessions t.2.2 → F (i, s) ≤ F' (i, t)) :
    avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> ((firstC P I n U).via (routeOwn P I U)).serve
      (under Point.Ans (Veiled.lateHost (mine P U u))) ⟨[], fun _ => none, [], [], fun _ => none, False⟩)) F ≤
    avg (fixed (seenRight g) (second (coreFirstN P) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((coreLayerC P I n U u).first y.1).serve (under Priv.Ans (coreStepN P)) y.2)) F' := by
  refine (startsC (g := g) (u := u) n F (fun y => if y.2.1.2.g.runs u = none then F' (y.1, y.2.1, y.2.2, ∅) else ⊤)
    fun i s t m => ?_).trans ?_
  · dsimp only
    split_ifs with q
    · exact H i s (t.1, t.2, ∅) ⟨m, fun _ => rfl, fun r e => by rw [q] at e; cases e⟩
    · exact le_top
  rw [fixed_bind, fixed_bind, fixed_second, fixed_second, coreFirstN, fixed_map, PMF.bind_map, avg_bind', avg_bind']
  refine avg_le_avg fun y _ => ?_
  have e := rightN_quiet g (first_quiet (P := P) (I := I) n U u y.1) y.2 ∅
  unfold rightN at e
  simp only [comp_apply, fixed_map]
  rw [e, avg_map, avg_map, avg_map]
  refine avg_le_avg fun z hz => le_of_eq (if_pos ?_)
  exact right_leaves g (X := fun z => z.2.2.g.runs u = none) (p := (coreLayerC P I n U u).first y.1)
    (leaves_seq _ fun ks => leaves_pure (X := fun z : _ × (Rho × Mat) × Desk P I => z.2.2.g.runs u = none) rfl) y.2 z hz
theorem fromLate : FromLate := by
  intro P I n U u 𝒜
  rw [toCore_eqC, core_chanceN, comp_on]
  refine le_trans ?_ (on_via (ν' := laws Point.law Veiled.Cell.law) (moved P I) (fun p => tables.1 _ _ _ _ _ _ _ (place P I)
    (cast' P I) p (place_injective P I) place_law) _ _ _ 𝒜).le
  refine (comp_on (toBoxFew P I U n {u}) _ _ _ _ 𝒜).trans_le (on_le_until _ (fun s => s.2.lost ∨ Dead u s.1.2)
    (fun g s t => (t.1.1 = s.1.1.1 ∧ t.2.1.1 = s.1.1.1 ∧ Match g (Exposed s.1.2) u s.1 s.2 t.1.2 t.2.1.2) ∧
      Kept u t.1.2 t.2.1.2.sessions t.2.2) (fun g F F' H => ?_)
    (fun g x s l y hy => ?_) (fun g out s l => ?_) (fun g x s t F F' R nl z H => ?_) (fun g out s t R nl => ?_) 𝒜)
  · exact (startsN n F F' H).trans (congrArg (avg · F') (fixed_moved g _)).ge
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((fixed_map ..) ▸ hy :)
    exact l.imp (fun l => left_lost g u _ _ l z hz) fun l => left_leaves g u (stays_dead l x) _ z hz
  · refine not_not.1 fun n => ?_
    obtain ⟨nl, w⟩ := left_lastFew out (fun _ => propDecidable _) n
    obtain ⟨-, r, hr, hp⟩ := l.resolve_left nl
    obtain ⟨-, -, r', hr', np, -⟩ := few_facts _ w
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    exact np hp
  · obtain ⟨s, b⟩ := s
    obtain ⟨⟨a, d⟩, ⟨a', st⟩, D⟩ := t
    obtain ⟨⟨rfl, rfl, R⟩, K⟩ := R
    have k := follows_stepN deskEffects R K (fun k => nl (.inr k)) x (fun y => F (y.1.1, y.1.2, y.2))
      (fun y => F' (y.1.1, (s.1.1, y.1.2), y.2)) (fun y l => z _ _ l) fun y y' ⟨⟨e1, e2, e3, m⟩, K'⟩ =>
        e1 ▸ H y.1.1 (y.1.2, y.2) ((_, y'.1.2), y'.2) ⟨⟨e2.symm, e3.trans e2.symm, m⟩, K'⟩
    refine le_trans ?_ (congrArg (avg · F') (fixed_moved g _)).ge
    refine (congrArg (avg · F) (fixed_map ..)).trans_le (((avg_map ..).trans_le k).trans_eq ?_)
    refine ((congrArg (avg · F') (fixed_map ..)).trans ((avg_map ..).trans ?_)).symm
    exact (congrArg (avg · _) (rightN_bind g _ _ _)).trans (avg_map ..)
  · obtain ⟨s, b⟩ := s
    obtain ⟨⟨a, d⟩, ⟨a', st⟩, D⟩ := t
    obtain ⟨⟨rfl, rfl, R⟩, K⟩ := R
    refine le_trans ?_ (congrArg (· true) (fixed_moved g _)).ge
    refine (eq_or_ne _ 0).elim (fun e => e.trans_le zero_le) fun n => (PMF.coe_le_one ..).trans_eq ?_
    exact ((congrArg (· true) (fixed_second (seenRight g) _)).trans
      (core_winsN R K (left_lastFew out (fun _ => propDecidable _) n).2)).symm
theorem noLeak_all : NoLeak := fun P I n 𝒜 => by
  refine congrArg (fun p => (lazy Point.law p (fun _ => none) True).toReal) ?_
  simp only [quietGame, Late.gameOf, Leak.quiet, Leak.serve_quiet, Common.via_map, bind_map_left]
end Nilas.Count
