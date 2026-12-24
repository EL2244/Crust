import Ml87.Nilas.Proof.Steps.LateCorrupt
-- A copy of `Nilas.Proof.Steps.Late` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # From the late box of all runs to the one-signer game -/
noncomputable section
namespace Nilas.Steps
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {g : Table P I} {u ℓ : ℕ} {X : ℕ → ℕ → Prop}
  {s : Held P I} {c : VBox P U} {d : Desk P I} {st : ShortLived.State (signer P)} {r : Run I.PK P.b}

theorem follows_step (h : Match g (Exposed s.2) u s c d st) (nd : ¬ Dead u s.2) (x : Move P I) :
    Follows g u s.1.1 (left g u (boxHost P I U x s) c) (right' g (coreHost P I U u s.1.1 x d) (s.1.1, st)) := by
  cases x with
  | point x => exact follows_point h x
  | offer p L i => exact follows_offer h p L i
  | «open» ℓ S ds salt sum terms => exact follows_open h ℓ S ds salt sum terms
  | commit ℓ => exact follows_commit h ℓ
  | finish ℓ ops => exact follows_finish h ℓ ops
  | reveal ℓ n salt ds sum ctx M => exact follows_reveal h ℓ n salt ds sum ctx M
  | answer ℓ n ops => exact follows_answer h ℓ n ops
  | other p ctx M => exact follows_other h p ctx M
  | corrupt p => exact follows_corrupt h nd p

/-! ## A corrupt party stays corrupt -/
theorem Dead.parties {G G' : State P I} (h : Dead u G) (p : Parties G G') : Dead u G' := by
  obtain ⟨l, r, hr, c⟩ := h
  obtain ⟨q, hq, e⟩ := p.symm.run hr
  exact ⟨p.2.2.1 ▸ l, q, hq, by rw [e, p.2.1]; exact c⟩
theorem parties_onRun {α : Type} (G : State P I) {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)}
    (h : ∀ r, Leaves (Keeps P r) (f r)) : Leaves (fun y => Parties G y.2) (onRun P I ℓ G f) :=
  (leaves_onRun ℓ G h).mono fun y hy => by
    rcases hy with rfl | ⟨r, r', e, -, k, e'⟩
    · exact .refl _
    · rw [e']; exact .put e k.1.p _
theorem stays_dead (h : Dead u s.2) (x : Move P I) : Leaves (fun y => Dead u y.2.2) (boxHost P I U x s) := by
  have own {x : Move P I} {s : Held P I} (k : Leaves (fun y => Dead u y.2) (host P I s.1.1 x s.2)) :
      Leaves (fun y => Dead u y.2.2) (plain P I U x s) := leaves_via (p := Plan.step P I x s) (leaves_bind (leaves_via k _) fun _ b => by exact b) _
  cases x with
  | point x => exact leaves_map _ fun _ => h
  | offer p L i =>
    simp only [boxHost]; split
    · refine leaves_ite (fun _ => leaves_seq _ fun _ => leaves_seq _ fun v => ?_) fun _ => h
      obtain ⟨l, r, hr, c⟩ := h
      cases v
      · exact ⟨Nat.lt_succ_of_lt l, r, hr, c⟩
      · exact ⟨Nat.lt_succ_of_lt l, r, (update_of_ne l.ne ..).trans hr, c⟩
    · exact h
  | «open» ℓ S ds salt sum terms =>
    simp only [boxHost]; split
    next r hr =>
      refine leaves_ite (fun _ => h) fun _ => leaves_bind (leaves_via (keeps_open S ds salt sum terms r) _) fun y k => ?_
      split
      · exact leaves_seq _ fun _ => leaves_bind (parties_share hr k.1.p) fun _ p => h.parties p
      · exact h.parties (.put hr k.1.p _)
    · exact h
  | commit ℓ =>
    simp only [boxHost]; split
    next r hr =>
      refine leaves_ite (fun _ => h) fun _ => ?_
      split
      · refine leaves_ite (fun _ => leaves_seq _ fun v => ?_) fun _ => h
        cases v
        · exact h
        · exact h.parties (.put hr (by rfl) _)
      · exact h
    · exact h
  | reveal ℓ n salt ds sum ctx M =>
    simp only [boxHost]; split
    next r hr =>
      refine leaves_ite (fun _ => h) fun _ => leaves_bind (leaves_via (keeps_reveal n salt ds sum ctx M r) _) fun y k => ?_
      split
      · exact leaves_seq _ fun _ => leaves_bind (parties_nonce hr k.1.p ..) fun _ p => h.parties p
      · exact h.parties (.put hr k.1.p _)
    · exact h
  | finish ℓ ops =>
    refine own (leaves_bind (parties_onRun _ fun r => (keeps_finish ops r).mono fun _ k => k.1) fun y p => ?_)
    split
    · exact leaves_seq _ fun _ => h.parties p
    · exact h.parties p
  | answer ℓ n ops => exact own ((parties_onRun _ (keeps_answer n ops)).mono fun _ p => h.parties p)
  | other p ctx M =>
    refine own ?_
    simp only [host]; split
    · exact leaves_ite (fun _ => leaves_map _ fun _ => h) fun _ => h
    · exact h
  | corrupt p =>
    refine leaves_bind (parties_fold parties_run _ s) fun y k => own ?_
    obtain ⟨l, r, hr, c⟩ := h.parties k
    simp only [host]; split
    · exact ⟨l, r, hr, .tail _ c⟩
    · exact ⟨l, r, hr, c⟩

/-! ## The verdicts -/
theorem noDraw_verdict (out : Output I) (s : Held P I) : NoDraw (verdict P I U {u} out s) := by
  have hh (y) : NoDraw (hashH (IK := I.PK) (b := P.b) y) := noDraw_call _
  exact noDraw_map _ (noDraw_bind (noDraw_bind (noDraw_mapM fun sg => (noDraw_accepts hh ..).2) fun _ => trivial) fun _ =>
    noDraw_bind (noDraw_certVouch _ _) fun v => noDraw_bind (noDraw_mapM fun sg => noDraw_map _ (noDraw_accepts hh ..).1)
      fun _ => noDraw_bind (noDraw_bind (noDraw_apart _ _ _ _) fun _ => trivial) fun _ => trivial)
/-- What the verdict shows at a fixed table. -/
theorem win_facts (o : (x : Point I.PK P.b) → x.Ans) {out} (h : eval o (verdict P I U {u} out s) = true) :
    let pk := out.c.pk s.1.1; let m := formatted out.ctx out.M; let v : Vouch := ⟨o (.list out.L), out.c.S, pk, out.c.terms⟩
    (∀ sg ∈ out.sigs, eval o (accepts hashH 75 pk m sg)) ∧ (out.sigs.map fun sg => (eval o (recompute hashH pk m sg)).2.1).Nodup ∧
      (∀ m', (∃ p, (p, v, m') ∈ s.2.log) → muAt o pk m' = muAt o pk m → m' = m) ∧ WinningRun s.1.1 out s.2 v u := by
  simp only [verdict, passesIf, tests, among, eval_bind, eval_mapM, eval_map, eval_pure, apart, eval_mu, certVouch, Nilas.G,
    eval_call, decide_eq_true_iff] at h
  obtain ⟨k, -, far, nd, -, _, e, win⟩ := h
  cases mem_singleton.1 e
  exact ⟨fun sg hs => k.2.2.2 _ (List.mem_map_of_mem hs), nd, fun m' ⟨p, hp⟩ e => not_not.1 fun ne => far
    (List.mem_map.2 ⟨m', List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hp, by simpa using ne⟩, rfl⟩, e⟩), win⟩
theorem core_wins (h : Match g X u s c d st) {out : Output I} (w : eval (seen g c.cells) (verdict P I U {u} out s) = true) :
    fixed (hashAt g) (coreLast P (formatted out.ctx out.M, out.sigs) (s.1.1, st)) true = 1 := by
  obtain ⟨acc, nd, far, p, ⟨-, -, -, -, -, -, few⟩, r, hr, rfl, hv⟩ := win_facts _ w
  obtain ⟨D, msgs, lv⟩ := h.live r hr
  obtain ⟨mus, cnt⟩ := lv.log _ hv
  unfold Run.vouch at hv
  split at hv
  swap
  · cases hv
  next o t ho ht =>
  obtain ⟨-, -, -, -, pd, -, -, key⟩ := lv.opened o ho
  have pk : PK.of s.1.1 t = out.c.pk s.1.1 := congrArg Vouch.pk (Option.some.inj hv)
  have hh (y : Bytes) : NoDraw (call y : Prg _) := noDraw_call _
  rw [coreLast, key t ht, winsWith, fixed_eval]
  swap
  · exact noDraw_map _ (noDraw_bind (noDraw_mapM fun sg => (noDraw_accepts hh ..).2)
      fun _ => noDraw_bind (noDraw_mapM fun sg => noDraw_map _ (noDraw_accepts hh ..).1) fun _ => noDraw_bind
        (noDraw_bind (hh _) fun _ => noDraw_bind (hh _) fun _ => trivial) fun _ => trivial)
  simp only [eval_bind, eval_map, eval_mapM, points, eval_pure, pk, hash_accepts c.cells, hash_recompute c.cells, hash_digest]
  rw [decide_eq_true, PMF.pure_apply_self]
  refine ⟨fun x hx => ?_, nd, lt_of_le_of_lt (le_trans (card_le_card fun k hk => ?_) (cnt _)) few⟩
  · obtain ⟨sg, hs, rfl⟩ := List.mem_map.1 hx; exact acc sg hs
  · obtain ⟨-, e, he, hm⟩ := mem_filter.1 hk
    have lt : k < r.count := not_le.1 fun c => by rw [lv.unused k c] at he; cases he
    refine mem_filter.2 ⟨mem_range.2 lt, far _ ⟨r.p, List.count_pos_iff.1 (lt_of_lt_of_le ?_ (cnt (msgs k)))⟩ ?_⟩
    · exact card_pos.2 ⟨k, mem_filter.2 ⟨mem_range.2 lt, rfl⟩⟩
    · exact (mus k e he).symm.trans hm
/-- The left side's verdict passes only if the game is not lost and the event holds. -/
theorem left_last (out : Output I) (D : ∀ b : VBox P U, Decidable (¬ b.lost)) : fixed g (((verdict P I U {u} out s).via
      (routeOwn P I U)).serve (under Point.Ans (Veiled.lateHost (mine P U u))) c >>= fun r => second (pure (r.1 && @decide _ (D r.2))))
      true ≠ 0 → ¬ c.lost ∧ eval (seen g c.cells) (verdict P I U {u} out s) = true := by
  obtain ⟨L, e, k⟩ := left_eval g u (noDraw_verdict (U := U) (u := u) out s) c
  unfold left at e
  rw [fixed_bind, e, PMF.pure_bind]
  intro n
  have := (PMF.mem_support_pure_iff ..).1 ((PMF.mem_support_iff ..).2 n)
  rw [eq_comm, Bool.and_eq_true, decide_eq_true_iff] at this
  exact ⟨(k this.2).1, this.1⟩
theorem starts (n : ℕ) (F : _ × Held P I × VBox P U → ℝ≥0∞) (F' : _ × ((Rho × Mat) × Desk P I) × CoreState P → ℝ≥0∞)
    (H : ∀ i s t, t.1.1 = s.1.1.1 ∧ t.2.1 = s.1.1.1 ∧ Match g (Exposed s.1.2) u s.1 s.2 t.1.2 t.2.2 → F (i, s) ≤ F' (i, t)) :
    avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> ((first P I n).via (routeOwn P I U)).serve
      (under Point.Ans (Veiled.lateHost (mine P U u))) ⟨[], fun _ => none, [], [], fun _ => none, False⟩)) F ≤
    avg (fixed (seenRight g) (second (coreFirst P) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((coreLayer P I n U u).first y.1).serve (under Priv.Ans (coreStep P)) y.2)) F' := by
  have none' (ks) : (Desk.start P I ks).cells = fun _ => none := funext fun | (.share .., _) => rfl | (.nonce .., _) => rfl
  have r (a t) : right' g ((coreLayer P I n U u).first a) t = (fixed (bare g) (each n fun _ => onH P I I.keygen)).map fun ks =>
      (((a, (List.ofFn ks).map (·.1)), a, Desk.start P I (List.ofFn ks)), t) := by
    refine (Plan.right_bind g _ _ t).trans ?_
    rw [via_hash (Desk.start P I []), ← via_each, right_via, PMF.bind_map, none']
    rfl
  unfold right' at r
  rw [fixed_map, avg_map]
  refine (tracks_own g u (first P I n) ⟨[], fun _ => none, [], [], fun _ => none, False⟩ _
    (fun y => F' (y.1, (y.2.1.1, Desk.start P I y.2.1.2), y.2.1.1, ⟨0, none, 0, fun _ => none⟩)) (fun _ b => b.elim)
    fun y a k => ?_).trans (le_of_eq ?_)
  · obtain ⟨m, L, rfl⟩ := k
    simp only [first, fixed_bind, PMF.mem_support_bind_iff, fixed_pure, PMF.mem_support_pure_iff] at m
    obtain ⟨a, -, ks, -, rfl⟩ := m
    refine H _ _ _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ e => (nomatch e), fun _ => rfl, fun _ _ e => (nomatch e), none' _,
      fun _ m => (nomatch m), fun _ _ _ _ e => (nomatch e), fun x _ _ e => ?_, fun _ _ _ m => (nomatch m),
      fun _ _ _ _ e => (nomatch e), fun _ => ⟨rfl, fun _ => rfl⟩, fun _ e => nomatch e⟩
    cases x <;> cases e
  · dsimp only
    simp only [fixed_map, fixed_bind, fixed_second, coreFirst, Plan.first, fixed_draw', fixed_pure, PMF.bind_bind, PMF.pure_bind,
      r, avg_bind', avg_pure]
    refine congrArg _ (funext fun a => Eq.symm ?_)
    exact (avg_map ..).trans (avg_map ..)
theorem fromLate : FromLate := by
  intro P I n U u 𝒜
  rw [toCore_eq, core_chance, comp_on]
  refine le_trans ?_ (on_via (ν' := laws Point.law Veiled.Cell.law) (moved P I) (fun p => tables.1 _ _ _ _ _ _ _ (place P I)
    (cast' P I) p (place_injective P I) place_law) _ _ _ 𝒜).le
  refine (comp_on (toBox P I U n {u}) _ _ _ _ 𝒜).trans_le (on_le_until _ (fun s => s.2.lost ∨ Dead u s.1.2)
    (fun g s t => t.1.1 = s.1.1.1 ∧ t.2.1 = s.1.1.1 ∧ Match g (Exposed s.1.2) u s.1 s.2 t.1.2 t.2.2) (fun g F F' H => ?_)
    (fun g x s l y hy => ?_) (fun g out s l => ?_) (fun g x s t F F' R nl z H => ?_) (fun g out s t R nl => ?_) 𝒜)
  · exact (starts n F F' H).trans (congrArg (avg · F') (fixed_moved g _)).ge
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((fixed_map ..) ▸ hy :)
    exact l.imp (fun l => left_lost g u _ _ l z hz) fun l => left_leaves g u (stays_dead l x) _ z hz
  · refine not_not.1 fun n => ?_
    obtain ⟨nl, w⟩ := left_last out (fun _ => propDecidable _) n
    obtain ⟨-, r, hr, hp⟩ := l.resolve_left nl
    obtain ⟨-, -, -, p, ⟨-, -, -, -, np, -⟩, r', hr', rfl, -⟩ := win_facts _ w
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    exact np hp
  · obtain ⟨s, b⟩ := s
    obtain ⟨⟨a, d⟩, a', st⟩ := t
    obtain ⟨rfl, rfl, R⟩ := R
    have k := follows_step R (fun k => nl (.inr k)) x (fun y => F (y.1.1, y.1.2, y.2))
      (fun y => F' (y.1.1, (s.1.1, y.1.2), y.2)) (fun y l => z _ _ l) fun y y' ⟨e1, e2, e3, m⟩ =>
        e1 ▸ H y.1.1 (y.1.2, y.2) ((_, y'.1.2), y'.2) ⟨e2.symm, e3.trans e2.symm, m⟩
    refine le_trans ?_ (congrArg (avg · F') (fixed_moved g _)).ge
    refine (congrArg (avg · F) (fixed_map ..)).trans_le (((avg_map ..).trans_le k).trans_eq ?_)
    refine ((congrArg (avg · F') (fixed_map ..)).trans ((avg_map ..).trans ?_)).symm
    exact (congrArg (avg · _) (Plan.right_map g _ _ _)).trans (avg_map ..)
  · obtain ⟨s, b⟩ := s
    obtain ⟨⟨a, d⟩, a', st⟩ := t
    obtain ⟨rfl, rfl, R⟩ := R
    refine le_trans ?_ (congrArg (· true) (fixed_moved g _)).ge
    refine (eq_or_ne _ 0).elim (fun e => e.trans_le zero_le) fun n => (PMF.coe_le_one ..).trans_eq ?_
    exact ((congrArg (· true) (fixed_second (seenRight g) _)).trans
      (core_wins R (left_last out (fun _ => propDecidable _) n).2)).symm
end Nilas.Steps
