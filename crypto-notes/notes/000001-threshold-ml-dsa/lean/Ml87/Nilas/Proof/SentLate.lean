import Ml87.Nilas.Proof.SentEarly
import Ml87.Nilas.Proof.CountLate
-- A copy of `Nilas.Proof.SentLate` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # From the late box with marks to the one-signer game in which only answered sessions count -/
noncomputable section
namespace Nilas.Sent
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan Nilas.Steps Nilas.Leak Nilas.Count
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {g : Table P I} {u : ℕ} {X : ℕ → ℕ → Prop}
  {s : Held P I} {c : VBox P U} {d : Desk P I} {st : ShortLived.State (signer P)} {D : Finset ℕ} {M : Marks}
  {ss ss' : ℕ → Option Session}

/-- Each slot that counts has a mark of its own. -/
def Marked (u : ℕ) (ss : ℕ → Option Session) (D : Finset ℕ) (M : Marks) : Prop :=
  ∀ mu, #{k ∈ D | ∃ e ∈ ss k, e.mu = mu} ≤ M.count (u, mu)
theorem Marked.grow (h : Marked u ss D M) (x : Move P I) (r G) : Marked u ss D (mark x r G M) := fun mu => by
  refine (h mu).trans ?_
  cases x <;> try exact le_rfl
  simp only [mark]
  split_ifs
  · exact List.count_le_count_cons
  · exact le_rfl
theorem Marked.keeps (h : Marked u ss D M) (K : Kept u d ss D) (l : ∀ k e, ss k = some e → ss' k = some e) :
    Marked u ss' D M := fun mu => by
  have same (i) (m : i ∈ D) : ss' i = ss i := by
    cases e : d.g.runs u with
    | none => rw [K.1 e] at m; cases m
    | some r =>
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 ((K.2 r e).opened i m).2
      rw [hx, l i x hx]
  rw [filter_congr fun i m => by rw [same i m]]; exact h mu
def MatchedD (g : Table P I) (u : ℕ) (s : Held P I) (M : Marks) (x : Move P I) (y : (x.Reply × Held P I) × VBox P U)
    (y' : (x.Reply × Desk P I) × CoreN P) : Prop :=
  MatchedN g u s.1.1 y y' ∧ Marked u y'.2.1.2.sessions y'.2.2 (mark x y.1.1 s.2 M)
theorem follows_answerD (h : Match g (Exposed s.2) u s c d st) (K : Kept u d st.sessions D) (Mk : Marked u st.sessions D M) (n ops) :
    Tracks (MatchedD g u s M (.answer u n ops)) (Lost u) (left g u (boxHost P I U (.answer u n ops) s) c)
      (rightN g (coreHost P I U u s.1.1 (.answer u n ops) d) ((s.1.1, st), D)) := by
  have base := follows_answerN h K n ops
  by_cases off : ∀ r, s.2.runs u = some r → r.p ∈ s.2.corrupt
  · obtain ⟨y, -, e'⟩ := answer_right (U := U) (g := g) (u := u) (d := d) (d' := d) (st := st) (D := D) (a := s.1.1) (n := n)
      (ops := ops) (z := .error .state) fun t => by
        rw [right_generic, Nilas.host, onRun_off (h.off off)]; exact PMF.pure_map ..
    rw [e'] at base ⊢
    exact (PMF.map_id _).subst (tracks_lift base id fun _ _ _ y' hy m =>
      ⟨m, by rw [(PMF.mem_support_pure_iff ..).1 hy]; exact Mk.grow _ _ _⟩)
  obtain ⟨r, hr, hp⟩ : ∃ r, s.2.runs u = some r ∧ r.p ∉ s.2.corrupt := by simpa using off
  obtain ⟨r', hr', w⟩ := h.pair hr
  have wp : r'.p = r.p := (congrArg Run.p w :)
  obtain ⟨L, el, -⟩ := left_eval g u (noDraw_answer (a := s.1.1) n ops r) c
  obtain ⟨same, wq⟩ := both (o := seen g c.cells) (m := id) (answer_wipe (a := s.1.1) n ops) w
  obtain ⟨y, -, e'⟩ := answer_right (U := U) (g := g) (u := u) (d := d) (st := st) (D := D) (a := s.1.1) (n := n) (ops := ops)
    (d' := { d with g := { d.g with runs := update d.g.runs u (some (eval (seen g c.cells) (answer P s.1.1 n ops r')).2) } })
    (z := (eval (seen g c.cells) (answer P s.1.1 n ops r')).1) fun t => by
      rw [right_generic, Nilas.host, via_onRun hr' (by rw [h.same.2.1, wp]; exact hp), fixed_map, h.cells,
        fixed_eval _ (noDraw_answer n ops r'), PMF.pure_map, PMF.pure_map]
  rw [e'] at base ⊢
  refine (PMF.map_id _).subst (tracks_lift base id fun z hz _ y' hy m => ⟨m, ?_⟩)
  cases (PMF.mem_support_pure_iff ..).1 hy
  have card := (m.2.2 _ (update_self ..)).card
  dsimp only [id] at card ⊢
  by_cases ok : (eval (seen g c.cells) (answer P s.1.1 n ops r')).1.isOk = true
  swap
  · rw [if_neg ok]; exact Mk.grow _ _ _
  rw [if_pos ok] at card ⊢
  have a : Counts r d.slots st.sessions D := (K.2 r' hr').of_wipe w.symm
  obtain ⟨D', msgs, lv⟩ := h.live r hr
  rcases eval_answer (a := s.1.1) (seen g c.cells) n ops r with ⟨e, he⟩ | ⟨o, y₀, op, cm, β, ho, hn, len, ⟨e, he⟩ | ⟨hd, rule, he⟩⟩
  · rw [he] at same; rw [refused same] at ok; cases ok
  · rw [he] at same; rw [refused same] at ok; cases ok
  obtain ⟨-, o', ho', -, bound⟩ := lv.nonces n _ hn
  obtain ⟨-, -, -, -, pd, -, a6⟩ := bound β rfl
  have a3 : d.slots n ∉ D := a.live n _ hn (Option.some_ne_none _)
  have up : (eval (seen g c.cells) (answer P s.1.1 n ops r')).2.answered = r.answered + 1 :=
    (congrArg Run.answered wq :).trans (by rw [he]; rfl)
  have one : insert (d.slots n) D = Answered.counted (signer P) (.answer (d.slots n)) st.sessions D := by
    refine eq_of_subset_of_card_le ?_ (by rw [card, up, card_insert_of_notMem a3, a.card])
    rw [Answered.counted, if_neg (by rw [a6]; exact Option.some_ne_none _)]
    exact insert_subset_insert _ subset_union_left
  have lz : z.1.1.isOk = true := by
    simp only [boxHost] at hz
    rw [plain, Plan.step, Nilas.host, via_onRun hr hp, Functor.map_map, Hop.via_map, left_map, el, PMF.pure_map,
      PMF.mem_support_pure_iff] at hz
    rw [hz, he]; rfl
  have dg : digestOf s.2 u n = β.mu := by simp [digestOf, hr, hn]
  intro mu
  rw [← one, mark, if_pos lz, dg, filter_insert, List.count_cons]
  split_ifs with q q'
  · exact (card_insert_le ..).trans (add_le_add (Mk mu) le_rfl)
  · obtain ⟨x, hx, rfl⟩ := q
    obtain rfl := Option.some.inj (a6.symm.trans hx)
    exact absurd (by simp) q'
  · exact (Mk mu).trans (Nat.le_succ _)
  · exact Mk mu
theorem follows_stepD (h : Match g (Exposed s.2) u s c d st) (K : Kept u d st.sessions D) (Mk : Marked u st.sessions D M)
    (nd : ¬ Dead u s.2) (x : Move P I) : Tracks (MatchedD g u s M x) (Lost u) (left g u (boxHost P I U x s) c)
      (rightN g (coreHost P I U u s.1.1 x d) ((s.1.1, st), D)) := by
  by_cases hx : ∃ n ops, x = .answer u n ops
  · obtain ⟨n, ops, rfl⟩ := hx
    exact follows_answerD h K Mk n ops
  obtain ⟨-, q⟩ := deskEffects P I U u s.1.1 x d (fun n ops e => hx ⟨n, ops, e⟩) fun r' hr' => by
    cases hr : s.2.runs u with
    | none => rw [h.none hr] at hr'; cases hr'
    | some r => exact h.same.2.2.1 ▸ (h.good u r hr).1
  refine (PMF.map_id _).subst (tracks_lift (follows_stepN deskEffects h K nd x) id fun _ _ _ y' hy m => ⟨m, ?_⟩)
  rw [rightN_quiet g q, PMF.mem_support_map_iff] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  exact (Mk.keeps K (right_keeps g _ (s.1.1, st) w hw)).grow _ _ _

theorem noDraw_verdictD (out : Output I) (s : HeldD P I) : NoDraw (verdictD P I U {u} out s) := by
  have hh (y) : NoDraw (hashH (IK := I.PK) (b := P.b) y) := noDraw_call _
  exact noDraw_map _ (noDraw_bind (noDraw_bind (noDraw_mapM fun sg => (noDraw_accepts hh ..).2) fun _ => trivial) fun _ =>
    noDraw_bind (noDraw_certVouch _ _) fun v => noDraw_bind (noDraw_mapM fun sg => noDraw_map _ (noDraw_accepts hh ..).1)
      fun _ => noDraw_bind (noDraw_bind (noDraw_digest _ _) fun _ => trivial) fun _ => trivial)
theorem mark_facts (o : (x : Point I.PK P.b) → x.Ans) {out} (h : eval o (verdictD P I U {u} out (s, M)) = true) :
    let pk := out.c.pk s.1.1; let m := formatted out.ctx out.M; let v : Vouch := ⟨o (.list out.L), out.c.S, pk, out.c.terms⟩
    (∀ sg ∈ out.sigs, eval o (accepts hashH 75 pk m sg)) ∧ (out.sigs.map fun sg => (eval o (recompute hashH pk m sg)).2.1).Nodup ∧
      Alive s.1.1 s.2 v (fun _ => True) u ∧ M.count (u, muAt o pk m) < out.sigs.length := by
  simp only [verdictD, passesIf, tests, amongD, muOf, eval_bind, eval_mapM, eval_map, eval_pure, eval_mu, certVouch, Nilas.G,
    eval_call, decide_eq_true_iff] at h
  obtain ⟨k, -, nd, -, _, e, win⟩ := h
  cases mem_singleton.1 e
  exact ⟨fun sg hs => k.2.2.2 _ (List.mem_map_of_mem hs), nd, win⟩
theorem core_winsD (h : Match g X u s c d st) (K : Marked u st.sessions D M) {out : Output I}
    (w : eval (seen g c.cells) (verdictD P I U {u} out (s, M)) = true) :
    fixed (hashAt g) (coreLastN P (formatted out.ctx out.M, out.sigs) ((s.1.1, st), D)) true = 1 := by
  obtain ⟨acc, nd, ⟨r, hr, -, hv, -⟩, few⟩ := mark_facts _ w
  obtain ⟨D', msgs, lv⟩ := h.live r hr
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
  refine ⟨fun x hx => ?_, nd, lt_of_le_of_lt (le_trans (card_le_card fun k hk => ?_) (K _)) few⟩
  · obtain ⟨sg, hs, rfl⟩ := List.mem_map.1 hx; exact acc sg hs
  · obtain ⟨-, e, he, hm⟩ := mem_filter.1 hk
    unfold Answered.within at he
    split_ifs at he with q
    · exact mem_filter.2 ⟨q, e, he, hm⟩
    · cases he
theorem left_lastD (out : Output I) (E : ∀ b : VBox P U, Decidable (¬ b.lost)) : fixed g (((verdictD P I U {u} out (s, M)).via
      (routeOwn P I U)).serve (under Point.Ans (Veiled.lateHost (mine P U u))) c >>= fun r => second (pure (r.1 && @decide _ (E r.2))))
      true ≠ 0 → ¬ c.lost ∧ eval (seen g c.cells) (verdictD P I U {u} out (s, M)) = true := by
  obtain ⟨L, e, k⟩ := left_eval g u (noDraw_verdictD (U := U) (u := u) out (s, M)) c
  unfold left at e
  rw [fixed_bind, e, PMF.pure_bind]
  intro n
  have := (PMF.mem_support_pure_iff ..).1 ((PMF.mem_support_iff ..).2 n)
  rw [eq_comm, Bool.and_eq_true, decide_eq_true_iff] at this
  exact ⟨(k this.2).1, this.1⟩
theorem fromLateD (n u : ℕ) (𝒜 : Nilas.Adversary P I) : (lateBox P U {h | h.1.val = u}).chance ((toBoxD P I U n {u}).run 𝒜) ≤
    Answered.chance (signer P) (toCoreOn P I n U u 𝒜) := by
  rw [toCore_eqC, core_chanceN, comp_on]
  refine le_trans ?_ (on_via (ν' := laws Point.law Veiled.Cell.law) (moved P I) (fun p => tables.1 _ _ _ _ _ _ _ (place P I)
    (cast' P I) p (place_injective P I) place_law) _ _ _ 𝒜).le
  refine (comp_on (toBoxD P I U n {u}) _ _ _ _ 𝒜).trans_le (on_le_until _ (fun s => s.2.lost ∨ Dead u s.1.1.2)
    (fun g s t => ((t.1.1 = s.1.1.1.1 ∧ t.2.1.1 = s.1.1.1.1 ∧ Match g (Exposed s.1.1.2) u s.1.1 s.2 t.1.2 t.2.1.2) ∧
      Kept u t.1.2 t.2.1.2.sessions t.2.2) ∧ Marked u t.2.1.2.sessions t.2.2 s.1.2) (fun g F F' H => ?_)
    (fun g x s l y hy => ?_) (fun g out s l => ?_) (fun g x s t F F' R nl z H => ?_) (fun g out s t R nl => ?_) 𝒜)
  · refine le_trans ?_ (congrArg (avg · F') (fixed_moved g _)).ge
    refine le_trans (le_of_eq ?_) (startsN (g := g) (u := u) n (fun y => if y.2.1.2.runs u = none then F (y.1, (y.2.1, []), y.2.2) else 0) F'
      fun i s t m => ?_)
    · refine (congrArg (avg · F) (fixed_map ..)).trans ((avg_map ..).trans ?_)
      refine Eq.trans ?_ ((congrArg (avg · _) (fixed_map ..)).trans (avg_map ..)).symm
      have e := left_map g u ((firstC P I n U).via (routeOwn P I U)) (fun y => (y.1, y.2, ([] : Marks)))
        ⟨[], fun _ => none, [], [], fun _ => none, False⟩
      rw [← Hop.via_map] at e
      refine (congrArg (avg · _) e).trans ((avg_map ..).trans (le_antisymm (avg_le_avg fun y hy => ?_) (avg_le_avg fun y hy => ?_)))
      all_goals
        obtain ⟨keys, k⟩ := left_leaves g u (Plan.leaves_via (first_startC n) _) _ y hy
        simp only [comp_apply, k, if_true]
        exact le_rfl
    · dsimp only
      split_ifs with q
      · refine H i _ t ⟨m, fun mu => ?_⟩
        rw [m.2.1 (m.1.2.2.none q)]; exact Nat.zero_le _
      · exact zero_le
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((fixed_map ..) ▸ hy :)
    have hz' : z ∈ (left g u ((fun r => (r.1, r.2, mark x r.1 s.1.1.2 s.1.2)) <$> boxHost P I U x s.1.1) s.2).support := hz
    rw [left_map] at hz'
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz'
    exact l.imp (fun l => left_lost g u _ _ l w hw) fun l => left_leaves g u (stays_dead l x) _ w hw
  · refine not_not.1 fun n => ?_
    obtain ⟨nl, w⟩ := left_lastD out (fun _ => propDecidable _) n
    obtain ⟨-, r, hr, hp⟩ := l.resolve_left nl
    obtain ⟨-, -, ⟨r', hr', np, -⟩, -⟩ := mark_facts _ w
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    exact np hp
  · obtain ⟨⟨s, M⟩, b⟩ := s
    obtain ⟨⟨a, d⟩, ⟨a', st⟩, D⟩ := t
    obtain ⟨⟨⟨rfl, rfl, R⟩, K⟩, Mk⟩ := R
    have k := follows_stepD R K Mk (fun k => nl (.inr k)) x (fun y => F (y.1.1, (y.1.2, mark x y.1.1 s.2 M), y.2))
      (fun y => F' (y.1.1, (s.1.1, y.1.2), y.2)) (fun y l => z _ _ l) fun y y' ⟨⟨⟨e1, e2, e3, m⟩, K'⟩, M'⟩ =>
        e1 ▸ H y.1.1 ((y.1.2, mark x y.1.1 s.2 M), y.2) ((_, y'.1.2), y'.2) ⟨⟨⟨e2.symm, e3.trans e2.symm, m⟩, K'⟩, M'⟩
    refine le_trans ?_ (congrArg (avg · F') (fixed_moved g _)).ge
    refine (congrArg (avg · F) (fixed_map ..)).trans_le (((avg_map ..).trans_le
      (((congrArg (avg · _) (left_map g u (boxHost P I U x s) _ b)).trans (avg_map ..)).trans_le k)).trans_eq ?_)
    refine ((congrArg (avg · F') (fixed_map ..)).trans ((avg_map ..).trans ?_)).symm
    exact (congrArg (avg · _) (rightN_bind g _ _ _)).trans (avg_map ..)
  · obtain ⟨⟨s, M⟩, b⟩ := s
    obtain ⟨⟨a, d⟩, ⟨a', st⟩, D⟩ := t
    obtain ⟨⟨⟨rfl, rfl, R⟩, -⟩, Mk⟩ := R
    refine le_trans ?_ (congrArg (· true) (fixed_moved g _)).ge
    refine (eq_or_ne _ 0).elim (fun e => e.trans_le zero_le) fun n => (PMF.coe_le_one ..).trans_eq ?_
    exact ((congrArg (· true) (fixed_second (seenRight g) _)).trans
      (core_winsD R Mk (left_lastD out (fun _ => propDecidable _) n).2)).symm
end Nilas.Sent
