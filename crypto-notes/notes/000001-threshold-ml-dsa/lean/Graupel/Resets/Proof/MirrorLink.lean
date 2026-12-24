import Graupel.Adaptive.Whole.Proof.MirrorBatchBase
import Graupel.Resets.Proof.MirrorReal
import Graupel.Resets.Proof.MirrorReplyLow
import Graupel.Resets.Proof.MirrorWiden
/-! # Graupel under copies: the link, run by run, and the frame of one step -/
noncomputable section
namespace Graupel.Resets.Mirror.Scene
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Mirror (go go_each hashes HasTask put_self put_ne)
open Graupel.Resets.Wide (Memory Live Content Fixed Grows)
variable {E : Evaluator} {G : Scene E} {s : Real E} {m m' : Memory E} {p p' : Process E} {q q' : Thin E} {r : ℕ} {x : Input}

/-! ## The link, run by run and batch by batch -/
/-- What the link asks of one run. -/
def RunFits (G : Scene E) (s : Real E) (m : Memory E) (p : Process E) (q : Thin E) (r : ℕ) : Run E → Prop
  | .coinCommitted t z tid _ c => t = q.start.task ∧ z = q.start.string ∧ tid = G.P.tid t ∧ ∃ no, m.slot q.start = some ⟨no, c⟩
  | .coinOpened t z tid _ L => t = q.start.task ∧ z = q.start.string ∧ tid = G.P.tid t ∧ (m.kept (q.start, L)).isSome
  | .opened t rid view μ x kept => ∃ w ∈ q.view r, ∃ msg, Bound m q w.1.toFixed ∧
      rid = w.1.rid G.P ∧ t = w.1.t ∧ view = w.1.view G.P ∧ μ = w.1.μ ∧ x = w.1.x ∧ G.Took s p r w.1 msg ∧
      (m.sent (q.start.party, w.1)).isSome ∧ ∀ a, ∀ k ∈ kept a, a ∈ w.1.I ∧ ∃ f ∈ m.fixed (q.start.party, w.1.toFixed, a),
        k = ⟨q.start.string, f.1, 0, 0⟩
  | .told t rid view live => ∃ w ∈ q.view r, ∃ msg, Bound m q w.1.toFixed ∧
      rid = w.1.rid G.P ∧ t = w.1.t ∧ view = w.1.told G.P w.2 ∧ .openers (w.1.view G.P) w.2 ∈ s.notes.hashed ∧
      G.Took s p r w.1 msg ∧ Told p r w.2 ∧ ∀ a, ∀ k ∈ live a, ∃ y ∈ m.live ⟨q.start.party, w.1, w.2, a⟩,
        k = (⟨y.s, y.b, 0, 0⟩, y.pick) ∧ (m.told ⟨q.start.party, w.1, w.2, a⟩).isSome
  | _ => True
/-- What the link asks of one batch. -/
def BatchFits (G : Scene E) (s : Real E) (m : Memory E) (q : Thin E) (rid : Digest) : Batch E → Prop
  | .committed t kept => ∃ B ∈ q.batch, Bound m q B ∧ rid = B.rid G.P ∧ t = B.t ∧
      ∀ a, ∀ k ∈ kept a, t.Has a ∧ ∃ f ∈ m.fixed (q.start.party, B, a), k = (⟨q.start.string, f.1, 0, 0⟩, f.2.1)
  | .ready t view x kept => ∃ B ∈ q.batch, Bound m q B ∧ rid = B.rid G.P ∧ t = B.t ∧
      view = G.F.hash (.bodies rid x) ∧ .bodies rid x ∈ s.notes.hashed ∧ ∀ a, ∀ k ∈ kept a, ∃ f ∈ m.fixed (q.start.party, B, a),
        k = ⟨q.start.string, f.1, 0, 0⟩ ∧ On (· ∈ t.signers) (x a).2 ∧ (x a).2 q.start.party = some f.2.1
  | .dropped => True
theorem Link.runs (h : G.Link s m p q) (r) : G.RunFits s m p q r (q.state.run r) := by
  cases e : q.state.run r
  exacts [trivial, h.coin _ _ _ _ _ _ e, h.listed _ _ _ _ _ _ e, trivial, h.opened _ _ _ _ _ _ _ e, h.told _ _ _ _ _ e]
theorem Link.batches (h : G.Link s m p q) {rid Y} (e : q.state.batch rid = some Y) : G.BatchFits s m q rid Y := by
  cases Y
  exacts [h.committed _ _ _ e, h.ready _ _ _ _ _ e, trivial]
theorem Link.of (start : p.start = q.start) (state : p.state = G.fill q) (used : q.used = p.past.map (·.run))
    (runs : ∀ r, G.RunFits s m p q r (q.state.run r)) (batches : ∀ rid Y, q.state.batch rid = some Y → G.BatchFits s m q rid Y)
    (early : ∀ r, Early (q.state.run r) → r = 0 ∧ ∀ rid, q.state.batch rid = none) : G.Link s m p q := by
  have one {r X} (e : q.state.run r = X) : G.RunFits s m p q r X := e ▸ runs r
  exact ⟨start, state, used, fun _ _ _ _ _ _ e => one e, fun _ _ _ _ _ _ e => one e, fun _ _ _ e => batches _ _ e,
    fun _ _ _ _ _ e => batches _ _ e, fun _ _ _ _ _ _ _ e => one e, fun _ _ _ _ _ e => one e, early⟩
theorem RunFits.move {X} (h : G.RunFits s m p q r X) (b : p.past ⊆ p'.past) (e : q'.start = q.start) (v : q'.view r = q.view r) :
    G.RunFits s m p' q' r X := by
  obtain ⟨st, a1, a2, a3, vw⟩ := q'
  obtain rfl : st = q.start := e
  cases X with
  | opened =>
    obtain ⟨w, u, msg, c1, c2, c3, c4, c5, c6, c7, c8⟩ := h
    exact ⟨w, v.trans u, msg, c1, c2, c3, c4, c5, c6, c7.widen (List.Subset.refl _) b, c8⟩
  | told =>
    obtain ⟨w, u, msg, c1, c2, c3, c4, c5, c6, c7, c8⟩ := h
    exact ⟨w, v.trans u, msg, c1, c2, c3, c4, c5, c6.widen (List.Subset.refl _) b, c7.widen b, c8⟩
  | _ => exact h
theorem BatchFits.move {rid Y} (h : G.BatchFits s m q rid Y) (e : q'.start = q.start) (v : q'.batch = q.batch) :
    G.BatchFits s m q' rid Y := by
  obtain ⟨st, a1, a2, a3, vw⟩ := q'
  obtain rfl : st = q.start := e
  obtain rfl : a3 = q.batch := v
  cases Y <;> exact h
theorem fits_idle {X} (h : X = .idle) : G.RunFits s m p q r X := by subst h; trivial
theorem not_early {X : Run E} (h : X = .idle) : ¬ Early X := by subst h; exact id

/-! ## States with their secrets -/
/-- The state st of a process of the start x, with its secrets. -/
def fillAt (G : Scene E) (x : Start) (st : State E) : State E :=
  ⟨G.sec x.party, fun r => G.fillRun x (st.run r), fun rid => (st.batch rid).map (G.fillBatch x.party rid)⟩
section
variable (z : Start) (st : State E)
theorem fill_put (r X) : G.fillAt z (st.put r X) = (G.fillAt z st).put r (G.fillRun z X) := by
  simp only [fillAt, State.put]
  exact congrArg (State.mk _ · _) (funext fun r' => apply_update (fun _ => G.fillRun z) ..)
theorem fill_store (d Y) : G.fillAt z (st.store d Y) = (G.fillAt z st).store d (G.fillBatch z.party d Y) := by
  simp only [fillAt, State.store]
  exact congrArg (State.mk _ _) (funext fun d' => apply_update (fun d => Option.map (G.fillBatch z.party d)) st.batch d (some Y) d')
theorem fill_run (r) : (G.fillAt z st).run r = G.fillRun z (st.run r) := rfl
theorem fill_batch (d) : (G.fillAt z st).batch d = (st.batch d).map (G.fillBatch z.party d) := rfl
theorem fill_alive (rid) : (G.fillAt z st).Alive rid ↔ st.Alive rid := by
  simp only [State.Alive, fillAt]
  rcases st.batch rid with _ | _ | _ | _ <;> simp [fillBatch]
end
theorem alive_has {st : State E} {rid} (h : st.Alive rid) : st.batch rid ≠ none := by
  obtain ⟨_, _, _, _, e⟩ := h
  rw [e]; nofun
theorem after_start {y} : (p.after r x y).start = p.start := by
  unfold Process.after; split_ifs <;> rfl
theorem after_past {y} : p.past ⊆ (p.after r x y).past := by
  unfold Process.after; split_ifs
  exacts [List.Subset.refl _, List.subset_cons_self ..]

/-! ## One step -/
/-- The output and the state of the real step. -/
def real (G : Scene E) (q : Thin E) (r : ℕ) (x : Input) : Output × State E :=
  eval (G.code q.start.party) (step (G.fillAt q.start q.state) r x)
/-- The facts at the start of a step. -/
structure Starts (G : Scene E) (s : Real E) (m : Memory E) (p : Process E) (q : Thin E) (r : ℕ) (x : Input) : Prop where
  (keeps : Keeps) (fits : G.Fits) (sound : G.Sound s) (alive : G.Alive s) (low : G.Low s m) (link : G.Link s m p q)
  (takes : Takes q.used r x) (mem : p.after r x (G.real q r x) ∈ s.world.procs) (msgs : ∀ S rid I msg, x = .sign S rid I msg → msg ∈ s.msgs)
  noted : ∀ z ∈ Hop.asked (G.code q.start.party) (step (G.fillAt q.start q.state) r x),
    let n := Notes.after ⟨[], [], []⟩ z (G.code q.start.party z); n.hashed ⊆ s.notes.hashed ∧ n.sealed ⊆ s.notes.sealed
/-- Both sides give the same output, and the link holds again. -/
def Matches (G : Scene E) (s : Real E) (m : Memory E) (p : Process E) (q : Thin E) (r : ℕ) (x : Input) : Prop :=
  let u := go G.below (thin G.P q r x) m
  u.1.1 = (G.real q r x).1 ∧ G.Low s u.2 ∧ Grows m u.2 ∧ G.Link s u.2 (p.after r x (G.real q r x)) u.1.2
theorem stepped {which : ∀ {E : Evaluator}, Run E → Input → Prop} (h : ∀ (E : Evaluator) (G : Scene E) s m p q r x,
    G.Starts s m p q r x → which (q.state.run r) x → G.Matches s m p q r x) : Stepped which := by
  intro keeps E G s m p q r x code y p' fits sound alive low link takes mem noted msgs w
  have e : G.fillAt q.start q.state = p.state := link.state.symm
  have := h E G s m p q r x ⟨keeps, fits, sound, alive, low, link, takes, by rw [real, e]; exact mem, msgs, by rw [e]; exact noted⟩ w
  rw [Matches, real, e] at this
  exact this
theorem go_wide (c : Wide.Call E) (m : Memory E) : go G.below (wide c) m = G.ask c m := rfl
/-- A loop over the attempts, where round a gives v a and leaves P a, which stays true. -/
theorem go_along {β γ : Type} {L : ByAttempt β} {f : Attempt → β → Lower E (Option γ)} (v : Attempt → β → Option γ) (low : G.Low s m)
    (P : Attempt → β → Memory E → Prop) (up : ∀ a b t t', Grows t t' → P a b t → P a b t')
    (one : ∀ a b t, L a = some b → G.Low s t → Grows m t → (go G.below (f a b) t).1 = v a b ∧ G.Low s (go G.below (f a b) t).2 ∧
      Grows t (go G.below (f a b) t).2 ∧ P a b (go G.below (f a b) t).2) :
    ∃ m', go G.below (along L f) m = (fun a => (L a).bind (v a), m') ∧ G.Low s m' ∧ Grows m m' ∧ ∀ a b, L a = some b → P a b m' := by
  have := go_each G.below (f := fun a => (L a).elim (pure none) (f a)) (v := fun a => (L a).bind (v a))
    (fun k t => G.Low s t ∧ Grows m t ∧ ∀ (a : Attempt) b, a.val < k → L a = some b → P a b t) (s := m)
    ⟨low, .refl _, fun _ _ u => absurd u (Nat.not_lt_zero _)⟩ fun a t ⟨h1, h2, h3⟩ => by
      have old {a' : Attempt} (u : a'.val < a + 1) (d : a' ≠ a) : a'.val < a := lt_of_le_of_ne (Nat.le_of_lt_succ u) fun c => d (Fin.ext c)
      cases e : L a with
      | none => exact ⟨rfl, h1, h2, fun a' b u w => h3 a' b (old u fun d => by rw [d, e] at w; cases w) w⟩
      | some b =>
        obtain ⟨c1, c2, c3, c4⟩ := one a b t e h1 h2
        refine ⟨c1, c2, h2.trans c3, fun a' b' u w => ?_⟩
        by_cases d : a' = a
        · subst d; cases e.symm.trans w; exact c4
        · exact up _ _ _ _ c3 (h3 a' b' (old u d) w)
  exact ⟨_, Prod.ext this.1 rfl, this.2.1, this.2.2.1, fun a b => this.2.2.2 a b a.2⟩
namespace Starts
variable (S : G.Starts s m p q r x)
include S
theorem ask (low : G.Low s m') {c} (pre : G.Pre s m' c) : G.Low s (G.ask c m').2 ∧ Grows m' (G.ask c m').2 :=
  ⟨S.keeps E G s m' c S.fits S.sound S.alive low pre, low.good.grows (G.ask_step m' c)⟩
theorem hashed {y} (h : y ∈ hashes (G.code q.start.party) (step (G.fillAt q.start q.state) r x)) : y ∈ s.notes.hashed := by
  obtain ⟨z, u, e⟩ := List.mem_filterMap.1 h
  cases z <;> cases e
  exact (S.noted _ u).1 List.mem_cons_self
theorem start : (p.after r x (G.real q r x)).start = q.start :=
  after_start.trans S.link.start
theorem honest : q.start.party ∉ G.C :=
  S.start ▸ (S.sound.honest _ S.mem).1
theorem task : HasTask G.P s.notes.hashed q.start.task :=
  S.start ▸ (S.sound.honest _ S.mem).2.2.1
theorem event {out st} (re : G.real q r x = (out, st)) (ne : out ≠ .refused) :
    ⟨r, G.fillRun q.start (q.state.run r), x, out⟩ ∈ (p.after r x (G.real q r x)).past := by
  rw [re, Process.after, if_neg ne, S.link.state]
  exact List.mem_cons_self
theorem of {B} (b : Bound m' q B) : Of s m' (p.after r x (G.real q r x)) q.start.party B := by
  obtain ⟨e, n, u⟩ := b
  exact ⟨S.mem, _, u, by rw [S.start, e]⟩
/-- The link after a step, from what is new in run r and in the batches. -/
theorem ends {out : Output} {st : State E} {b v} (runs : go G.below (thin G.P q r x) m = ((out, ⟨q.start, st, r :: q.used, b, v⟩), m'))
    (re : G.real q r x = (out, G.fillAt q.start st)) (ne : out ≠ .refused) (low : G.Low s m') (g : Grows m m')
    (others : ∀ r' ≠ r, st.run r' = q.state.run r' ∧ v r' = q.view r')
    (run : G.RunFits s m' (p.after r x (G.real q r x)) ⟨q.start, st, r :: q.used, b, v⟩ r (st.run r))
    (batch : ∀ rid Y, st.batch rid = some Y → (q.state.batch rid = some Y ∧ b = q.batch) ∨
      G.BatchFits s m' ⟨q.start, st, r :: q.used, b, v⟩ rid Y)
    (early : (st.batch = q.state.batch ∧ (Early (st.run r) → Early (q.state.run r))) ∨
      ¬ Early (st.run r) ∧ (Early (q.state.run r) ∨ ∃ rid, q.state.batch rid ≠ none)) : G.Matches s m p q r x := by
  have link := S.link.widen g (List.Subset.refl _) (List.Subset.refl _)
  unfold Matches; rw [runs]
  refine ⟨by rw [re], low, g, .of S.start ?_ ?_ (fun r' => ?_) (fun rid Y e => ?_) fun r' (e : Early (st.run r')) => ?_⟩
  · rw [re, Process.after, if_neg ne]; rfl
  · rw [re, Process.after, if_neg ne]; exact congrArg (r :: ·) link.used
  · by_cases c : r' = r
    · rw [c]; exact run
    · show G.RunFits _ _ _ _ r' (st.run r')
      rw [(others r' c).1]
      exact (link.runs r').move after_past rfl (others r' c).2
  · exact (batch rid Y e).elim (fun u => (link.batches u.1).move rfl u.2) id
  · show r' = 0 ∧ ∀ rid, st.batch rid = none
    by_cases c : r' = r
    · rw [c] at e ⊢
      rcases early with ⟨a, d⟩ | ⟨a, -⟩
      exacts [by rw [a]; exact link.early _ (d e), (a e).elim]
    · rw [(others r' c).1] at e
      have := link.early r' e
      rcases early with ⟨a, -⟩ | ⟨-, a | ⟨rid, a⟩⟩
      exacts [by rw [a]; exact this, (c (this.1.trans (link.early r a).1.symm)).elim, (a (this.2 rid)).elim]
theorem refuse (runs : thin G.P q r x = pure (.refused, q))
    (re : step (G.fillAt q.start q.state) r x = pure (.refused, G.fillAt q.start q.state)) : G.Matches s m p q r x := by
  have e : G.real q r x = (.refused, G.fillAt q.start q.state) := by rw [real, re]; rfl
  have e' : p.after r x (.refused, G.fillAt q.start q.state) = p := if_pos rfl
  unfold Matches; rw [runs, e, e']
  exact ⟨rfl, S.low, .refl _, S.link⟩
theorem stop (runs : go G.below (thin G.P q r x) m = ((.dropped, ⟨q.start, q.state.put r .idle, r :: q.used, q.batch, q.view⟩), m'))
    (re : G.real q r x = (.dropped, (G.fillAt q.start q.state).put r .idle)) (low : G.Low s m') (g : Grows m m') :
    G.Matches s m p q r x :=
  S.ends runs (re.trans (by rw [fill_put]; rfl)) nofun low g (fun _ n => ⟨put_ne _ _ n, rfl⟩) (fits_idle (put_self ..))
    (fun _ _ e => .inl ⟨e, rfl⟩) (.inl ⟨rfl, fun u => (not_early (put_self ..) u).elim⟩)
theorem drop {rid} (has : q.state.batch rid ≠ none) (runs : go G.below (thin G.P q r x) m =
      ((.dropped, ⟨q.start, (q.state.put r .idle).store rid .dropped, r :: q.used, q.batch, q.view⟩), m'))
    (re : G.real q r x = (.dropped, ((G.fillAt q.start q.state).put r .idle).store rid .dropped)) (low : G.Low s m') (g : Grows m m') :
    G.Matches s m p q r x := by
  refine S.ends runs (re.trans (by rw [fill_store, fill_put]; rfl)) nofun low g (fun _ n => ⟨put_ne _ _ n, rfl⟩)
    (fits_idle (put_self q.state ..)) (fun d Y e => ?_) (.inr ⟨not_early (put_self q.state ..), .inr ⟨rid, has⟩⟩)
  rcases Wide.upd_cases e with ⟨-, rfl⟩ | ⟨-, e⟩
  exacts [.inr trivial, .inl ⟨e, rfl⟩]
end Starts
end Graupel.Resets.Mirror.Scene
