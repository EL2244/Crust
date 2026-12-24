import MoulinHelped.Fallback.Proof.Steps
import MoulinHelped.Proof.Blame.Batch
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Link
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {m m' : CoordRuns G} {z z' : St (later G g)} {s s' : State G}

theorem wp_all {U : Above G} {μ : Mode G (Laws U)} {ι : Sort _} {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α}
    {z : St U} {Q : ι → α → St U → Prop} (h : ∀ i, Wp μ p z (Q i)) : Wp μ p z fun a z' => ∀ i, Q i a z' := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b fun i => h i b hb
  | ask x k ih => rcases x with x | x; exacts [fun r hr => ih _ fun i => h i r hr, fun a z' e => ih _ fun i => h i a z' e]
theorem gives_all {ι : Sort _} {p : Coordinator G α} {Q : ι → α → CoordRuns G → St (later G g) → Prop} (h : ∀ i, Gives (strict G g) p m z (Q i)) :
    Gives (strict G g) p m z fun a m' z' => ∀ i, Q i a m' z' := wp_all h
theorem gives_any {p : Coordinator G α} : Gives (strict G g) p m z fun _ _ _ => True := Wp.trivial

def Sits (c : ℕ) (P : OnlineRun G → Prop) (m : CoordRuns G) (s : State G) : Prop := c ∈ m.online ∧ ∃ a, s.runs[c]? = some a ∧ P a
theorem Sits.keep {c P K} (h : Sits c P m s) (sp : s.Spares K s') (le : m.online ⊆ m'.online) (k : K c) : Sits c P m' s' :=
  let ⟨hc, a, ha, p⟩ := h; ⟨le hc, a, sp.get k ha, p⟩
theorem Sits.lt {c P} (h : Sits c P m s) : c < s.runs.length := let ⟨_, _, ha, _⟩ := h; (List.getElem?_eq_some_iff.1 ha).1
/-- The steps send at most n more messages and make no batch ready before that. -/
def Before : ℕ∞ → PostCommit G (Option ReadyBatch) → Prop
  | n, .ask _ k => ∀ y, Before n (k y)
  | n, .send _ k => 0 < n ∧ ∀ r l, Before (n - 1) (k r l)
  | n, .done b => n = 0 ∨ b = none
  | _, .fail => True
/-- The steps send at most n messages. -/
def Within : ℕ∞ → PostCommit G β → Prop
  | n, .ask _ k => ∀ y, Within n (k y)
  | n, .send _ k => 0 < n ∧ ∀ r l, Within (n - 1) (k r l)
  | _, _ => True
theorem within_top (p : PostCommit G β) : Within ⊤ p := by
  induction p with
  | ask x k ih => exact ih
  | send f k ih => exact ⟨by simp, ih⟩
  | _ => trivial
theorem before_top (p : PostCommit G β) : Before ⊤ ((fun _ => none) <$> p) := by
  induction p with
  | ask x k ih => exact ih
  | send f k ih => exact ⟨by simp, ih⟩
  | done => exact .inr rfl
  | fail => trivial
theorem load_two (t : Task G) (i key word told) : Within 2 (openMaskedKey t i key word told) ∧ Before 2 (some <$> openMaskedKey t i key word told) := by
  rw [show openMaskedKey t i key word told = openBatched t i _ _ 0 _ >>= _ from rfl, spread_bind]
  refine ⟨⟨by decide, fun _ l => ?_⟩, by decide, fun _ l => ?_⟩ <;> beta_reduce <;> cases fit G.point t.parties t.f l
  · trivial
  · refine ⟨by decide, fun _ l => ?_⟩
    beta_reduce
    cases fit G.point t.parties t.f l
    exacts [trivial, fun _ => trivial]
  · trivial
  · refine ⟨by decide, fun _ l => ?_⟩
    beta_reduce
    cases fit G.point t.parties t.f l
    exacts [trivial, fun _ => .inl (by decide)]
def IsRun (j : Party G) (no : ℕ) (d : Transcript G) (l : Option (ℕ∞ × List (Message G))) (a : OnlineRun G) : Prop :=
  a.party = j ∧ a.own.1 = no ∧ a.transcript = d ∧ ∀ l' ∈ l, a.wait.isSome ∧ a.log.map (·.2) = l'.2 ∧ ∀ k ∈ a.wait, ∀ r e, Before (l'.1 - l'.2.length) (k r e)
theorem settle_run {c a} (p : PostCommit G (Option ReadyBatch)) (h : s.runs[c]? = some a) : let r := eval g (State.settle realHooks c p s)
    ∃ a', r.2.runs[c]? = some a' ∧ a'.party = a.party ∧ a'.own.1 = a.own.1 ∧ a'.transcript = a.transcript ∧
      ∀ b, r.1 = .sent b → ∀ n, 0 < n → Before n p →
        a'.wait.isSome ∧ a'.log.map (·.2) = b :: a.log.map (·.2) ∧ ∀ k ∈ a'.wait, ∀ r e, Before (n - 1) (k r e) := by
  induction p generalizing s with
  | done b => 
    simp only [State.settle, h, Option.elim, eval_pure]
    refine ⟨a.ready b, (List.getElem?_modify_eq ..).trans (by rw [h]; rfl), rfl, rfl, rfl, fun b' e n hn hb => ?_⟩
    obtain rfl := hb.resolve_left hn.ne'
    simp [OnlineRun.deposit] at e
  | fail => exact ⟨a, h, rfl, rfl, rfl, nofun⟩
  | send f k =>
    simp only [State.settle, h, Option.elim, realHooks, pure_bind, Option.getD_some, eval_pure, Run.send]
    exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, rfl, rfl, rfl, fun b e n _ hb => by cases e; exact ⟨rfl, rfl, fun _ e => by cases e; exact hb.2⟩⟩
  | ask x k ih =>
    simp only [State.settle, h, Option.elim, realHooks, id, eval_bind, eval_serve]
    obtain ⟨a', h1, h2, h3, h4, h5⟩ := ih (x.at g) (s := s.served a x (x.at g)) (by rw [(served_spec a x _).1]; exact h)
    exact ⟨a', h1, h2, h3, h4, fun b e n hn hb => h5 b e n hn (hb _)⟩
theorem take_some {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} (tags apart r) (p : Private G) (hw : a.wait.isSome) (hl : a.log ≠ []) :
    (∃ x, a.take tags apart r p = some (.inl x) ∧ ∀ b, x ≠ .sent b) ∨ ∃ k ∈ a.wait, ∃ e, a.take tags apart r p = some (.inr (k r e)) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨⟨f, b⟩, hb⟩ : ∃ y, a.log.head? = some y := by cases e : a.log; exacts [absurd e hl, ⟨_, rfl⟩]
  simp only [Run.take, hk, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  split_ifs
  all_goals first | exact .inl ⟨_, rfl, nofun⟩ | skip
  all_goals
    generalize Finset.min (α := Party G) _ = u
    rcases u with _ | u
    · exact .inr ⟨k, rfl, _, rfl⟩
    · exact .inl ⟨_, rfl, nofun⟩
variable {j : Party G} {no c : ℕ} {d : Transcript G}
theorem next_run {N b l r p} (h : Sits c (IsRun j no d (some (N, b :: l))) m s) : let y := eval g (State.answer realHooks (.next c r p) s)
    Sits c (IsRun j no ⟨d.task, r :: d.past⟩ none) m y.2 ∧ ∀ b', y.1 = .sent b' → 0 < N - (b :: l).length →
      Sits c (IsRun j no ⟨d.task, r :: d.past⟩ (some (N, b' :: b :: l))) m y.2 := by
  obtain ⟨hc, a, ha, rfl, rfl, rfl, h⟩ := h
  obtain ⟨hw, hl, hb⟩ := h _ rfl
  intro y
  simp only [y, answer_next, ha]
  rcases take_some s.tags (fun _ => False) r p hw (fun e => by simp [e] at hl) with ⟨x, e, hx⟩ | ⟨k, hk, q, e⟩ <;> rw [e] <;> dsimp only
  · exact ⟨⟨hc, _, put_get ha _, rfl, rfl, rfl, nofun⟩, fun b' e' => absurd e' (hx b')⟩
  · obtain ⟨a', h1, h2, h3, h4, h5⟩ := settle_run (g := g) (k r q) (put_get ha (a.took r))
    exact ⟨⟨hc, a', h1, h2, h3, h4, nofun⟩, fun b' e' lt =>
      ⟨hc, a', h1, h2, h3, h4, fun _ e => by
        cases e
        obtain ⟨u1, u2, u3⟩ := h5 b' e' _ lt (hb k hk r q)
        exact ⟨u1, u2.trans (congrArg _ hl), by rw [List.length_cons (as := b :: l), Nat.cast_succ, ← tsub_tsub]; exact u3⟩⟩⟩
theorem wave_run {ts msg} (h : Sits c (IsRun j no d none) m s) : let y := eval g (State.answer realHooks (.sign c ts msg) s)
    Sits c (IsRun j no d none) m y.2 ∧ ∀ b, y.1 = .sent b → s.runs.length < y.2.runs.length ∧
      ∃ a, y.2.runs[s.runs.length]? = some a ∧ IsRun j no ⟨d.task, { request := (ts, msg) } :: d.past⟩ (some (⊤, [b])) a := by
  obtain ⟨hc, a, ha, rfl, rfl, rfl, h⟩ := h
  intro y
  simp only [y, answer_wave, ha]
  have same : Sits c (IsRun a.party a.own.1 a.transcript none) m s := ⟨hc, a, ha, rfl, rfl, rfl, h⟩
  rcases a.result with _ | _ | pool <;> dsimp only
  · exact ⟨same, nofun⟩
  · exact ⟨same, nofun⟩
  split_ifs
  swap
  · exact ⟨same, nofun⟩
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have fs := settle_frame (g := g) s.runs.length ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg) (s.waved c a pool ts msg)
  obtain ⟨a', h1, h2, h3, h4, h5⟩ := settle_run (g := g) ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg)
    (waved_get (s := s) (c := c) (a := a) (pool := pool) (ts := ts) (msg := msg))
  refine ⟨⟨hc, a.left pool ts, (fs.2.2 _ lt.ne).trans ?_, rfl, rfl, rfl, nofun⟩, fun b e =>
    ⟨by rw [fs.2.1]; simp [State.waved], a', h1, h2, h3, h4, fun _ e' => by cases e'; exact h5 b e ⊤ (by simp) (before_top _)⟩⟩
  exact (List.getElem?_append_left (by rwa [List.length_set])).trans (List.getElem?_set_self lt)
theorem brief_run {ts msg x} (h : Sits c (IsRun j no d none) m s) :
    ∀ u ∈ (fixed g (State.answer realHooks (.fastSign c ts msg x) s)).support, Sits c (IsRun j no d none) m u.2 := by
  obtain ⟨hc, a, ha, rfl, rfl, rfl, h⟩ := h
  intro u hu
  have same : Sits c (IsRun a.party a.own.1 a.transcript none) m s := ⟨hc, a, ha, rfl, rfl, rfl, h⟩
  have stay (e : u ∈ (fixed g (pure (.quiet, s) : X (Response G × State G))).support) : Sits c (IsRun a.party a.own.1 a.transcript none) m u.2 := by
    rw [fixed_pure, PMF.mem_support_pure_iff] at e; subst e; exact same
  simp only [answer_brief, ha] at hu
  rcases e : a.result with _ | _ | pool <;> rw [e] at hu <;> dsimp only at hu
  · exact stay hu
  · exact stay hu
  split_ifs at hu
  swap
  · exact stay hu
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  exact ⟨hc, a.left pool ts, (spares_brief _ _ _ _ u hu).get lt.ne
    ((List.getElem?_append_left (by rwa [List.length_set])).trans (List.getElem?_set_self lt)), rfl, rfl, rfl, nofun⟩

variable (g) (x : ℕ) (P : OnlineRun G → Prop)
def Leaves (p : Coordinator G α) (R : α → Prop := fun _ => True) : Prop :=
  ∀ m (z : St (later G g)), Sits x P m z.2.1 → Gives (strict G g) p m z fun a m' z' => m.Le m' ∧ Sits x P m' z'.2.1 ∧ R a
variable {g x P}
namespace Leaves
variable {p p' : Coordinator G α} {R : α → Prop}
theorem pure {a : α} (h : R a := by trivial) : Leaves g x P (Pure.pure a : Coordinator G α) R := fun _ _ h' => Gives.pure ⟨.refl _, h', h⟩
theorem bind {f : α → Coordinator G β} {R' : β → Prop} (h : Leaves g x P p R) (hf : ∀ a, R a → Leaves g x P (f a) R') : Leaves g x P (p >>= f) R' :=
  fun m z h' => Gives.bind ((h m z h').mono fun a m' z' e => (hf a e.2.2 m' z' e.2.1).mono fun _ _ _ e' => ⟨e.1.trans e'.1, e'.2⟩)
theorem map (f : α → β) (h : Leaves g x P p) : Leaves g x P (f <$> p) := fun m z h' => Gives.map (h m z h')
theorem ite {c : Prop} [Decidable c] (h : Leaves g x P p R) (h' : Leaves g x P p' R) : Leaves g x P (if c then p else p') R := by
  split_ifs; exacts [h, h']
theorem early {y : Move G} (hy : ∀ y', y ≠ .online y') : Leaves g x P (move y) := fun _ _ h =>
  Gives.move fun _ hr => ⟨.refl _, h.keep (spares_early hy hr fun _ => True) (List.Subset.refl _) trivial, trivial⟩
theorem after {y : OnlineMove G} (hy : ¬ y.Names x) : Leaves g x P (move (.online y)) := fun _ _ h =>
  Gives.after_mem fun u hu => ⟨.refl _, h.keep (spares_answer_mem y _ u hu) (List.Subset.refl _) hy, trivial⟩
theorem start {j : Party G} {t} : Leaves g x P (move (.start j t) : Coordinator G (Response G)) := early nofun
theorem reply {c r} {p : Private G} : Leaves g x P (move (.reply c r p) : Coordinator G (Response G)) := early nofun
theorem stop {c} : Leaves g x P (move (.abort c) : Coordinator G (Response G)) := early nofun
theorem next {c r} {p : Private G} (h : c ≠ x) : Leaves g x P (move (.online (.next c r p)) : Coordinator G (Response G)) := after h.symm
theorem wave {c ts msg} (h : c ≠ x) : Leaves g x P (move (.online (.sign c ts msg)) : Coordinator G (Response G)) := after h.symm
theorem onward {c r v} (h : c ≠ x) : Leaves g x P (move (.online (.fastNext c r v)) : Coordinator G (Response G)) := after h.symm
theorem brief {c ts msg v} (h : c ≠ x) : Leaves g x P (move (.online (.fastSign c ts msg v)) : Coordinator G (Response G)) := after h.symm
theorem hear (v : View G) : Leaves g x P (askCorrupt v) := fun _ _ h =>
  Gives.hear fun _ _ hf => ⟨.refl _, h.keep (spares_free hf) (List.Subset.refl _) h.1, trivial⟩
theorem drawn (p : PMF α) : Leaves g x P (MoulinHelped.drawn p : Coordinator G α) := fun _ _ h => Gives.drawn fun _ => ⟨.refl _, h, trivial⟩
theorem oracles (p : X α) : Leaves g x P (MoulinHelped.oracles p : Coordinator G α) := fun m z h => by
  refine Wp.bind (p := p.via _) ?_
  induction p with
  | ret a => exact ⟨.refl _, h, trivial⟩
  | draw p k ih => exact fun b _ => ih b
  | ask y k ih => intro r hr; rw [late_eq hr]; exact ih _
variable {t : Task G}
theorem gather {v opens} {y : Party G → Coordinator G (Response G)} (h : ∀ j ∈ t.parties \ G.corrupt, Leaves g x P (y j)) :
    Leaves g x P (MoulinHelped.gather t v opens y) fun r => ∀ j ∈ t.parties \ G.corrupt, (r.2.2 j).2 ≠ x := fun m z h₀ =>
  (Gives.gather (μ := strict G g) (fun m z => Sits x P m z.2.1) (fun _ _ _ => True) (fun _ y _ _ => y.2.2 ≠ x)
    (fun j hj m z hI _ => Gives.visit_late ((h j hj m z hI).mono fun w m₁ z₁ h₁ => ⟨h₁.1.trans (CoordRuns.le_append ..),
      h₁.2.1.keep (.refl (fun _ => True) _) (List.subset_append_left _ _) trivial, hI.lt.ne', fun _ _ _ => ⟨id, fun _ => id⟩⟩))
    (fun m m' z z' hf le hI => ⟨hI.keep (spares_free hf) le.2.1 hI.1, fun _ _ _ => id⟩) h₀ fun _ _ => trivial).mono
    fun _ _ _ ⟨h₀, h₁, _, _, h₂⟩ => ⟨h₀, h₁, h₂⟩
theorem ending (h : RoundLog G) (c) : Leaves g x P (h.discloseAndReplay t c) := by
  rw [ending_eq]; exact (gather fun _ _ => stop).bind fun _ _ => pure
theorem earlyAll (key) (p : PreCommit G (PrepResult G)) : ∀ h v c, Leaves g x P (coordBeforeCommit t key p h v c) := by
  induction p with
  | ask x => exact x.elim
  | done => exact fun _ _ _ => pure
  | fail => exact fun h _ c => (ending h c).map _
  | send f k ih =>
    intro h v c
    rw [early_fly_eq]
    refine (gather fun _ _ => ite start reply).bind fun y _ => ite pure (bind (R := fun _ => True) (ite (drawn _) pure) fun h₁ _ =>
      bind (R := fun _ => True) (ite ((oracles _).map _) (ite pure ?_)) fun r _ => ite pure (ite ((ending _ _).map _) (ih _ _ _ _ _)))
    rcases h.rounds.length with _ | _ | _ | _ | n
    exacts [pure, pure, drawn _, (oracles _).map _, pure]
theorem last_right {A B : Type} {c : Prop} [Decidable c] {a : A} {b q : B} (h : q ∈ (if c then Sum.inl a else Sum.inr b).getRight?) : q = b := by
  split_ifs at h <;> cases h; rfl
theorem late (i S) (p : PostCommit G β) : ∀ v y new opens c due, (∀ j ∈ t.parties \ G.corrupt, Leaves g x P (y j)) → (new = false → ∀ j ∈ t.parties \ G.corrupt, c j ≠ x) →
    ((new = false) ∨ ∃ f k, p.run g = .send f k) →
    Leaves g x P (coordAfterCommit t i S p v y new opens c due) fun r => ∀ q ∈ r.getRight?, ∀ j ∈ t.parties \ G.corrupt, q.2 j ≠ x := by
  induction p with
  | ask y k ih =>
    intro v y new opens c due h hc first m z hz
    rw [coordAfterCommit]
    refine Gives.bind (Gives.oracles_eval (noDraw_serve' ..) ?_)
    rw [eval_serve]
    exact ih _ _ _ _ _ _ _ h hc first m z hz
  | done b =>
    rintro v y new opens c due h hc (e | ⟨_, _, e⟩)
    · rw [late_done]; exact (gather h).bind fun _ _ => pure fun q hq => by rw [last_right hq]; exact hc e
    · cases e
  | fail =>
    rintro v y new opens c due h hc (e | ⟨_, _, e⟩)
    · rw [late_fail]; exact (gather h).bind fun _ _ => pure fun q hq => by rw [last_right hq]; exact hc e
    · cases e
  | send f k ih =>
    intro v y new opens c due h hc _
    rw [late_fly]
    refine (gather h).bind fun r hr => ite (pure nofun) (ite (pure nofun) ?_)
    have ne : ∀ j ∈ t.parties \ G.corrupt, (if new then fun j => (r.2.2 j).2 else c) j ≠ x := by cases new; exacts [hc rfl, hr]
    cases tested t f (bodies r.2.1)
    · exact pure nofun
    · exact ite (pure fun q hq => by cases hq; exact ne) (ih _ _ _ _ _ _ _ _ (fun j hj => next (ne j hj)) (fun _ => ne) (.inl rfl))
theorem of_map {f : α → β} {R : β → Prop} (h : Leaves g x P (f <$> p) R) : Leaves g x P p fun a => R (f a) := fun m z h' => gives_of_map (h m z h')
theorem weak (h : Leaves g x P p R) : Leaves g x P p := fun m z h' => (h m z h').mono fun _ _ _ e => ⟨e.1, e.2.1, trivial⟩
theorem seen (i S) (p : PostCommit G β) {v y new opens c due} (h : ∀ j ∈ t.parties \ G.corrupt, Leaves g x P (y j))
    (hc : new = false → ∀ j ∈ t.parties \ G.corrupt, c j ≠ x) (first : (new = false) ∨ ∃ f k, p.run g = .send f k) :
    Leaves g x P (seenAfterCommit t i S p v y new opens c due) fun r => ∀ q ∈ r.getRight?, ∀ j ∈ t.parties \ G.corrupt, q.2.1 j ≠ x := fun m z hz =>
  (of_map (same_late t i S p v y new opens c due ▸ late i S p v y new opens c due h hc first) m z hz).mono fun r _ _ e =>
    ⟨e.1, e.2.1, fun q hq => by cases r <;> cases hq; exact e.2.2 _ rfl⟩
theorem short (i S) {held} (p : PostCommit G β) : ∀ v y new c, (∀ j ∈ (t.among t.signers).parties \ G.corrupt, Leaves g x P (y j)) →
    (new = false → ∀ j ∈ (t.among t.signers).parties \ G.corrupt, c j ≠ x) → Leaves g x P (seenFourRounds t i S held p v y new c) := by
  induction p with
  | ask y k ih => exact fun v y new c h hc => (oracles _).bind fun _ _ => ih _ _ _ _ _ h hc
  | done b => exact fun v y new c h hc => (gather h).bind fun _ _ => pure
  | fail => exact fun v y new c h hc => (gather h).bind fun _ _ => pure
  | send f k ih =>
    intro v y new c h hc
    rw [seenFourRounds]
    refine (gather h).bind fun r hr => ite pure (ite pure ?_)
    have ne : ∀ j ∈ (t.among t.signers).parties \ G.corrupt, (if new then fun j => (r.2.2 j).2 else c) j ≠ x := by cases new; exacts [hc rfl, hr]
    exact (ih _ _ _ _ _ _ (fun j hj => onward (ne j hj)) fun _ => ne).bind fun _ _ => pure
theorem among_sub : (t.among t.signers).parties ⊆ t.parties := by
  cases t
  exacts [Subset.refl _, Task.keepers_old _, Subset.refl _]
theorem one (b i S) {c : Party G → ℕ} {p ts msg} {a : CorruptReply G} {k} (h : ∀ j ∈ t.parties \ G.corrupt, Leaves g x P (move (.online (.sign (c j) ts msg)) : Coordinator G (Response G)))
    (h' : ∀ j ∈ t.parties \ G.corrupt, Leaves g x P (move (.online (.fastSign (c j) ts msg (sharedPad t a j))) : Coordinator G (Response G))) :
    Leaves g x P (onePhase t b i S c p ts msg a k) :=
  ite (map _ (seen (new := true) _ _ _ h nofun (.inr (signing_flies ..))).weak) (map _ (short _ _ _ _ _ true _ (fun j hj => h' j (mem_sdiff.2 ⟨among_sub (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩)) nofun))
theorem phases (b i S) {c : Party G → ℕ} (hc : ∀ j ∈ t.parties \ G.corrupt, c j ≠ x) (n : ℕ) :
    ∀ p signed M, Leaves g x P (Fallback.phases t b i S c n p signed M) := by
  induction n with
  | zero => exact fun _ _ _ => pure
  | succ n ih =>
    intro p signed M
    rw [phases_succ]
    refine (hear _).bind fun a _ => ?_
    split
    · exact bind (one b i S (fun j hj => wave (hc j hj)) fun j hj => brief (hc j hj)) fun y _ => ite pure ((oracles _).bind fun _ _ => ih _ _ _)
    · exact pure
theorem batch (S : List (Party G)) (i key K n M) : Leaves g x P (Fallback.batch S i key K n M) := by
  rw [Fallback.batch]
  refine (earlyAll _ _ _ _ _).bind fun y _ => ?_
  rcases y with y | ⟨κ, h, c⟩
  · exact pure
  refine bind (seen (new := true) _ _ _ (fun _ _ => reply) nofun (.inr (loading_flies ..))) fun y hy => ?_
  rcases y with y | ⟨_ | p, c, l⟩
  exacts [pure, pure, phases _ _ _ (hy _ rfl) _ _ _ _]
theorem life (key K) (n : ℕ) : ∀ p M, Leaves g x P (Fallback.lifetime key K n p M) := by
  induction n with
  | zero => exact fun _ _ => pure
  | succ n ih =>
    intro p M
    rw [Fallback.lifetime]
    refine (hear _).bind fun a _ => ?_
    split
    · exact bind (batch _ _ _ _ _ _) fun _ _ => bind (ih _ _) fun _ _ => pure
    · exact pure
end Leaves
end MoulinHelped.Fallback.Link
