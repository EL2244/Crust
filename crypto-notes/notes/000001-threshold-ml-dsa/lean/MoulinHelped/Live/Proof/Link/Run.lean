import MoulinHelped.Live.Proof.Link.AfterCommit
import MoulinHelped.Proof.Blame.Batch
open MoulinMajority
open Common.Hop
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {m m' : CoordRuns G} {z z' : St (Mid G g)} {s s' : State G}

theorem Wp.all {U : Above G} {μ : Mode G (Laws U)} {ι : Sort _} {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α}
    {z : St U} {Q : ι → α → St U → Prop} (h : ∀ i, Wp μ p z (Q i)) : Wp μ p z fun a z' => ∀ i, Q i a z' := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b fun i => h i b hb
  | ask x k ih => rcases x with x | x; exacts [fun r hr => ih _ fun i => h i r hr, fun a z' e => ih _ fun i => h i a z' e]
theorem Wp.of_bind {U : Above G} {μ : Mode G (Laws U)} {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α}
    {f : α → Prog _ _ β} {z : St U} {Q : β → St U → Prop} (h : Wp μ (p.bind f) z Q) : Wp μ p z fun a z' => Wp μ (f a) z' Q := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => rcases x with x | x; exacts [fun r hr => ih _ (h r hr), fun a z' e => ih _ (h a z' e)]
theorem gives_all {ι : Sort _} {p : Coordinator G α} {Q : ι → α → CoordRuns G → St (Mid G g) → Prop} (h : ∀ i, Gives (midMode g) p m z (Q i)) :
    Gives (midMode g) p m z fun a m' z' => ∀ i, Q i a m' z' := Wp.all h
theorem gives_of_map {p : Coordinator G α} {f : α → β} {Q : β → CoordRuns G → St (Mid G g) → Prop} (h : Gives (midMode g) (f <$> p) m z Q) :
    Gives (midMode g) p m z fun a => Q (f a) := Wp.of_bind h

def Sits (c : ℕ) (P : OnlineRun G → Prop) (m : CoordRuns G) (s : State G) : Prop := c ∈ m.online ∧ ∃ a, s.runs[c]? = some a ∧ P a
theorem Sits.keep {c P K} (h : Sits c P m s) (sp : s.Spares K s') (le : m.online ⊆ m'.online) (k : K c) : Sits c P m' s' :=
  let ⟨hc, a, ha, p⟩ := h; ⟨le hc, a, sp.get k ha, p⟩
theorem Sits.lt {c P} (h : Sits c P m s) : c < s.runs.length := let ⟨_, _, ha, _⟩ := h; (List.getElem?_eq_some_iff.1 ha).1
theorem loading_eq (t : Task G) (i key word told) : openMaskedKey t i key word told =
    openBatched t i (2816, 0) (fun o => o .key - o .keyMask) >>= loadEnd t key word told := rfl
variable (g) in
/-- The steps give a deposit after n more messages and not before, and send no more than n. -/
def Dry : PostCommit G (Option ReadyBatch) → ℕ∞ → Prop
  | .ask x k, n => Dry (k (x.at g)) n | .send _ k, n => n ≠ 0 ∧ ∀ r l, Dry (k r l) (n - 1) | .done b, n => n = 0 ∨ b = none | .fail, _ => True
variable (g) in
/-- The steps send at most n messages. -/
def Brief : PostCommit G β → ℕ∞ → Prop
  | .ask x k, n => Brief (k (x.at g)) n | .send _ k, n => n ≠ 0 ∧ ∀ r l, Brief (k r l) (n - 1) | _, _ => True
theorem brief_top (p : PostCommit G β) : Brief g p ⊤ := by
  induction p with
  | ask x k ih => exact ih _
  | send f k ih => exact ⟨nofun, ih⟩
  | _ => trivial
theorem dry_none (p : PostCommit G β) : Dry g ((fun _ => none) <$> p) ⊤ := by
  induction p with
  | ask x k ih => exact ih _
  | send f k ih => exact ⟨nofun, ih⟩
  | done => exact .inr rfl
  | fail => trivial
theorem dry_load (t : Task G) (i key word told) : Dry g (some <$> openMaskedKey t i key word told) 2 := by
  rw [loading_eq, spread_bind]
  refine ⟨by decide, fun r l => ?_⟩
  show Dry g (some <$> (fit G.point t.parties t.f l).elim .fail _) _
  cases fit G.point t.parties t.f l
  · trivial
  refine ⟨by decide, fun r l => ?_⟩
  show Dry g (some <$> (fit G.point t.parties t.f l).elim .fail _) _
  cases fit G.point t.parties t.f l
  exacts [trivial, .inl rfl]
theorem brief_load (t : Task G) (i key word told) : Brief g (openMaskedKey t i key word told) 2 := by
  rw [loading_eq, spread_bind]
  refine ⟨by decide, fun r l => ?_⟩
  beta_reduce
  cases fit G.point t.parties t.f l
  · trivial
  refine ⟨by decide, fun r l => ?_⟩
  beta_reduce
  cases fit G.point t.parties t.f l <;> trivial
variable (g) in
def IsRun (j : Party G) (no : ℕ) (d : Transcript G) (l : Option (ℕ∞ × List (Message G))) (a : OnlineRun G) : Prop :=
  a.party = j ∧ a.own.1 = no ∧ a.transcript = d ∧ ∀ l' ∈ l, a.wait.isSome ∧ a.log.map (·.2) = l'.2 ∧ ∀ k ∈ a.wait, ∀ r x, Dry g (k r x) (l'.1 - l'.2.length)
theorem settle_run {c a} (p : PostCommit G (Option ReadyBatch)) (h : s.runs[c]? = some a) : let r := eval g (State.settle realHooks c p s)
    ∃ a', r.2.runs[c]? = some a' ∧ a'.party = a.party ∧ a'.own.1 = a.own.1 ∧ a'.transcript = a.transcript ∧ ∀ b, r.1 = .sent b → ∀ n ≠ 0, Dry g p n →
      a'.wait.isSome ∧ a'.log.map (·.2) = b :: a.log.map (·.2) ∧ ∀ k ∈ a'.wait, ∀ r x, Dry g (k r x) (n - 1) := by
  induction p generalizing s with
  | done b =>
    refine ⟨a.ready b, (List.getElem?_modify_eq ..).trans (by rw [h]; rfl), rfl, rfl, rfl, fun b' e n hn dry => ?_⟩
    cases dry.resolve_left hn
    simp [State.settle, h, OnlineRun.deposit, eval_pure] at e
  | fail => exact ⟨a, h, rfl, rfl, rfl, nofun⟩
  | send f k =>
    simp only [State.settle, h, Option.elim, realHooks, pure_bind, Option.getD_some, eval_pure, Run.send]
    exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, rfl, rfl, rfl, fun b e n _ dry => by
      cases e; exact ⟨rfl, rfl, fun _ e => by cases e; exact dry.2⟩⟩
  | ask x k ih =>
    simp only [State.settle, h, Option.elim, realHooks, id, eval_bind, eval_serve]
    exact ih (x.at g) (by rw [(served_spec a x _).1]; exact h)
def Gave (j : Party G) (no : ℕ) (x : Vals) (a : OnlineRun G) : Prop := a.party = j ∧ a.own.1 = no ∧ (∃ p, a.result = some (some p)) ∧ a.own.2 .part = x ∧ a.wait = none
theorem settle_last {c a} (p : PostCommit G (Option ReadyBatch)) (h : s.runs[c]? = some a) (hw : a.wait = none) (dry : Dry g p 0) : let r := eval g (State.settle realHooks c p s)
    ∀ b, r.1 = .sent b → ∃ a', r.2.runs[c]? = some a' ∧ Gave a.party a.own.1 b.sum a' := by
  induction p generalizing s with
  | done b =>
    refine fun b' e => ⟨a.ready b, (List.getElem?_modify_eq ..).trans (by rw [h]; rfl), ?_⟩
    simp only [State.settle, h, Option.elim, OnlineRun.deposit, eval_pure] at e
    split_ifs at e with k
    cases e
    obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.1 k.1
    exact ⟨rfl, rfl, ⟨p, rfl⟩, rfl, hw⟩
  | fail => nofun
  | send f k => exact (dry.1 rfl).elim
  | ask x k ih =>
    simp only [State.settle, h, Option.elim, realHooks, id, eval_bind, eval_serve]
    exact ih (x.at g) (by rw [(served_spec a x _).1]; exact h) dry
theorem take_some {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} (tags apart r) (p : Private G) (hw : a.wait.isSome) (hl : a.log ≠ []) :
    (∃ x, a.take tags apart r p = some (.inl x) ∧ ∀ b, x ≠ .sent b) ∨ ∃ k ∈ a.wait, ∃ l, a.take tags apart r p = some (.inr (k r l)) := by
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
theorem next_run {N b l r p} (h : Sits c (IsRun g j no d (some (N, b :: l))) m s) : let y := eval g (State.answer realHooks (.next c r p) s)
    Sits c (IsRun g j no ⟨d.task, r :: d.past⟩ none) m y.2 ∧ ∀ b', y.1 = .sent b' → N - (b :: l).length ≠ 0 →
      Sits c (IsRun g j no ⟨d.task, r :: d.past⟩ (some (N, b' :: b :: l))) m y.2 := by
  obtain ⟨hc, a, ha, rfl, rfl, rfl, h⟩ := h
  obtain ⟨hw, hl, dry⟩ := h _ rfl
  intro y
  simp only [y, answer_next, ha]
  rcases take_some s.tags (fun _ => False) r p hw (fun e => by simp [e] at hl) with ⟨x, e, hx⟩ | ⟨k, hk, x, e⟩ <;> rw [e] <;> dsimp only
  · exact ⟨⟨hc, _, put_get ha _, rfl, rfl, rfl, nofun⟩, fun b' e' => absurd e' (hx b')⟩
  · obtain ⟨a', h1, h2, h3, h4, h5⟩ := settle_run (g := g) (k r x) (put_get ha (a.took r))
    refine ⟨⟨hc, a', h1, h2, h3, h4, nofun⟩, fun b' e' ne => ⟨hc, a', h1, h2, h3, h4, fun _ e => ?_⟩⟩
    cases e
    obtain ⟨u, v, w⟩ := h5 b' e' _ ne (dry k hk r x)
    exact ⟨u, v.trans (congrArg _ hl), by simpa only [tsub_tsub, List.length_cons, Nat.cast_add, Nat.cast_one] using w⟩
theorem next_last {N b l r p} (h : Sits c (IsRun g j no d (some (N, b :: l))) m s) (z : N - (b :: l).length = 0) :
    let y := eval g (State.answer realHooks (.next c r p) s); ∀ b', y.1 = .sent b' → Sits c (Gave j no b'.sum) m y.2 := by
  obtain ⟨hc, a, ha, rfl, rfl, rfl, h⟩ := h
  obtain ⟨hw, hl, dry⟩ := h _ rfl
  intro y
  simp only [y, answer_next, ha]
  rcases take_some s.tags (fun _ => False) r p hw (fun e => by simp [e] at hl) with ⟨x, e, hx⟩ | ⟨k, hk, x, e⟩ <;> rw [e] <;> dsimp only
  · exact fun b' e' => absurd e' (hx b')
  · exact fun b' e' => ⟨hc, settle_last (g := g) (k r x) (put_get ha (a.took r)) rfl (z ▸ dry k hk r x) b' e'⟩
theorem wave_run {ts msg} (h : Sits c (IsRun g j no d none) m s) : let y := eval g (State.answer realHooks (.sign c ts msg) s)
    Sits c (IsRun g j no d none) m y.2 ∧ ∀ b, y.1 = .sent b → s.runs.length < y.2.runs.length ∧
      ∃ a, y.2.runs[s.runs.length]? = some a ∧ IsRun g j no ⟨d.task, { request := (ts, msg) } :: d.past⟩ (some (⊤, [b])) a := by
  obtain ⟨hc, a, ha, rfl, rfl, rfl, h⟩ := h
  intro y
  simp only [y, answer_wave, ha]
  have same : Sits c (IsRun g a.party a.own.1 a.transcript none) m s := ⟨hc, a, ha, rfl, rfl, rfl, h⟩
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
    ⟨by rw [fs.2.1]; simp [State.waved], a', h1, h2, h3, h4, fun _ e' => by cases e'; exact h5 b e ⊤ nofun (dry_none _)⟩⟩
  exact (List.getElem?_append_left (by rwa [List.length_set])).trans (List.getElem?_set_self lt)
theorem brief_run {ts msg v} (h : Sits c (IsRun g j no d none) m s) :
    ∀ u ∈ (fixed g (State.answer realHooks (.fastSign c ts msg v) s)).support, Sits c (IsRun g j no d none) m u.2 := by
  intro u hu
  obtain ⟨hc, a, ha, h'⟩ := id h
  simp only [answer_brief, ha] at hu
  split at hu
  · split_ifs at hu
    · have lt := (List.getElem?_eq_some_iff.1 ha).1
      exact Sits.keep (K := (· ≠ s.runs.length)) ⟨hc, a.left _ ts, (List.getElem?_append_left (by rwa [List.length_set])).trans (List.getElem?_set_self lt),
        h'.1, h'.2.1, h'.2.2.1, nofun⟩ (spares_brief _ _ _ _ u hu) (List.Subset.refl _) lt.ne
    · cases (PMF.mem_support_pure_iff ..).1 hu; exact h
  · cases (PMF.mem_support_pure_iff ..).1 hu; exact h
def SitsW (c : ℕ) (P : OnlineRun G → Bool → Prop) (m : CoordRuns G) (s : State G) : Prop :=
  c ∈ m.online ∧ ∃ a, s.runs[c]? = some a ∧ P a (s.fast.waits.lookup c).isSome
theorem SitsW.lt {c P} (h : SitsW c P m s) : c < s.runs.length := let ⟨_, _, ha, _⟩ := h; (List.getElem?_eq_some_iff.1 ha).1
theorem SitsW.keep {c P K} (h : SitsW c P m s) (sp : s.Spares K s') (le : m.online ⊆ m'.online) (k : K c) : SitsW c P m' s' :=
  let ⟨hc, a, ha, p⟩ := h; ⟨le hc, a, sp.get k ha, by rw [sp.2.2 c h.lt k]; exact p⟩

variable (g) (x : ℕ) (P : OnlineRun G → Bool → Prop)
def Leaves (p : Coordinator G α) (R : α → Prop := fun _ => True) : Prop :=
  ∀ m (z : St (Mid G g)), SitsW x P m z.2.1 → Gives (midMode g) p m z fun a m' z' => m.Le m' ∧ SitsW x P m' z'.2.1 ∧ R a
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
  Gives.move fun _ hr => ⟨.refl _, h.keep (spares_earlyM hy hr fun _ => True) (List.Subset.refl _) trivial, trivial⟩
theorem after {y : OnlineMove G} (hy : ¬ y.Names x) : Leaves g x P (move (.online y)) := fun _ _ h => Gives.move fun _ hr => by
  obtain ⟨u, hu, rfl⟩ := late_memM hr
  exact ⟨.refl _, h.keep (spares_answer_mem y _ u hu) (List.Subset.refl _) hy, trivial⟩
theorem start {j : Party G} {t} : Leaves g x P (move (.start j t) : Coordinator G (Response G)) := early nofun
theorem reply {c r} {p : Private G} : Leaves g x P (move (.reply c r p) : Coordinator G (Response G)) := early nofun
theorem stop {c} : Leaves g x P (move (.abort c) : Coordinator G (Response G)) := early nofun
theorem next {c r} {p : Private G} (h : c ≠ x) : Leaves g x P (move (.online (.next c r p)) : Coordinator G (Response G)) := after h.symm
theorem wave {c ts msg} (h : c ≠ x) : Leaves g x P (move (.online (.sign c ts msg)) : Coordinator G (Response G)) := after h.symm
theorem hear (v : View G) : Leaves g x P (askCorrupt v) := fun _ _ h =>
  Gives.hear fun _ _ hf => ⟨.refl _, h.keep (spares_freeM hf) (List.Subset.refl _) h.1, trivial⟩
theorem drawn (p : PMF α) : Leaves g x P (MoulinHelped.drawn p : Coordinator G α) := fun _ _ h => Gives.drawn fun _ => ⟨.refl _, h, trivial⟩
theorem oracles (p : X α) : Leaves g x P (MoulinHelped.oracles p : Coordinator G α) := fun m z h => by
  refine Wp.bind (p := p.via _) ?_
  induction p with
  | ret a => exact ⟨.refl _, h, trivial⟩
  | draw p k ih => exact fun b _ => ih b
  | ask y k ih => intro r hr; rw [late_eqM hr]; exact ih _
variable {t : Task G}
theorem gather {v opens} {y : Party G → Coordinator G (Response G)} (h : ∀ j ∈ t.parties \ G.corrupt, Leaves g x P (y j)) :
    Leaves g x P (MoulinHelped.gather t v opens y) fun r => ∀ j ∈ t.parties \ G.corrupt, (r.2.2 j).2 ≠ x := fun m z h₀ =>
  (Gives.gather (μ := midMode g) (fun m z => SitsW x P m z.2.1) (fun _ _ _ => True) (fun _ y _ _ => y.2.2 ≠ x)
    (fun j hj m z hI _ => givesM_visit ((h j hj m z hI).mono fun w m₁ z₁ h₁ => ⟨h₁.1.trans (CoordRuns.le_append ..),
      h₁.2.1.keep (.refl (fun _ => True) _) (List.subset_append_left _ _) trivial, hI.lt.ne', fun _ _ _ => ⟨id, fun _ => id⟩⟩))
    (fun m m' z z' hf le hI => ⟨hI.keep (spares_freeM hf) le.2.1 hI.1, fun _ _ _ => id⟩) h₀ fun _ _ => trivial).mono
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
theorem late (i S) (p : PostCommit G β) : ∀ v y new opens c due, (∀ j ∈ t.parties \ G.corrupt, Leaves g x P (y j)) → (new = false → ∀ j ∈ t.parties \ G.corrupt, c j ≠ x) →
    ((new = false) ∨ ∃ f k, p.run g = .send f k) →
    Leaves g x P (coordAfterCommit t i S p v y new opens c due) fun r => ∀ q ∈ r.getRight?, ∀ j ∈ t.parties \ G.corrupt, q.2 j ≠ x := by
  induction p with
  | ask y k ih =>
    intro v y new opens c due h hc first m z hz
    rw [coordAfterCommit]
    refine Gives.bind (givesM_oracles (noDraw_serve' ..) ?_)
    rw [eval_serve]
    exact ih _ _ _ _ _ _ _ h hc first m z hz
  | done b =>
    rintro v y new opens c due h hc (e | ⟨_, _, e⟩)
    · rw [late_done]; exact (gather h).bind fun _ _ => pure (by split_ifs <;> first | (intro q hq; cases hq; exact hc e) | exact nofun)
    · cases e
  | fail =>
    rintro v y new opens c due h hc (e | ⟨_, _, e⟩)
    · rw [late_fail]; exact (gather h).bind fun _ _ => pure (by split_ifs <;> first | (intro q hq; cases hq; exact hc e) | exact nofun)
    · cases e
  | send f k ih =>
    intro v y new opens c due h hc _
    rw [late_fly]
    refine (gather h).bind fun r hr => ite (pure nofun) (ite (pure nofun) ?_)
    have ne : ∀ j ∈ t.parties \ G.corrupt, (if new then fun j => (r.2.2 j).2 else c) j ≠ x := by cases new; exacts [hc rfl, hr]
    cases tested t f (bodies r.2.1)
    · exact pure nofun
    · exact ite (pure fun q hq => by cases hq; exact ne) (ih _ _ _ _ _ _ _ _ (fun j hj => next (ne j hj)) (fun _ => ne) (.inl rfl))
theorem fast (i S) (p : PostCommit G β) : ∀ v y new c, (∀ j ∈ (t.among t.signers).parties \ G.corrupt, Leaves g x P (y j)) →
    (new = false → ∀ j ∈ (t.among t.signers).parties \ G.corrupt, c j ≠ x) → Leaves g x P (fastSession t i S p v y new c) := by
  induction p with
  | ask y k ih => exact fun v y new c h hc => by rw [fastSession]; exact (oracles _).bind fun _ _ => ih _ _ _ _ _ h hc
  | send f k ih =>
    intro v y new c h hc
    rw [fastSession]
    refine (gather h).bind fun r hr => ite pure (ite pure ?_)
    have ne : ∀ j ∈ (t.among t.signers).parties \ G.corrupt, (if new then fun j => (r.2.2 j).2 else c) j ≠ x := by cases new; exacts [hc rfl, hr]
    exact ih _ _ _ _ _ _ (fun j hj => after (ne j hj).symm) fun _ => ne
  | _ => exact fun v y new c h hc => by rw [fastSession]; exacts [(gather h).bind fun _ _ => pure, nofun, nofun]
theorem among_sub (hb : t.signers ⊆ t.parties) {j} (hj : j ∈ (t.among t.signers).parties \ G.corrupt) : j ∈ t.parties \ G.corrupt :=
  sdiff_subset_sdiff (Task.among_old t hb) subset_rfl hj
theorem waves (i S) {c : Party G → ℕ} (hc : ∀ j ∈ t.parties \ G.corrupt, c j ≠ x) (n : ℕ) : ∀ p signed, Leaves g x P (signingSessions t i S c n p signed) := by
  induction n with
  | zero => exact fun _ _ => pure
  | succ n ih =>
    intro p signed
    rw [signingSessions]
    refine (hear _).bind fun a _ => ?_
    split
    · have sub : t.signers ⊆ t.parties := by cases t <;> first | exact filter_subset _ _ | exact empty_subset _
      refine bind (R := fun _ => True) (ite ((fast _ _ _ _ _ true _ (fun j hj => after (y := .fastSign ..) (hc j (among_sub sub hj)).symm) nofun).map _)
        fun m z h => (late _ _ _ _ _ true _ _ _ (fun j hj => wave (hc j hj)) nofun (.inr (signing_flies ..)) m z h).mono
          fun _ _ _ h => ⟨h.1, h.2.1, trivial⟩) fun y _ => ?_
      cases y
      exacts [pure, (hear _).bind fun _ _ => ih _ _]
    · exact pure
theorem batch (S : List (Party G)) (i key K n) : Leaves g x P (MoulinHelped.batch S i key K n) := by
  rw [MoulinHelped.batch]
  refine (earlyAll _ _ _ _ _).bind fun y _ => ?_
  rcases y with y | ⟨κ, h, c⟩
  · exact pure
  refine bind (late _ _ _ _ _ true _ _ _ (fun _ _ => reply) nofun (.inr (loading_flies ..))) fun y hy => ?_
  rcases y with y | ⟨_ | p, c⟩
  exacts [pure, pure, waves _ _ (hy _ rfl) _ _ _]
end Leaves
end MoulinHelped.Live
