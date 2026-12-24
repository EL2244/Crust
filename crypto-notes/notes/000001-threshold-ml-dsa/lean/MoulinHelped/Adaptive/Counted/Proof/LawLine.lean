import MoulinHelped.Adaptive.Counted.Proof.Stored
/-! # The runs after the commit point, and who has spoken in each round of four -/
noncomputable section
namespace MoulinHelped.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup}

/-- The number of the run and the step behind each message. -/
abbrev Spoke (G : Setup) := Transcript G → Party G → Option (ℕ × Outgoing G OutputShares)
namespace Lines
/-- The steps end without a ready batch. -/
def Bare : PostCommit G (Option ReadyBatch) → Prop
  | .done b => b = none | .fail => True | .send _ k => ∀ r l, Bare (k r l) | .ask _ k => ∀ y, Bare (k y)
/-- The steps send n messages at most, and no test stops any but the last of n. -/
def Left : PostCommit G Unit → ℕ → Prop
  | .ask _ k, n => ∀ y, Left (k y) n
  | .send f k, n => 0 < n ∧ (1 < n → ∀ v, f.holds v) ∧ ∀ r, Left (k r 0) (n - 1)
  | _, _ => True
/-- Two runs of one party with one first reply. -/
def Kin (a b : OnlineRun G) : Prop := a.party = b.party ∧ a.transcript.past.getLast? = b.transcript.past.getLast?
/-- The first reply names a run that has passed its commit point, and the number of the session gives the task. -/
def Came (w : World G) (a : OnlineRun G) : Prop :=
  (∃ r ∈ a.transcript.past.getLast?, ∃ c, r.nonces a.party = .inl c ∧ ∃ b ∈ w.runs[c]?, b.result.isSome) ∧
    ∃ I ∈ w.committed[a.own.1]?, a.transcript.task = I.1.1.afterCommit ∧ I.1.1.Ok ∧ a.party ∈ I.1.1.parties ∪ I.1.1.receivers
abbrev Waits (G : Setup) := List (ℕ × (Broadcast G → (Party G → Vals) → PostCommit G Unit))
/-- The transcript k replies before d. -/
abbrev back (d : Transcript G) (k : ℕ) : Transcript G := ⟨d.task, d.past.drop k⟩
/-- The party of the run may sign in four rounds. -/
def Signs (a : OnlineRun G) : Prop := a.party ∈ a.transcript.task.signers
/-- A run of a phase of four rounds that has begun on the replies e, at a signer that stands. -/
def Short (F : Finset (Party G)) (e : List (Broadcast G)) (a : OnlineRun G) : Prop :=
  a.party ∉ F ∧ Signs a ∧ a.wait = none ∧ e ≠ []
/-- What holds of the runs R, the waiting rounds W, the places M of padded messages and the table S of their senders. A signing session c has
begun on the replies e c, and e c is empty for a run that has come over a commit point. -/
structure Line (F : Finset (Party G)) (w : World G) (R : ℕ → Option (OnlineRun G)) (W : Waits G) (M : List (Party G × Transcript G))
    (S : Spoke G) (e : ℕ → List (Broadcast G)) : Prop where
  came : ∀ c a, R c = some a → Came w a
  stem : ∀ c a, R c = some a → e c <:+ a.transcript.past ∧ (e c ≠ [] → a.result.join = none ∧ ∀ k ∈ a.wait, ∀ r l, Bare (k r l))
  idle : ∀ c a, R c = some a → (a.party ∈ F → a.result.join = none) ∧ (a.party ∈ F ∨ a.result.join ≠ none → a.wait = none)
  pair : ∀ c c' a a', R c = some a → R c' = some a' → c ≠ c' → Kin a a' →
    (e c = [] → a.wait = none ∧ ∃ r, e c' = r :: a.transcript.past ∧ ∀ p ∈ a.result.join, ∃ τ ∈ r.request.1, p.image τ = none) ∧
    (e c ≠ [] → e c' ≠ [] → e c ≠ e c' ∧ (e c).length = (e c').length)
  waits : ∀ y ∈ W, ∃ a, R y.1 = some a ∧ Short F (e y.1) a ∧ a.transcript.past.length + 1 = (e y.1).length + a.log.length ∧
    (a.log.length ≤ 3 → ∀ k < a.log.length, (a.party, back a.transcript k) ∈ M) ∧ ∀ r, Left (y.2 r 0) (4 - a.log.length)
  marks : ∀ i d, (i, d) ∈ M → (S d i).isSome
  spoke : ∀ d i c f, S d i = some (c, f) → ∃ a m, R c = some a ∧ a.party = i ∧ a.transcript.task = d.task ∧ e c ≠ [] ∧ e c <:+ d.past ∧
    d.past <:+ a.transcript.past ∧ d.past.length = (e c).length + m ∧ m ≤ 3 ∧ a.log.reverse[m]?.map (·.1) = some f ∧ ∀ k ≤ m, (i, back d k) ∈ M

variable {F F' : Finset (Party G)} {w w' : World G} {R R' : ℕ → Option (OnlineRun G)} {W W' : Waits G} {M : List (Party G × Transcript G)}
  {S : Spoke G} {e : ℕ → List (Broadcast G)} {a a' b : OnlineRun G} {c c' : ℕ}
theorem last_of_suffix {α : Type} {l l' : List α} (h : l <:+ l') (n : l ≠ []) : l'.getLast? = l.getLast? := by
  obtain ⟨u, rfl⟩ := h
  exact List.getLast?_append_of_ne_nil _ n
theorem Came.ne_nil (h : Came w a) : a.transcript.past ≠ [] := fun q => by obtain ⟨⟨r, x, -⟩, -⟩ := h; rw [q] at x; cases x
/-- The run goes on. -/
structure Later (a a' : OnlineRun G) : Prop where
  (party : a'.party = a.party) (task : a'.transcript.task = a.transcript.task) (no : a'.own.1 = a.own.1)
  (past : a.transcript.past <:+ a'.transcript.past) (log : a.log <:+ a'.log)
theorem Came.later (h : Came w a) (l : Later a a') : Came w a' := by
  unfold Came
  rw [l.party, l.task, l.no, last_of_suffix l.past h.ne_nil]; exact h
theorem Kin.later (h : Kin a' b) (l : Later a a') (x : Came w a) : Kin a b :=
  ⟨l.party ▸ h.1, (last_of_suffix l.past x.ne_nil).symm.trans h.2⟩
theorem Kin.symm (h : Kin a b) : Kin b a := ⟨h.1.symm, h.2.symm⟩
/-- Results and commits stay. -/
def Kept (w w' : World G) : Prop :=
  (∀ (c : ℕ) b, w.runs[c]? = some b → b.result.isSome → ∃ b' ∈ w'.runs[c]?, b'.result.isSome) ∧ w.committed <+: w'.committed
theorem Came.kept (h : Came w a) (k : Kept w w') : Came w' a := by
  obtain ⟨⟨r, x, c, y, b, hb, z⟩, I, hI, u⟩ := h
  obtain ⟨v, q⟩ := k.2
  exact ⟨⟨r, x, c, y, k.1 c b hb z⟩, I, q ▸ (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hI).1).trans hI, u⟩
theorem Line.kept (h : Line F w R W M S e) (k : Kept w w') : Line F w' R W M S e :=
  { h with came := fun c a x => (h.came c a x).kept k }
theorem Line.fewer (h : Line F w R W M S e) (k : W' ⊆ W) : Line F w R W' M S e := { h with waits := fun y m => h.waits y (k m) }

/-- The run says nothing new. It may stop, or spend attempts. -/
structure Calm (F F' : Finset (Party G)) (a a' : OnlineRun G) : Prop where
  (party : a'.party = a.party) (told : a'.transcript = a.transcript) (no : a'.own.1 = a.own.1) (log : a'.log = a.log)
  (wait : a'.wait = a.wait ∨ a'.wait = none)
  (pool : ∀ p' ∈ a'.result.join, ∃ p ∈ a.result.join, ∀ τ, p.image τ = none → p'.image τ = none)
  (fell : a.party ∈ F' → a.party ∈ F ∨ a'.wait = none ∧ a'.result.join = none)
theorem Calm.later (h : Calm F F' a a') : Later a a' := ⟨h.party, by rw [h.told], h.no, by rw [h.told], by rw [h.log]⟩
theorem Calm.dry (h : Calm F F' a a') (x : a.result.join = none) : a'.result.join = none :=
  Option.eq_none_iff_forall_not_mem.2 fun p' m => let ⟨_, y, _⟩ := h.pool p' m; nomatch x.symm.trans y
theorem Calm.rest (h : Calm F F' a a') (x : a.wait = none) : a'.wait = none := h.wait.elim (·.trans x) id
theorem Line.calm (h : Line F w R W M S e) (g : ℕ → OnlineRun G → OnlineRun G) (hR : ∀ c, R' c = (R c).map (g c))
    (k : ∀ c a, R c = some a → Calm F F' a (g c a)) (hW : ∀ y ∈ W', y ∈ W ∧ ∀ a, R y.1 = some a → a.party ∉ F') : Line F' w R' W' M S e := by
  have old {c a'} (x : R' c = some a') : ∃ a, R c = some a ∧ Calm F F' a a' := by
    obtain ⟨a, y, rfl⟩ := Option.map_eq_some_iff.1 ((hR c).symm.trans x); exact ⟨a, y, k c a y⟩
  have new {c a} (x : R c = some a) : R' c = some (g c a) := by rw [hR, x]; rfl
  refine ⟨fun c a' x => ?_, fun c a' x => ?_, fun c a' x => ?_, fun c c' a' b' x y n q => ?_, fun y m => ?_, h.marks, fun d i c f x => ?_⟩
  · obtain ⟨a, y, u⟩ := old x; exact (h.came c a y).later u.later
  · obtain ⟨a, y, u⟩ := old x
    refine ⟨u.told ▸ (h.stem c a y).1, fun n => ⟨u.dry ((h.stem c a y).2 n).1, fun k m => ((h.stem c a y).2 n).2 k ?_⟩⟩
    exact u.wait.elim (· ▸ m) fun z => nomatch z.symm.trans m
  · obtain ⟨a, y, u⟩ := old x
    have := h.idle c a y
    rw [u.party]
    refine ⟨fun m => (u.fell m).elim (fun z => u.dry (this.1 z)) (·.2), fun m => m.elim (fun m => (u.fell m).elim (fun z => u.rest (this.2 (.inl z))) (·.1))
      fun z => u.rest (this.2 (.inr fun v => z (u.dry v)))⟩
  · obtain ⟨a, x, u⟩ := old x; obtain ⟨b, y, v⟩ := old y
    have := h.pair c c' a b x y n ((((q.later u.later (h.came c a x)).symm).later v.later (h.came c' b y)).symm)
    refine ⟨fun z => ?_, this.2⟩
    obtain ⟨t, r, p, s⟩ := this.1 z
    refine ⟨u.rest t, r, u.told ▸ p, fun p' m => ?_⟩
    obtain ⟨p, m, o⟩ := u.pool p' m
    exact (s p m).imp fun τ z => ⟨z.1, o τ z.2⟩
  · obtain ⟨a, x, u, v⟩ := h.waits y (hW y m).1
    have q := k _ a x
    refine ⟨_, new x, ⟨q.party ▸ (hW y m).2 a x, by unfold Signs; rw [q.party, q.told]; exact u.2.1, q.rest u.2.2.1, u.2.2.2⟩, ?_⟩
    rw [q.party, q.told, q.log]; exact v
  · obtain ⟨a, m, y, u⟩ := h.spoke d i c f x
    have q := k _ a y
    refine ⟨_, m, new y, ?_⟩
    rw [q.party, q.told, q.log]; exact u

/-- Run c, which is a, may act: it waits in no round of four, its party stands, and it is alone until its batch is ready. -/
def Busy (F : Finset (Party G)) (R : ℕ → Option (OnlineRun G)) (W : Waits G) (e : ℕ → List (Broadcast G)) (c : ℕ) (a : OnlineRun G) : Prop :=
  R c = some a ∧ (∀ y ∈ W, y.1 ≠ c) ∧ a.party ∉ F ∧ (e c = [] → ∀ c' b, c' ≠ c → R c' = some b → ¬ Kin a b)
theorem Line.put (h : Line F w R W M S e) (u : Busy F R W e c a) (l : Later a a')
    (x : e c ≠ [] → a'.result.join = none ∧ ∀ k ∈ a'.wait, ∀ r l, Bare (k r l)) (y : a'.result.join ≠ none → a'.wait = none) :
    Line F w (update R c (some a')) W M S e ∧ Busy F (update R c (some a')) W e c a' := by
  have came := h.came c a u.1
  have old {c' b} (q : update R c (some a') c' = some b) : c' = c ∧ b = a' ∨ c' ≠ c ∧ R c' = some b := by
    by_cases n : c' = c
    · subst n; rw [update_self] at q; exact .inl ⟨rfl, (Option.some.inj q).symm⟩
    · rw [update_of_ne n] at q; exact .inr ⟨n, q⟩
  refine ⟨⟨fun c' b q => ?_, fun c' b q => ?_, fun c' b q => ?_, fun c₁ c₂ b₁ b₂ q₁ q₂ n k => ?_, fun z m => ?_, h.marks, fun d i c' f q => ?_⟩,
    update_self .., u.2.1, l.party ▸ u.2.2.1, fun z c' b n q k => u.2.2.2 z c' b n ((update_of_ne n ..).symm.trans q) (k.later l came)⟩
  · rcases old q with ⟨rfl, rfl⟩ | ⟨-, q⟩
    exacts [came.later l, h.came _ _ q]
  · rcases old q with ⟨rfl, rfl⟩ | ⟨-, q⟩
    exacts [⟨(h.stem _ a u.1).1.trans l.past, x⟩, h.stem _ _ q]
  · rcases old q with ⟨rfl, rfl⟩ | ⟨-, q⟩
    · have : b.party ∉ F := l.party ▸ u.2.2.1
      exact ⟨fun m => absurd m this, fun m => y (m.resolve_left this)⟩
    · exact h.idle _ _ q
  · rcases old q₁ with ⟨rfl, rfl⟩ | ⟨n₁, p₁⟩ <;> rcases old q₂ with ⟨rfl, rfl⟩ | ⟨n₂, p₂⟩
    · exact absurd rfl n
    · exact ⟨fun z => absurd (k.later l came) (u.2.2.2 z _ _ n₂ p₂), (h.pair _ _ _ _ u.1 p₂ n (k.later l came)).2⟩
    · exact h.pair _ _ _ _ p₁ u.1 n (k.symm.later l came).symm
    · exact h.pair _ _ _ _ p₁ p₂ n k
  · rw [update_of_ne (u.2.1 z m)]; exact h.waits z m
  · obtain ⟨b, m, p, v⟩ := h.spoke d i c' f q
    by_cases n : c' = c
    · subst n
      cases u.1.symm.trans p
      obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉⟩ := v
      obtain ⟨t, ht⟩ := l.log
      refine ⟨a', m, update_self .., l.party.trans v₁, l.task.trans v₂, v₃, v₄, v₅.trans l.past, v₆, v₇, ?_, v₉⟩
      obtain ⟨o, ho, -⟩ := Option.map_eq_some_iff.1 v₈
      rwa [← ht, List.reverse_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ho).1]
    · exact ⟨b, m, (update_of_ne n ..).trans p, v⟩
end Lines
end MoulinHelped.Adaptive.Stored
