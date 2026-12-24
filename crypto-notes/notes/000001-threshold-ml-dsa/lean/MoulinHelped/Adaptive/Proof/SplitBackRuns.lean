import MoulinHelped.Adaptive.Proof.SplitPlan
/-! # What a move does to the runs after the commit point -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Apart
variable {G : Setup} {g : Oracles} {s s' : State G} {a b : OnlineRun G} {c : ℕ}

/-- Run b goes on from run a, or is a signing session on it. -/
structure From (a b : OnlineRun G) : Prop where
  party : b.party = a.party
  no : b.own.1 = a.own.1
  task : b.transcript.task = a.transcript.task
  past : a.transcript.past <:+ b.transcript.past
theorem From.refl (a : OnlineRun G) : From a a := ⟨rfl, rfl, rfl, List.suffix_rfl⟩
theorem From.trans {x : OnlineRun G} (h : From a b) (h' : From b x) : From a x :=
  ⟨h'.party.trans h.party, h'.no.trans h.no, h'.task.trans h.task, h.past.trans h'.past⟩
theorem From.testing (h : From a b) : Testing b ↔ Testing a := by unfold Testing; rw [h.task]
/-- The steps give no batch. -/
inductive Blank : PostCommit G (Option ReadyBatch) → Prop
  | done : Blank (.done none)
  | fail : Blank .fail
  | send (f k) : (∀ r l, Blank (k r l)) → Blank (.send f k)
  | ask (x k) : (∀ y, Blank (k y)) → Blank (.ask x k)
theorem blank_map (p : PostCommit G Unit) : Blank ((fun _ => none) <$> p) := by
  induction p with
  | done _ => exact .done
  | fail => exact .fail
  | send f k ih => exact .send _ _ ih
  | ask x k ih => exact .ask _ _ ih
theorem Blank.head {P : PostCommit G (Option ReadyBatch)} (h : Blank P) : Blank (P.head g) := by
  induction h with
  | done => exact .done
  | fail => exact .fail
  | send f k h _ => exact .send f k h
  | ask x k _ ih => exact ih _
variable (g) in
/-- The run a once it has gone on with the steps p. -/
def ended (a : OnlineRun G) (p : PostCommit G (Option ReadyBatch)) : OnlineRun G := match p.head g with
  | .send f k => { a with wait := some k, log := (f, f.body a.own.2) :: a.log }
  | .done b => a.ready b
  | _ => a
theorem ends_form (ha : s.runs[c]? = some a) (p) : (s.ends g c a p).2.runs = s.runs.set c (ended g a p) ∧ (s.ends g c a p).2.fast = s.fast := by
  let _ : Bad := ⟨fun _ => False⟩
  have e := called_runs g s a p
  have e' := called_side (g := g) s a p
  have same : s.runs = s.runs.set c a := by
    refine List.ext_getElem? fun n => ?_
    rw [List.getElem?_set]; split_ifs with x y
    exacts [x ▸ ha, absurd (List.getElem?_eq_some_iff.1 ha).1 y, rfl]
  unfold State.ends ended
  rcases p.head g with b | _ | ⟨f, k⟩ | _
  · exact ⟨by simp only [e]; rw [List.modify_eq_set_getElem?, ha]; rfl, e'⟩
  · exact ⟨e.trans same, e'⟩
  · exact ⟨by simp only [State.sends, Run.send, e], e'⟩
  · exact ⟨e.trans same, e'⟩
theorem from_ended (a : OnlineRun G) (p) : From a (ended g a p) := by
  unfold ended; split <;> exact ⟨rfl, rfl, rfl, List.suffix_rfl⟩
theorem ended_transcript (a : OnlineRun G) (p) : (ended g a p).transcript = a.transcript := by unfold ended; split <;> rfl
theorem ended_log (a : OnlineRun G) (p) : (ended g a p).log = a.log ∨ ∃ f k, p.head g = .send f k ∧ (ended g a p).log = (f, f.body a.own.2) :: a.log := by
  unfold ended; split
  exacts [.inr ⟨_, _, ‹_›, rfl⟩, .inl rfl, .inl rfl]
/-- The run holds no batch and will hold none. -/
def Bare (a : OnlineRun G) : Prop := (∀ p, a.result ≠ some (some p)) ∧ ∀ k ∈ a.wait, ∀ r l, Blank (k r l)
theorem Bare.ended {p} (h : Bare a) (hp : Blank p) : Bare (ended g a p) := by
  have := hp.head (g := g)
  unfold Rift.ended
  generalize p.head g = q at this
  cases this with
  | done => exact ⟨nofun, h.2⟩
  | send f k hk => exact ⟨h.1, fun _ e => Option.some.inj e ▸ hk⟩
  | _ => exact h
theorem from_took (a : OnlineRun G) (r) : From a (a.took r) := ⟨rfl, rfl, rfl, List.suffix_cons ..⟩
theorem take_wait [Bad] {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} {tags apart r p P} (h : a.take tags apart r p = some (.inr P)) :
    ∃ k l, a.wait = some k ∧ P = k r l := by
  rcases e : a.wait with _ | k
  · simp [Run.take, e] at h
  rcases e' : a.log.head? with _ | ⟨f, y⟩
  · simp [Run.take, e, e'] at h
  simp only [Run.take, e, e', Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
  split_ifs at h <;> (generalize Finset.min (α := Party G) _ = m at h; cases m <;> cases h) <;> exact ⟨k, _, rfl, rfl⟩
/-- A reply changes its own run alone. -/
theorem next_form [Bad] (s : State G) (c r p) : (nextOf g s c r p).2.fast = s.fast ∧ ((nextOf g s c r p).2.runs = s.runs ∨
    ∃ a, s.runs[c]? = some a ∧ ((nextOf g s c r p).2.runs = s.runs.set c (a.took r) ∨
      ∃ P, a.take s.tags (fun _ => False) r p = some (.inr P) ∧ (nextOf g s c r p).2.runs = s.runs.set c (ended g (a.took r) P))) := by
  unfold nextOf
  rcases ha : s.runs[c]? with _ | a
  · exact ⟨rfl, .inl rfl⟩
  dsimp only
  rcases ht : a.take s.tags (fun _ => False) r p with _ | x | P
  · exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inr ⟨a, rfl, .inl rfl⟩⟩
  · obtain ⟨e, e'⟩ := ends_form (g := g) (put_get ha (a.took r)) P
    exact ⟨e', .inr ⟨a, rfl, .inr ⟨P, ht, e.trans (List.set_set ..)⟩⟩⟩
theorem enter_form (e : Entry G) (s : State G) (u : Vals) :
    (enterOf g e s u).2.runs = s.runs ++ [ended g (e.run s u) e.flow] ∧ (enterOf g e s u).2.fast = s.fast := by
  let _ : Bad := ⟨fun _ => False⟩
  obtain ⟨h, h'⟩ := ends_form (g := g) (add_get s (e.run s u)) e.flow
  exact ⟨h.trans (by simp [State.add]), h'⟩
/-- A move of a signing session: each run stays in its place, and those that change or are new come from a run of kind P. -/
structure Signed (P : OnlineRun G → Prop) (s s' : State G) : Prop where
  runs : ∀ (c : ℕ) b, s'.runs[c]? = some b → s.runs[c]? = some b ∨ ∃ a ∈ s.runs, P a ∧ From a b
  waits : ∀ c k, (c, k) ∈ s'.fast.waits → (c, k) ∈ s.fast.waits ∨ ∃ b, s'.runs[c]? = some b ∧ ∃ a ∈ s.runs, P a ∧ From a b
theorem get_set {α : Type _} {l : List α} {c n : ℕ} {x y : α} (h : (l.set c x)[n]? = some y) : l[n]? = some y ∨ n = c ∧ y = x := by
  rw [List.getElem?_set] at h
  split_ifs at h with e
  exacts [.inr ⟨e.symm, (Option.some.inj h).symm⟩, .inl h]
theorem get_last {α : Type _} {l : List α} {n : ℕ} {x y : α} (h : (l ++ [x])[n]? = some y) : l[n]? = some y ∨ n = l.length ∧ y = x := by
  rcases Nat.lt_or_ge n l.length with c | c
  · exact .inl ((List.getElem?_append_left c).symm.trans h)
  · have := (List.getElem?_eq_some_iff.1 h).1
    rw [List.length_append, List.length_singleton] at this
    obtain rfl : n = l.length := by omega
    rw [List.getElem?_concat_length] at h
    exact .inr ⟨rfl, (Option.some.inj h).symm⟩
variable {P : OnlineRun G → Prop}
theorem signs_new {pool ts x y} (ha : s.runs[c]? = some a) (hP : P a) (hy : From a y) (e : s'.runs = (s.runs.set c (a.left pool ts) ++ [x]).set s.runs.length y) :
    (∀ (n : ℕ) b, s'.runs[n]? = some b → s.runs[n]? = some b ∨ ∃ a ∈ s.runs, P a ∧ From a b) ∧ s'.runs[s.runs.length]? = some y := by
  have m := List.mem_of_getElem? ha
  refine ⟨fun n b hb => ?_, e ▸ List.getElem?_set_self (by simp)⟩
  rw [e] at hb
  by_cases q : n = s.runs.length
  · rw [q, List.getElem?_set_self (by simp)] at hb
    exact .inr ⟨a, m, hP, Option.some.inj hb ▸ hy⟩
  rw [List.getElem?_set_ne (Ne.symm q)] at hb
  rcases get_last hb with hb | ⟨h, -⟩
  · rcases get_set hb with hb | ⟨-, rfl⟩
    exacts [.inl hb, .inr ⟨a, m, hP, rfl, rfl, rfl, List.suffix_rfl⟩]
  · exact absurd (h.trans List.length_set) q
theorem signs_open (h : ∀ a ∈ s.runs, ∀ p, a.result = some (some p) → P a) (c ts msg) : Signed P s (openOf g s c ts msg).2 := by
  have same : Signed P s s := ⟨fun _ _ => .inl, fun _ _ => .inl⟩
  unfold openOf
  rcases ha : s.runs[c]? with _ | a
  · exact same
  dsimp only
  rcases hp : a.result with _ | _ | pool
  · exact same
  · exact same
  dsimp only
  split_ifs
  swap
  · exact same
  obtain ⟨e, e'⟩ := ends_form (g := g) (s := { s with runs := s.runs.set c (a.left pool ts) ++ [a.wave ts msg] }) (c := s.runs.length)
    (a := a.wave ts msg) (by simp) ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg)
  exact ⟨(signs_new ha (h a (List.mem_of_getElem? ha) _ hp) (From.trans (b := a.wave ts msg) ⟨rfl, rfl, rfl, List.suffix_cons ..⟩ (from_ended _ _)) e).1,
    fun _ _ m => .inl (e' ▸ m)⟩
theorem signs_short (h : ∀ a ∈ s.runs, ∀ p, a.result = some (some p) → P a) (h' : ∀ c k, (c, k) ∈ s.fast.waits → ∀ a, s.runs[c]? = some a → P a)
    (sh : Short g s s') : Signed P s s' := by
  let _ : Bad := ⟨fun _ => False⟩
  cases sh with
  | opens c a pool ts msg y ha hp hy =>
    obtain ⟨-, -, ⟨L, e⟩, hw⟩ := briefly_form (shortened_get ..) hy
    have hP := h a (List.mem_of_getElem? ha) _ hp
    have f : From a { a.short ts msg with log := L } := ⟨rfl, rfl, rfl, List.suffix_cons ..⟩
    obtain ⟨h1, h2⟩ := signs_new ha hP f e
    exact ⟨h1, fun n k m => (hw _ m).imp_right fun x => ⟨_, (show n = _ from x.1) ▸ h2, a, List.mem_of_getElem? ha, hP, f⟩⟩
  | goes c a k r y ha hk hy =>
    obtain ⟨-, -, ⟨L, e⟩, hw⟩ := briefly_form (onward_get ha r) hy
    have hP := h' c k hk a ha
    have f : From a { a.on r with log := L } := ⟨rfl, rfl, rfl, List.suffix_cons ..⟩
    replace e : y.2.runs = s.runs.set c { a.on r with log := L } := e.trans (List.set_set ..)
    refine ⟨fun n b hb => ?_, fun n k m => ?_⟩
    · rw [e] at hb
      rcases get_set hb with hb | ⟨-, rfl⟩
      exacts [.inl hb, .inr ⟨a, List.mem_of_getElem? ha, hP, f⟩]
    refine (hw _ m).imp List.mem_of_mem_filter fun x => ⟨_, ?_, a, List.mem_of_getElem? ha, hP, f⟩
    rw [show n = c from x.1, e]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1
end MoulinHelped.Adaptive.Rift
