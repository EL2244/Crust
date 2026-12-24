import Glaze.Lasting.Copies.Statement

/-! # Each failure marks: invariants on the log and on phases -/

namespace Glaze.Lasting.Copies
namespace Marks

variable {Mem File Coins : Type}

/-- No test is left out. -/
abbrev no : Test → Bool := fun _ => false

/-- Move number `t` of game L. -/
def next (G : Setting Mem File Coins) (off : Test → Bool) (t : ℕ) : State Mem File × Event :=
  move G.σ off (G.κ.local G.coins) (G.state off t) (G.A (G.logged off t).2)

theorem state_succ (G : Setting Mem File Coins) (off : Test → Bool) (t : ℕ) : G.state off (t + 1) = (next G off t).1 := rfl

theorem event_eq (G : Setting Mem File Coins) (off : Test → Bool) (t : ℕ) : G.event off t = (next G off t).2 := rfl

/-- What one access or call does to the log, with its event. -/
theorem advance_log (σ : Shape) (κ : Local Mem File) (s : State Mem File) (i : ℕ) (p : Proc Mem) :
    let y := advance σ no κ s i p
    (y.1.log = s.log ∧ ∀ h j F, y.2 = .passed h j F → h = p.h ∧ F = ∅ ∧ s.log.admits no h) ∨
    (∃ nm mk v F, p.phase = .read nm mk v ∧ s.log.name = nm ∧ s.log.marks = mk ∧ y.2 = .passed p.h p.place F ∧
      y.1.log = { s.log with marks := mk ∪ F, version := v + 1 }) ∨
    (s.log.note = some p.h.count ∧ s.log.name = none ∧ y.2 = .quiet ∧
      y.1.log = { s.log with name := some p.h.count, note := none }) := by
  intro y
  obtain ⟨h, j, ph, m⟩ := p
  cases ph with
  | ended => left; simp [y, advance]
  | cleared => left; simp [y, advance]
  | ready b =>
    left
    simp only [y, advance]
    split
    · simp
    · split
      · simp
      · split
        · rename_i hok
          simp only [Log.passes, Bool.and_eq_true] at hok
          simp [hok.1]
        · simp
      · simp
      · simp
  | read nm mk v =>
    by_cases hok : s.log.passes no h (.read nm mk v)
    · right; left
      have := hok
      simp only [Log.passes, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨nm, mk, v, (κ.answer ⟨h, j, .read nm mk v, m⟩).1.failed, rfl, this.1.1, this.1.2.1, by simp [y, advance, hok], by simp [y, advance, hok]⟩
    · left; simp [y, advance, hok]
  | filed =>
    by_cases hok : s.log.passes no h .filed
    · right; right
      have := hok
      simp only [Log.passes, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨this.1, this.2, by simp [y, advance], by simp [y, advance, hok]⟩
    · left; simp [y, advance, hok]

/-- What one access or call does to the processes. -/
theorem advance_procs (σ : Shape) (κ : Local Mem File) (s : State Mem File) (i : ℕ) (p q : Proc Mem)
    (hq : q ∈ (advance σ no κ s i p).1.procs) :
    q ∈ s.procs ∨ (∃ b, q.phase = .ready b) ∨ q.phase = .ended ∨ q.phase = .filed ∨
    (q = { p with phase := .read s.log.name s.log.marks s.log.version } ∧ s.log.admits no p.h) ∨
    (q = { p with phase := .cleared } ∧
      (σ.place p.h p.place = .other ∨ (advance σ no κ s i p).2 = .passed p.h p.place (κ.answer p).1.failed)) := by
  obtain ⟨h, j, ph, m⟩ := p
  have fin : ∀ (b : Bool) (m' : Mem), q ∈ s.procs.set i ⟨h, j + 1, if b then .ready false else .ended, m'⟩ →
      q ∈ s.procs ∨ (∃ b, q.phase = .ready b) ∨ q.phase = .ended := fun b m' hq => by
    rcases List.mem_or_eq_of_mem_set hq with hq | rfl
    · exact .inl hq
    · cases b <;> simp
  cases ph with
  | ended => exact .inl (by simpa [advance] using hq)
  | cleared =>
    rcases fin _ _ (by simpa [advance] using hq) with a | a | a <;> simp [a]
  | ready b =>
    simp only [advance] at hq ⊢
    split at hq
    · exact .inl hq
    · split at hq
      · rcases fin _ _ hq with a | a | a <;> simp [a]
      · rename_i hk
        split at hq <;> rcases List.mem_or_eq_of_mem_set hq with hq | rfl <;> simp [*]
      · rcases List.mem_or_eq_of_mem_set hq with hq | rfl
        · exact .inl hq
        · by_cases hok : s.log.passes no h (.ready b)
          · have := hok
            simp only [Log.passes, Bool.and_eq_true] at this
            simp [hok, this.1]
          · simp [hok]
      · rcases List.mem_or_eq_of_mem_set hq with hq | rfl <;> simp [*]
  | read nm mk v =>
    by_cases hok : s.log.passes no h (.read nm mk v)
    · simp only [advance, hok, if_true] at hq ⊢
      rcases List.mem_or_eq_of_mem_set hq with hq | rfl <;> simp [*]
    · simp only [advance, hok] at hq
      rcases List.mem_or_eq_of_mem_set hq with hq | rfl <;> simp [*]
  | filed =>
    simp only [advance] at hq
    rcases List.mem_or_eq_of_mem_set hq with hq | rfl <;> simp [*]

/-- A call shows after its access has passed, or reads nothing of the log. -/
theorem advance_showed (σ : Shape) (κ : Local Mem File) (s : State Mem File) (i : ℕ) (p : Proc Mem) {h j o}
    (e : (advance σ no κ s i p).2 = .showed h j o) :
    h = p.h ∧ j = p.place ∧ o = (κ.answer p).1 ∧ (p.phase = .cleared ∨ σ.place p.h p.place = .free) := by
  obtain ⟨h', j', ph, m⟩ := p
  cases ph with
  | ended => simp [advance] at e
  | cleared => simp only [advance, Event.showed.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e; simp
  | ready b =>
    simp only [advance] at e
    split at e
    · simp at e
    · split at e
      · rename_i hk
        simp only [Event.showed.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e; simp [hk]
      · split at e <;> simp at e
      · simp at e
      · simp at e
  | read nm mk v => simp only [advance] at e; split at e <;> simp at e
  | filed => simp [advance] at e

/-- A move that is not a step has no event. -/
theorem move_event (σ : Shape) (κ : Local Mem File) (s : State Mem File) (m : Move) :
    (move σ no κ s m).2 = .quiet ∨ ∃ i p, p ∈ s.procs ∧ move σ no κ s m = advance σ no κ s i p := by
  cases m with
  | step i =>
    rcases h : s.procs[i]? with _ | p
    · left; simp [move, h]
    · right; exact ⟨i, p, List.mem_of_getElem? h, by simp [move, h]⟩
  | start t r => left; simp only [move]; split <;> [split <;> rfl; rfl]
  | take i x => left; simp only [move]; split <;> [split <;> [split <;> rfl; rfl]; rfl]
  | copy i => left; rfl
  | resume h => left; simp only [move]; split <;> [split <;> rfl; rfl]
  | close c => left; rfl
  | drop => left; rfl

/-- What a move does to count, note, name and marks. -/
theorem move_log (σ : Shape) (κ : Local Mem File) (s : State Mem File) (m : Move) :
    let l := s.log
    let l' := (move σ no κ s m).1.log
    l.count ≤ l'.count ∧
    ((l'.note = l.note ∧ l'.name = l.name ∧ l.marks ⊆ l'.marks) ∨
     (l'.note = some (l.count + 1) ∧ l'.count = l.count + 1 ∧ l.name = none ∧ l'.name = none) ∨
     (l'.note = l.note ∧ l'.name = none) ∨
     (l'.name = l.note ∧ l.name = none ∧ l'.note = none)) := by
  intro l l'
  cases m with
  | step i =>
    rcases h : s.procs[i]? with _ | p
    · simp [l, l', move, h]
    · have e : l' = (advance σ no κ s i p).1.log := by simp [l', move, h]
      rcases advance_log σ κ s i p with ⟨a, -⟩ | ⟨nm, mk, v, F, -, -, b, -, a⟩ | ⟨b, c, -, a⟩
      · simp [l, e, a]
      · simp [l, e, a, b]
      · simp [l, e, a, b, c]
  | start t r =>
    simp only [l, l', move]
    split
    · rename_i hs
      split
      · simp
      · rename_i hp
        simp only [State.starts, hp, Option.elim_none, Bool.and_eq_true, decide_eq_true_eq] at hs
        simp [hs.2]
    · simp
  | take i x => simp only [l, l', move]; split <;> [split <;> [split <;> simp; simp]; simp]
  | copy i => simp [l, l', move]
  | resume h => simp only [l, l', move]; split <;> [split <;> simp; simp]
  | close c => simp [l, l', move]
  | drop => simp [l, l', move]

/-- What a move does to the processes. -/
theorem move_procs (σ : Shape) (κ : Local Mem File) (s : State Mem File) (m : Move) (q : Proc Mem)
    (hq : q ∈ (move σ no κ s m).1.procs) :
    q ∈ s.procs ∨ (∃ b, q.phase = .ready b) ∨ q.phase = .ended ∨ q.phase = .filed ∨
    (∃ p : Proc Mem, q = { p with phase := .read s.log.name s.log.marks s.log.version } ∧ s.log.admits no p.h) ∨
    ∃ p : Proc Mem, q = { p with phase := .cleared } ∧
      (σ.place p.h p.place = .other ∨ (move σ no κ s m).2 = .passed p.h p.place (κ.answer p).1.failed) := by
  cases m with
  | step i =>
    rcases h : s.procs[i]? with _ | p
    · left; simpa [move, h] using hq
    · have e : move σ no κ s (.step i) = advance σ no κ s i p := by simp [move, h]
      rw [e] at hq ⊢
      rcases advance_procs σ κ s i p q hq with a | a | a | a | a | a
      exacts [.inl a, .inr (.inl a), .inr (.inr (.inl a)), .inr (.inr (.inr (.inl a))), .inr (.inr (.inr (.inr (.inl ⟨p, a⟩)))),
        .inr (.inr (.inr (.inr (.inr ⟨p, a⟩))))]
  | start t r =>
    simp only [move] at hq
    split at hq
    · split at hq <;> rcases List.mem_append.1 hq with hq | hq <;> simp_all
    · exact .inl hq
  | take i x =>
    simp only [move] at hq
    split at hq
    · split at hq
      · rename_i hidle
        simp only [Proc.idle, Bool.and_eq_true, decide_eq_true_eq] at hidle
        split at hq <;> rcases List.mem_or_eq_of_mem_set hq with hq | rfl <;> simp [*]
      · exact .inl hq
    · exact .inl hq
  | copy i =>
    left
    rcases List.mem_append.1 hq with hq | hq
    · exact hq
    · exact List.mem_of_getElem? (Option.mem_toList.1 hq)
  | resume h =>
    simp only [move] at hq
    split at hq
    · split at hq
      · rcases List.mem_append.1 hq with hq | hq <;> simp_all
      · exact .inl hq
    · exact .inl hq
  | close c => exact .inl hq
  | drop => exact .inl hq

variable (G : Setting Mem File Coins)

/-- Names and notes are counts that were given, and no set-up is noted beside a store. -/
theorem log_ok (t : ℕ) : (∀ c, (G.state no t).log.note = some c → c ≤ (G.state no t).log.count) ∧
    ∀ n, (G.state no t).log.name = some n → n ≤ (G.state no t).log.count ∧ (G.state no t).log.note = none := by
  induction t with
  | zero =>
    refine ⟨fun c h => by simp [Setting.state, Setting.logged, play, State.first] at h, fun n h => ?_⟩
    simp only [Setting.state, Setting.logged, play, State.first, Option.map_eq_some_iff] at h ⊢
    obtain ⟨_, -, rfl⟩ := h
    simp
  | succ t ih =>
    obtain ⟨c, k⟩ := move_log G.σ (G.κ.local G.coins) (G.state no t) (G.A (G.logged no t).2)
    rw [state_succ, next]
    rcases k with ⟨a, b, -⟩ | ⟨a, b, -, d⟩ | ⟨a, b⟩ | ⟨a, -, d⟩
    · rw [a, b]; exact ⟨fun x h => (ih.1 x h).trans c, fun n h => ⟨(ih.2 n h).1.trans c, (ih.2 n h).2⟩⟩
    · rw [a, b, d]; exact ⟨fun x h => (Option.some.inj h).ge, fun n h => by simp at h⟩
    · rw [a, b]; exact ⟨fun x h => (ih.1 x h).trans c, fun n h => by simp at h⟩
    · rw [a, d]; exact ⟨fun x h => by simp at h, fun n h => ⟨(ih.1 n h).trans c, rfl⟩⟩

/-- After a name has stood, it is never noted again. -/
theorem spent {t₁ n : ℕ} (h : (G.state no t₁).log.name = some n) (k : ℕ) :
    n ≤ (G.state no (t₁ + k)).log.count ∧ (G.state no (t₁ + k)).log.note ≠ some n := by
  induction k with
  | zero => exact ⟨((log_ok G t₁).2 n h).1, by simp [((log_ok G t₁).2 n h).2]⟩
  | succ k ih =>
    obtain ⟨c, e⟩ := move_log G.σ (G.κ.local G.coins) (G.state no (t₁ + k)) (G.A (G.logged no (t₁ + k)).2)
    rw [← add_assoc, state_succ, next]
    refine ⟨ih.1.trans c, ?_⟩
    rcases e with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, -, a⟩
    · rw [a]; exact ih.2
    · rw [a]; intro x; have := Option.some.inj x; omega
    · rw [a]; exact ih.2
    · rw [a]; simp

/-- A name does not come back, and marks under it only grow. -/
theorem stands {t₁ n : ℕ} (h : (G.state no t₁).log.name = some n) (k : ℕ) (h' : (G.state no (t₁ + k)).log.name = some n) :
    ∀ j ≤ k, (G.state no (t₁ + j)).log.name = some n ∧ (G.state no t₁).log.marks ⊆ (G.state no (t₁ + j)).log.marks := by
  induction k with
  | zero => intro j hj; obtain rfl : j = 0 := by omega
            exact ⟨h, subset_rfl⟩
  | succ k ih =>
    obtain ⟨-, e⟩ := move_log G.σ (G.κ.local G.coins) (G.state no (t₁ + k)) (G.A (G.logged no (t₁ + k)).2)
    have h'' := h'
    rw [← add_assoc, state_succ, next] at h''
    have key : (G.state no (t₁ + k)).log.name = some n ∧
        (G.state no (t₁ + k)).log.marks ⊆ (G.state no (t₁ + (k + 1))).log.marks := by
      rcases e with ⟨-, a, b⟩ | ⟨-, -, -, a⟩ | ⟨-, a⟩ | ⟨a, -⟩
      · exact ⟨a ▸ h'', b⟩
      · rw [a] at h''; simp at h''
      · rw [a] at h''; simp at h''
      · exact absurd (a ▸ h'') (spent G h k).2
    intro j hj
    rcases Nat.lt_or_ge j (k + 1) with hlt | hge
    · exact ih key.1 j (by omega)
    · obtain rfl : j = k + 1 := by omega
      exact ⟨h', (ih key.1 k le_rfl).2.trans key.2⟩

/-- An act holds the name of its store and marks that hold no signer. -/
theorem read_ok (t : ℕ) : ∀ p ∈ (G.state no t).procs, ∀ nm mk v n S, p.phase = .read nm mk v → p.h.task.pool = some (n, S) →
    nm = some n ∧ Disjoint S mk := by
  induction t with
  | zero => intro p hp; simp [Setting.state, Setting.logged, play, State.first] at hp
  | succ t ih =>
    intro q hq nm mk v n S e hp
    rcases move_procs _ _ _ _ q hq with a | ⟨b, a⟩ | a | a | ⟨p, rfl, a⟩ | ⟨p, rfl, -⟩
    · exact ih q a nm mk v n S e hp
    · simp [a] at e
    · simp [a] at e
    · simp [a] at e
    · simp only [Phase.read.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      simpa [Log.admits, show p.h.task.pool = some (n, S) from hp] using a
    · simp at e

/-- An act that has cleared its write has a write of its marks behind it. -/
theorem cleared_ok (t : ℕ) : ∀ p ∈ (G.state no t).procs, p.phase = .cleared → G.σ.place p.h p.place = .digits →
    ∃ t₀ < t, G.event no t₀ = .passed p.h p.place ((G.κ.local G.coins).answer p).1.failed := by
  induction t with
  | zero => intro p hp; simp [Setting.state, Setting.logged, play, State.first] at hp
  | succ t ih =>
    intro q hq e hk
    rcases move_procs _ _ _ _ q hq with a | ⟨b, a⟩ | a | a | ⟨p, rfl, -⟩ | ⟨p, rfl, a | a⟩
    · obtain ⟨t₀, ht, h⟩ := ih q a e hk
      exact ⟨t₀, by omega, h⟩
    · simp [a] at e
    · simp [a] at e
    · simp [a] at e
    · simp at e
    · simp [a] at hk
    · exact ⟨t, by omega, a⟩

/-- An access that passes finds the name and no marked signer, and leaves its marks under this name. -/
theorem passed_ok {t : ℕ} {h i F n S} (e : G.event no t = .passed h i F) (hp : h.task.pool = some (n, S)) :
    (G.state no t).log.name = some n ∧ Disjoint S (G.state no t).log.marks ∧
      (G.state no (t + 1)).log.name = some n ∧ F ⊆ (G.state no (t + 1)).log.marks := by
  rw [event_eq, next] at e
  rw [state_succ, next]
  rcases move_event G.σ (G.κ.local G.coins) (G.state no t) (G.A (G.logged no t).2) with a | ⟨j, p, hm, a⟩
  · simp [a] at e
  rw [a] at e ⊢
  rcases advance_log G.σ (G.κ.local G.coins) (G.state no t) j p with ⟨b, c⟩ | ⟨nm, mk, v, F', b, c, d, f, g⟩ | ⟨-, -, b, -⟩
  · obtain ⟨-, rfl, c⟩ := c h i F e
    have : (G.state no t).log.name = some n ∧ Disjoint S (G.state no t).log.marks := by simpa [Log.admits, hp] using c
    simp [b, this]
  · rw [f] at e
    simp only [Event.passed.injEq] at e
    obtain ⟨rfl, -, rfl⟩ := e
    obtain ⟨rfl, k⟩ := read_ok G t p hm nm mk v n S b hp
    simp [g, c, d, k]
  · simp [b] at e

end Marks

open Marks in
/-- Each failure marks. -/
theorem marksClaim : MarksClaim := by
  intro Mem File Coins G
  have third : ∀ t₁ t t₂ n, t₁ ≤ t → t ≤ t₂ → (G.state no t₁).log.name = some n → (G.state no t₂).log.name = some n →
      (G.state no t).log.name = some n ∧ (G.state no t₁).log.marks ⊆ (G.state no t).log.marks := by
    intro t₁ t t₂ n a b h h'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le a
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (a.trans b)
    exact stands G h k h' j (by omega)
  refine ⟨fun t h i o e hk => ?_, fun t₁ t₂ h₁ h₂ i₁ i₂ F₁ F₂ n S₁ S₂ lt e₁ e₂ p₁ p₂ => ?_, third,
    fun t₁ t₂ h₁ h₂ i F n S₁ S₂ lt e₁ p₁ p₂ ad => ?_⟩
  · change G.event no t = _ at e
    rw [event_eq, next] at e
    rcases move_event G.σ (G.κ.local G.coins) (G.state no t) (G.A (G.logged no t).2) with a | ⟨j, p, hm, a⟩
    · simp [a] at e
    rw [a] at e
    obtain ⟨rfl, rfl, rfl, b | b⟩ := advance_showed _ _ _ _ _ e
    · exact cleared_ok G t p hm b hk
    · simp [b] at hk
  · obtain ⟨-, -, a, b⟩ := passed_ok G e₁ p₁
    obtain ⟨c, d, -⟩ := passed_ok G e₂ p₂
    exact d.mono_right (b.trans (third (t₁ + 1) t₂ t₂ n lt le_rfl a c).2)
  · obtain ⟨-, -, a, b⟩ := passed_ok G e₁ p₁
    obtain ⟨c, d⟩ : (G.state no t₂).log.name = some n ∧ Disjoint S₂ (G.state no t₂).log.marks := by simpa [Log.admits, p₂] using ad
    exact d.mono_right (b.trans (third (t₁ + 1) t₂ t₂ n lt le_rfl a c).2)

end Glaze.Lasting.Copies
