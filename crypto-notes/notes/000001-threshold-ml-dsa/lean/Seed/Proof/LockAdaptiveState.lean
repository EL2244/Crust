import Seed.Statement.LockAdaptive
import Seed.Proof.LockState
/-! # States of the lock with a late row: what a step keeps, and when the guessed row is out of reach -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Late
open Classical Common Finset Seed.Keys
variable {S U V P K Y Lb C : Type} {p : Setup Zp S U V P} {keyed : V → Prop}

/-- The state with other shown and tested tails. -/
def retail (σ : p.State K) (a b : Finset (S × V)) : p.State K := { σ with tails := a, tailTests := b }
/-- The calls that neither show nor test anything. -/
def Plain : p.Call K → Prop | .tail .. => False | .testTail .. => False | .testSeed .. => False | _ => True

theorem retail_ite (c : Prop) [Decidable c] (σ σ' : p.State K) (a b : Finset (S × V)) :
    retail (if c then σ else σ') a b = if c then retail σ a b else retail σ' a b := by
  split_ifs <;> rfl
theorem move_retail (σ : p.State K) (a b : Finset (S × V)) {y : p.Call K} (hy : Plain y) :
    move (retail σ a b) y = retail (move σ y) a b := by
  cases y <;> first
    | exact hy.elim
    | rfl
    | (simp only [move]; rw [retail_ite]; rfl)
theorem reply_retail (σ : p.State K) (a b : Finset (S × V)) (ω : p.Draws K Y) {y : p.Call K} (hy : Plain y) :
    reply (retail σ a b) true ω y = reply σ true ω y := by
  cases y <;> first | exact hy.elim | rfl
theorem move_plain (σ : p.State K) {y : p.Call K} (hy : Plain y) :
    (move σ y).tails = σ.tails ∧ (move σ y).tailTests = σ.tailTests ∧ (move σ y).seedTests = σ.seedTests := by
  cases y <;> first
    | exact hy.elim
    | exact ⟨rfl, rfl, rfl⟩
    | (simp only [move]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩)
theorem move_deal_ne (σ : p.State K) (y : p.Call K) {s : S} (h : σ.deal s ≠ none) : (move σ y).deal s ≠ none := by
  obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 h
  rw [Lk.move_deal σ y hD]; simp

/-- A row that is safe after a call was safe before it. -/
theorem safe_of_move {F : Type} [Field F] {p : Setup F S U V P} (σ : p.State K) (y : p.Call K) {s : S} {v : V}
    (h : Safe (move σ y) s v true) :
    Safe σ s v true := by
  have grow : σ.exposedTail s ⊆ (move σ y).exposedTail s ∧ σ.corrupt ⊆ (move σ y).corrupt ∧
      σ.votes ⊆ (move σ y).votes := by
    cases y <;> simp only [move] <;> (try split_ifs) <;> simp [Finset.subset_insert]
  refine ⟨(card_le_card grow.1).trans h.1, lt_of_le_of_lt (card_le_card fun j hj => ?_) h.2⟩
  rw [mem_filter] at hj ⊢
  exact ⟨hj.1, hj.2.imp (fun e => grow.2.1 e) fun e => grow.2.2 e⟩
theorem safe_of_step (σ : p.State K) (y : p.Call K) {s : S} {v : V} (h : Safe (step σ Safe y) s v true) :
    Safe σ s v true := by
  rcases Lk.step_cases σ y with e | e <;> rw [e] at h
  exacts [safe_of_move σ y h, h]

theorem step_take (σ : p.State K) (y : p.Call K) (h1 : (move σ y).seedTests = ∅)
    (h2 : ∀ z ∈ (move σ y).tailTests, Safe (move σ y) z.1 z.2 true) : step σ Safe y = move σ y := by
  rw [step, if_pos ⟨by simp [h1], h2⟩]
theorem step_refuse (σ : p.State K) (y : p.Call K) {z : S × V} (h1 : z ∈ (move σ y).tailTests)
    (h2 : ¬ Safe (move σ y) z.1 z.2 true) : step σ Safe y = σ := by
  rw [step, if_neg fun h => h2 (h.2 z h1)]

/-- The row g is not named and can no longer be. -/
def Dead (g : S × V) (σ : p.LockState K Lb) : Prop := σ.named ≠ some g ∧
  (σ.named ≠ none ∨ (σ.game.tailTests = ∅ ∧ (g ∈ σ.game.tails ∨ ¬ Safe σ.game g.1 g.2 true)))

theorem late_keeps (x : p.LockCall K Lb C) (σ : p.LockState K Lb) {y : S × V} (h : σ.named = some y) :
    (lateStep keyed x σ).named = some y := by
  cases x <;> first | exact h | exact Lk.lock_keeps _ σ h

theorem dead_step {g : S × V} (x : p.LockCall K Lb C) {σ : p.LockState K Lb} (h : Dead g σ) :
    Dead g (lateStep keyed x σ) := by
  rcases hn : σ.named with _ | y
  · obtain ⟨ht, hd⟩ := h.2.resolve_left fun e => e hn
    cases x with
    | keys s v => exact h
    | «seal» u => exact h
    | game y =>
      have key : ∀ y : p.Call K, (move σ.game y).tailTests = σ.game.tailTests →
          Dead g ({ σ with game := step σ.game Safe y } : p.LockState K Lb) := fun y hy => by
        refine ⟨h.1, .inr ⟨?_, hd.imp (fun e => Lk.step_tails _ y e) fun e e' => e (safe_of_step _ y e')⟩⟩
        rcases Lk.step_cases σ.game y with e | e <;> simp only [e]
        exacts [hy.trans ht, ht]
      cases y <;> first
        | exact h
        | exact key _ rfl
        | exact key _ (by simp only [move]; split_ifs <;> rfl)
    | name s v =>
      simp only [lateStep, lockStep]
      split_ifs with h1 h2
      · refine ⟨fun e => ?_, .inl (by simp)⟩
        obtain rfl : (s, v) = g := Option.some.inj e
        rcases hd with hd | hd
        · have : move σ.game (.testTail s v) = σ.game := by simp [move, hd]
          rcases Lk.step_cases σ.game (.testTail s v) with e | e <;> simp [e, this, ht] at h2
        · by_cases hm : (s, v) ∈ (move σ.game (.testTail s v)).tailTests
          · rw [step_refuse _ _ hm fun e => hd (safe_of_move _ _ e), ht] at h2
            simp at h2
          · rcases Lk.step_cases σ.game (.testTail s v) with e | e <;> rw [e] at h2
            exacts [hm h2, by simp [ht] at h2]
      · exact h
      · exact h
  · have e := late_keeps (keyed := keyed) x σ hn
    exact ⟨by rw [e, ← hn]; exact h.1, .inl (by simp [e])⟩

section Steps
variable {σ : p.State K} {a b : Finset (S × V)} {s : S} {v : V} {h : Timelock.Held Lb}
theorem tail_take (hd : σ.deal s ≠ none) (hb : (s, v) ∉ b) (h0 : σ.seedTests = ∅)
    (hs : ∀ z ∈ b, Safe σ z.1 z.2 true) : step (retail σ a b) Safe (.tail s v) = retail σ (insert (s, v) a) b := by
  have hm : move (retail σ a b) (.tail s v) = retail σ (insert (s, v) a) b := by
    simp only [move]; exact if_pos ⟨hd, hb⟩
  rw [step_take _ _ (by rw [hm]; exact h0) (by rw [hm]; exact hs), hm]
theorem tail_idle (hn : σ.deal s = none ∨ (s, v) ∈ b) : step (retail σ a b) Safe (.tail s v) = retail σ a b := by
  have hm : move (retail σ a b) (.tail s v) = retail σ a b := by
    simp only [move]; exact if_neg fun e => hn.elim e.1 e.2
  rcases Lk.step_cases (retail σ a b) (.tail s v) with e | e
  exacts [e.trans hm, e]
theorem name_take (hk : keyed v) (hd : σ.deal s ≠ none) (ha : (s, v) ∉ a) (h0 : σ.seedTests = ∅)
    (hs : Safe σ s v true) : lockStep keyed (.name s v : p.LockCall K Lb C) ⟨retail σ a ∅, none, h⟩ =
      ⟨retail σ a {(s, v)}, some (s, v), h⟩ := by
  have hm : move (retail σ a ∅) (.testTail s v) = retail σ a {(s, v)} := by
    simp only [move]; exact if_pos ⟨hd, ha⟩
  have : step (retail σ a ∅) Safe (.testTail s v) = retail σ a {(s, v)} := by
    rw [step_take _ _ (by rw [hm]; exact h0) (by
      rw [hm]; intro z hz; rw [Finset.mem_singleton.1 hz]; exact hs), hm]
  simp only [lockStep, hk, and_self, if_true, this]
  exact if_pos (Finset.mem_singleton_self _)
theorem name_idle (hd : σ.deal s = none) : lockStep keyed (.name s v : p.LockCall K Lb C) ⟨retail σ a ∅, none, h⟩ =
    ⟨retail σ a ∅, none, h⟩ := by
  have hm : move (retail σ a ∅) (.testTail s v) = retail σ a ∅ := by
    simp only [move]; exact if_neg fun e => e.1 hd
  have : step (retail σ a ∅) Safe (.testTail s v) = retail σ a ∅ := by
    rcases Lk.step_cases (retail σ a ∅) (.testTail s v) with e | e
    exacts [e.trans hm, e]
  simp only [lockStep, this]
  split_ifs with h1 h2
  · exact absurd h2 (Finset.notMem_empty _)
  · rfl
  · rfl
theorem name_named {t : p.LockState K Lb} {y : S × V} (hn : t.named = some y) :
    lockStep keyed (.name s v : p.LockCall K Lb C) t = t := by
  simp [lockStep, hn]
end Steps
end Seed.Setup.Late
