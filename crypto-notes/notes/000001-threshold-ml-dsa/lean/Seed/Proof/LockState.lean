import Seed.Statement.Lock
import Seed.Proof.LockTree
/-! # What the calls of the lock fix: facts on its states -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Lk
open Classical Common Seed.Keys
variable {S U V P K Y Lb C : Type} {p : Setup Zp S U V P} {keyed : V → Prop}

theorem step_cases (g : p.State K) (x : p.Call K) : step g Safe x = move g x ∨ step g Safe x = g := by
  unfold step; split_ifs <;> simp

theorem move_deal (g : p.State K) (x : p.Call K) {s : S} {D : p.Deal} (h : g.deal s = some D) :
    (move g x).deal s = some D := by
  cases x with
  | deal s' D' =>
    simp only [move]
    split_ifs with hc
    · have : s ≠ s' := fun e => by subst e; simp [h] at hc
      simp [Function.update_of_ne this, h]
    · exact h
  | _ => simp only [move]; (try split_ifs) <;> exact h
theorem step_deal (g : p.State K) (x : p.Call K) {s : S} {D : p.Deal} (h : g.deal s = some D) :
    (step g Safe x).deal s = some D := by
  rcases step_cases g x with e | e <;> rw [e]
  exacts [move_deal g x h, h]

theorem move_tails (g : p.State K) (x : p.Call K) : g.tails ⊆ (move g x).tails := by
  cases x <;> simp only [move] <;> (try split_ifs) <;> simp [Finset.subset_insert]
theorem step_tails (g : p.State K) (x : p.Call K) : g.tails ⊆ (step g Safe x).tails := by
  rcases step_cases g x with e | e <;> rw [e]
  exact move_tails g x
theorem move_tests (g : p.State K) (x : p.Call K) : g.tailTests ⊆ (move g x).tailTests := by
  cases x <;> simp only [move] <;> (try split_ifs) <;> simp [Finset.subset_insert]
theorem step_tests (g : p.State K) (x : p.Call K) : g.tailTests ⊆ (step g Safe x).tailTests := by
  rcases step_cases g x with e | e <;> rw [e]
  exact move_tests g x

/-- A tested tail has its dealing and was never shown. -/
def GInv (g : p.State K) : Prop := ∀ y ∈ g.tailTests, g.deal y.1 ≠ none ∧ y ∉ g.tails

theorem move_inv {g : p.State K} (h : GInv g) (x : p.Call K) : GInv (move g x) := by
  have keep : ∀ s, g.deal s ≠ none → (move g x).deal s ≠ none := fun s hs => by
    obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 hs
    rw [move_deal g x hD]; simp
  cases x with
  | tail s v =>
    intro y hy
    simp only [move] at hy ⊢
    split_ifs at hy ⊢ with hc
    · refine ⟨(h y hy).1, fun hm => ?_⟩
      rcases Finset.mem_insert.1 hm with e | hm
      · exact hc.2 (e ▸ hy)
      · exact (h y hy).2 hm
    · exact h y hy
  | testTail s v =>
    intro y hy
    simp only [move] at hy ⊢
    split_ifs at hy ⊢ with hc
    · rcases Finset.mem_insert.1 hy with e | hy
      · subst e; exact hc
      · exact h y hy
    · exact h y hy
  | deal s D =>
    intro y hy
    have hy' : y ∈ g.tailTests := by revert hy; simp only [move]; split_ifs <;> exact id
    refine ⟨keep _ (h y hy').1, ?_⟩
    have := (h y hy').2
    revert this; simp only [move]; split_ifs <;> exact id
  | _ =>
    intro y hy
    revert hy; simp only [move]; (try split_ifs) <;> exact h y
theorem step_inv {g : p.State K} (h : GInv g) (x : p.Call K) : GInv (step g Safe x) := by
  rcases step_cases g x with e | e <;> rw [e]
  exacts [move_inv h x, h]

theorem step_test_refused (g : p.State K) {s : S} {v : V} (h : (s, v) ∉ (step g Safe (.testTail s v)).tailTests) :
    step g Safe (.testTail s v) = g := by
  rcases step_cases g (.testTail s v) with e | e
  · rw [e] at h ⊢
    simp only [move] at h ⊢
    split_ifs at h ⊢
    · simp at h
    · rfl
  · exact e

/-- The state that the calls xs leave. -/
abbrev aft (keyed : V → Prop) (xs : List (p.LockCall K Lb C)) : p.LockState K Lb := Tree.after (lockStep keyed) {} xs
theorem aft_cons (x : p.LockCall K Lb C) (xs : List (p.LockCall K Lb C)) :
    aft keyed (x :: xs) = lockStep keyed x (aft keyed xs) := rfl

/-- Each step of the lock is a step of the seed's game, or none. -/
theorem lock_game (x : p.LockCall K Lb C) (σ : p.LockState K Lb) :
    (lockStep keyed x σ).game = σ.game ∨ ∃ y, (lockStep keyed x σ).game = step σ.game Safe y := by
  cases x with
  | game y => cases y <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
  | keys s v => simp only [lockStep]; split_ifs; exacts [.inl rfl, .inr ⟨_, rfl⟩]
  | name s v => simp only [lockStep]; split_ifs; exacts [.inr ⟨_, rfl⟩, .inl rfl, .inl rfl]
  | «seal» u => exact .inl rfl
/-- A step names a row only at a call name, with nothing named before. -/
theorem lock_named (x : p.LockCall K Lb C) (σ : p.LockState K Lb) :
    (lockStep keyed x σ).named = σ.named ∨ ∃ s v, x = .name s v ∧ σ.named = none ∧ keyed v ∧
      (lockStep keyed x σ).named = some (s, v) ∧ (s, v) ∈ (lockStep keyed x σ).game.tailTests := by
  cases x with
  | game y => cases y <;> exact .inl rfl
  | keys s v => simp only [lockStep]; split_ifs <;> exact .inl rfl
  | name s v =>
    simp only [lockStep]
    split_ifs with h1 h2
    · exact .inr ⟨s, v, rfl, h1.1, h1.2, rfl, h2⟩
    · exact .inl rfl
    · exact .inl rfl
  | «seal» u => exact .inl rfl

theorem lock_deal (x : p.LockCall K Lb C) (σ : p.LockState K Lb) {s : S} {D : p.Deal} (h : σ.game.deal s = some D) :
    (lockStep keyed x σ).game.deal s = some D := by
  rcases lock_game (keyed := keyed) x σ with e | ⟨y, e⟩ <;> rw [e]
  exacts [h, step_deal _ y h]
theorem lock_tails (x : p.LockCall K Lb C) (σ : p.LockState K Lb) :
    σ.game.tails ⊆ (lockStep keyed x σ).game.tails := by
  rcases lock_game (keyed := keyed) x σ with e | ⟨y, e⟩ <;> rw [e]
  exact step_tails _ y
theorem lock_keeps (x : p.LockCall K Lb C) (σ : p.LockState K Lb) {y : S × V} (h : σ.named = some y) :
    (lockStep keyed x σ).named = some y := by
  rcases lock_named (keyed := keyed) x σ with e | ⟨_, _, -, e, -⟩
  · rw [e, h]
  · rw [e] at h; cases h

/-- The named row is keyed and tested. -/
def Inv (keyed : V → Prop) (σ : p.LockState K Lb) : Prop :=
  GInv σ.game ∧ ∀ y, σ.named = some y → y ∈ σ.game.tailTests ∧ keyed y.2

theorem lock_inv {σ : p.LockState K Lb} (h : Inv keyed σ) (x : p.LockCall K Lb C) : Inv keyed (lockStep keyed x σ) := by
  have hsub : σ.game.tailTests ⊆ (lockStep keyed x σ).game.tailTests := by
    rcases lock_game (keyed := keyed) x σ with e | ⟨y, e⟩ <;> rw [e]
    exact step_tests _ y
  refine ⟨?_, fun y hy => ?_⟩
  · rcases lock_game (keyed := keyed) x σ with e | ⟨y, e⟩ <;> rw [e]
    exacts [h.1, step_inv h.1 y]
  · rcases lock_named (keyed := keyed) x σ with e | ⟨s, v, -, -, hk, e, ht⟩
    · rw [e] at hy
      exact ⟨hsub (h.2 y hy).1, (h.2 y hy).2⟩
    · rw [e] at hy; cases hy; exact ⟨ht, hk⟩
theorem aft_inv (xs : List (p.LockCall K Lb C)) : Inv keyed (aft keyed xs) := by
  induction xs with
  | nil => exact ⟨fun y hy => by simp [Tree.after] at hy, fun y hy => by simp [Tree.after] at hy⟩
  | cons x xs ih => exact lock_inv ih x

theorem aft_suffix {Q : p.LockState K Lb → Prop} {xs ys : List (p.LockCall K Lb C)} (hs : ys <:+ xs)
    (h0 : Q (aft keyed ys)) (hstep : ∀ (x : p.LockCall K Lb C) σ, Q σ → Q (lockStep keyed x σ)) : Q (aft keyed xs) := by
  obtain ⟨l, rfl⟩ := hs
  induction l with
  | nil => exact h0
  | cons x l ih => exact hstep x _ ih
theorem named_stays {xs ys : List (p.LockCall K Lb C)} (hs : ys <:+ xs) {y : S × V} (h : (aft keyed ys).named = some y) :
    (aft keyed xs).named = some y :=
  aft_suffix (Q := fun σ => σ.named = some y) hs h fun x σ h => lock_keeps x σ h
/-- The row that a path names never has its tail shown on the way. -/
theorem named_unshown {xs ys : List (p.LockCall K Lb C)} (hs : ys <:+ xs) {y : S × V}
    (h : (aft keyed xs).named = some y) : y ∉ (aft keyed ys).game.tails := fun hm =>
  ((aft_inv xs).1 y ((aft_inv xs).2 y h).1).2
    (aft_suffix (Q := fun σ => y ∈ σ.game.tails) hs hm fun x σ h => lock_tails x σ h)
end Seed.Setup.Lk
