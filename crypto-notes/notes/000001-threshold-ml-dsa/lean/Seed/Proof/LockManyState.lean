import Seed.Statement.LockMany
import Seed.Proof.LockAdaptiveState
/-! # States of the lock with many messages: what a call keeps, and when the guess is out of reach -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Many
open Classical Common Finset Seed.Keys Seed.Timelock Late
variable {S U V P K Y Lb C : Type} {p : Setup Zp S U V P} {k : Timelock.Kem C} {keyed : V → Prop} {Q : ℕ}

/-- The calls that reach the seed's game: no test of a seed, and tests of keyed tails alone. -/
def Allowed (keyed : V → Prop) : p.Call K → Prop | .testSeed .. => False | .testTail _ v => keyed v | _ => True
/-- One call: a step of the seed's game, or a challenge on a named row. -/
def Next (keyed : V → Prop) (σ σ' : p.ManyState K Lb C) : Prop :=
  (σ'.sent = σ.sent ∧ (σ'.game = σ.game ∨ ∃ y, Allowed keyed y ∧ σ'.game = step σ.game Safe y)) ∨
    (σ'.game = σ.game ∧ ∃ z, z.1 ∈ σ.game.tailTests ∧ σ'.sent = σ.sent ++ [z])
theorem Next.same (σ : p.ManyState K Lb C) : Next keyed σ σ := .inl ⟨rfl, .inl rfl⟩

theorem Next.game (σ : p.ManyState K Lb C) {y : p.Call K} (hy : Allowed keyed y) :
    Next keyed σ { σ with game := step σ.game Safe y } := .inl ⟨rfl, .inr ⟨y, hy, rfl⟩⟩

theorem next_name (s : S) (v : V) (σ : p.ManyState K Lb C) : Next keyed σ (nameRow keyed s v σ).2 := by
  unfold nameRow
  split_ifs with h
  exacts [.inl ⟨rfl, .inr ⟨.testTail s v, h, rfl⟩⟩, .same σ]
theorem next_many (side : Fin Q → Bool) (d : p.ManyDraws K Y Lb C Q) (x : p.ManyCall K Lb C)
    (σ : p.ManyState K Lb C) : Next keyed σ (manyHost k keyed side d x σ).2 := by
  cases x with
  | game y => cases y <;> first | exact .same σ | (refine Next.game σ ?_; trivial)
  | name s v => exact next_name s v σ
  | challenge s v l M₀ M₁ =>
    simp only [manyHost]
    by_cases h : σ.sent.length < Q ∧ (s, v) ∈ σ.game.tailTests
    · rw [dif_pos h]
      cases d.key k s v with
      | none => exact .same σ
      | some y => exact .inr ⟨rfl, ((s, v), _), h.2, rfl⟩
    · rw [dif_neg h]; exact .same σ
  | _ => exact .same σ

/-- Named rows are keyed, safe, dealt and not shown, no seed is tested, and challenges went to named rows. -/
structure Inv (keyed : V → Prop) (σ : p.ManyState K Lb C) : Prop where
  dealt : Lk.GInv σ.game
  seeds : σ.game.seedTests = ∅
  tests : ∀ z ∈ σ.game.tailTests, keyed z.2 ∧ Safe σ.game z.1 z.2 true
  rows : ∀ z ∈ σ.sent, z.1 ∈ σ.game.tailTests

theorem inv_init : Inv keyed ({} : p.ManyState K Lb C) :=
  ⟨fun _ h => absurd h (notMem_empty _), rfl, fun _ h => absurd h (notMem_empty _), fun _ h => by simp at h⟩

theorem move_new {γ : p.State K} {y : p.Call K} {z : S × V} (h : z ∈ (move γ y).tailTests) :
    z ∈ γ.tailTests ∨ (y = .testTail z.1 z.2 ∧ z ∉ γ.tails) := by
  cases y with
  | testTail s v =>
    simp only [move] at h
    split_ifs at h with hc
    · rcases mem_insert.1 h with rfl | h
      exacts [.inr ⟨rfl, hc.2⟩, .inl h]
    · exact .inl h
  | _ => left; revert h; simp only [move]; (try split_ifs) <;> exact id

theorem Inv.next {σ σ' : p.ManyState K Lb C} (h : Inv keyed σ) (hn : Next keyed σ σ') : Inv keyed σ' := by
  obtain ⟨γ, l⟩ := σ'
  rcases hn with ⟨e, rfl | ⟨y, hy, rfl⟩⟩ | ⟨rfl, z, hz, e⟩
  · exact ⟨h.dealt, h.seeds, h.tests, fun z hz => h.rows z (e ▸ hz)⟩
  · refine ⟨Lk.step_inv h.dealt y, ?_, fun z hz => ?_, fun z hz => Lk.step_tests _ y (h.rows z (e ▸ hz))⟩
    · rcases Lk.step_cases σ.game y with e | e <;> simp only [e]
      · cases y <;> first | exact hy.elim | (simp only [move]; (try split_ifs) <;> exact h.seeds)
      · exact h.seeds
    · dsimp only [step] at hz ⊢
      split_ifs at hz ⊢ with hc
      · refine ⟨?_, hc.2 z hz⟩
        rcases move_new hz with m | ⟨rfl, -⟩
        exacts [(h.tests z m).1, hy]
      · exact h.tests z hz
  · refine ⟨h.dealt, h.seeds, h.tests, fun w hw => ?_⟩
    dsimp only at e hw
    rw [e, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    exacts [h.rows w hw, hz]

theorem Next.length_le {σ σ' : p.ManyState K Lb C} (hn : Next keyed σ σ') : σ.sent.length ≤ σ'.sent.length := by
  rcases hn with ⟨e, -⟩ | ⟨-, z, -, e⟩ <;> simp [e]

/-- Challenge i went to the row g. -/
def Hit (i : ℕ) (g : S × V) (σ : p.ManyState K Lb C) : Prop := σ.sent[i]?.map (·.1) = some g
/-- Challenge i did not go to g and no longer can. -/
def Dead (i : ℕ) (g : S × V) (σ : p.ManyState K Lb C) : Prop := ¬ Hit i g σ ∧
  (i < σ.sent.length ∨ (g ∉ σ.game.tailTests ∧ (g ∈ σ.game.tails ∨ ¬ Safe σ.game g.1 g.2 true)))

theorem hit_append {i : ℕ} {g : S × V} {σ : p.ManyState K Lb C} {γ : p.State K} {z : (S × V) × Lb × Sent C} :
    Hit i g (⟨γ, σ.sent ++ [z]⟩ : p.ManyState K Lb C) ↔ Hit i g σ ∨ (σ.sent.length = i ∧ z.1 = g) := by
  unfold Hit
  rcases lt_trichotomy i σ.sent.length with h | h | h
  · simp [List.getElem?_append_left h, h.ne']
  · simp [h]
  · have h1 : (σ.sent ++ [z])[i]? = none := List.getElem?_eq_none (by simp; omega)
    have h2 : σ.sent[i]? = none := List.getElem?_eq_none h.le
    simp [h1, h2, h.ne]

theorem Dead.next {i : ℕ} {g : S × V} {σ σ' : p.ManyState K Lb C} (h : Dead i g σ) (hn : Next keyed σ σ') :
    Dead i g σ' := by
  obtain ⟨γ, l⟩ := σ'
  rcases hn with ⟨rfl, rfl | ⟨y, -, rfl⟩⟩ | ⟨rfl, z, hz, rfl⟩
  · exact h
  · refine ⟨h.1, h.2.imp id fun ⟨h1, h2⟩ => ⟨fun m => ?_,
      h2.imp (fun e => Lk.step_tails _ y e) fun e e' => e (safe_of_step _ y e')⟩⟩
    have hm : g ∈ (move σ.game y).tailTests := by
      rcases Lk.step_cases σ.game y with e | e <;> simp only [e] at m
      exacts [m, absurd m h1]
    rcases h2 with h2 | h2
    · exact (move_new hm).elim h1 fun e => e.2 h2
    · simp only [step_refuse _ _ hm fun e => h2 (safe_of_move _ _ e)] at m
      exact h1 m
  · refine ⟨fun m => ?_, h.2.imp (fun e => by simp; omega) id⟩
    rcases hit_append.1 m with m | ⟨m1, m2⟩
    · exact h.1 m
    · exact h.2.elim (by omega) fun e => e.1 (m2 ▸ hz)

/-- Until challenge i is sealed, the sides from i on are not read. -/
theorem side_step {side side' : Fin Q → Bool} {i : ℕ} (hs : ∀ j : Fin Q, j.val < i → side j = side' j)
    (d : p.ManyDraws K Y Lb C Q) (x : p.ManyCall K Lb C) {σ : p.ManyState K Lb C} (h : σ.sent.length ≤ i) :
    (i < (manyHost k keyed side d x σ).2.sent.length ∧ i < (manyHost k keyed side' d x σ).2.sent.length) ∨
      (manyHost k keyed side' d x σ = manyHost k keyed side d x σ ∧ (manyHost k keyed side d x σ).2.sent.length ≤ i) := by
  cases x with
  | game y => cases y <;> exact .inr ⟨rfl, h⟩
  | name s v => exact .inr ⟨rfl, by simp only [manyHost, nameRow]; split_ifs <;> exact h⟩
  | challenge s v l M₀ M₁ =>
    simp only [manyHost]
    by_cases hc : σ.sent.length < Q ∧ (s, v) ∈ σ.game.tailTests
    · rw [dif_pos hc, dif_pos hc]
      cases d.key k s v with
      | none => exact .inr ⟨rfl, h⟩
      | some y =>
        rcases h.lt_or_eq with h | h
        · exact .inr ⟨by rw [hs ⟨_, hc.1⟩ h], by simp; omega⟩
        · exact .inl ⟨by simp; omega, by simp; omega⟩
    · rw [dif_neg hc, dif_neg hc]
      exact .inr ⟨rfl, h⟩
  | _ => exact .inr ⟨rfl, h⟩
end Seed.Setup.Many
