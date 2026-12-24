import Glaze.Lasting.Copies.Witness.Core

/-! # Controls: each of six tests is needed

Each control is one play at 17 of 25. With one test left out it shows two answers on one nonce, or a second verdict on a
partner that has failed on the same store. Under all rules the same move has no event. One more play drops the tests on the
name with no load of an old file, and one shows that the coins must read the count. -/

namespace Glaze.Lasting.Copies.Witness

variable {Mem File Coins : Type}

/-- Moves `t₁` and `t₂` show two calls at one place of one count, on different parts, whose replies differ by `key`. -/
def Forks (G : Setting Mem File Coins) (off : Test → Bool) (t₁ t₂ key : ℕ) : Prop :=
  ∃ h₁ h₂ i o₁ o₂, G.event off t₁ = .showed h₁ i o₁ ∧ G.event off t₂ = .showed h₂ i o₂ ∧ h₁.count = h₂.count ∧
    h₁.calls[i]? ≠ h₂.calls[i]? ∧ o₂.reply = o₁.reply + key

/-- Moves `t₁ < t₂` are writes of two pools on one store, and the signer `j` fails in both. -/
def Retests (G : Setting Mem File Coins) (off : Test → Bool) (t₁ t₂ j : ℕ) : Prop :=
  ∃ h₁ h₂ i₁ i₂ n S, t₁ < t₂ ∧ G.event off t₁ = .passed h₁ i₁ {j} ∧ G.event off t₂ = .passed h₂ i₂ {j} ∧
    h₁.count ≠ h₂.count ∧ h₁.task.pool = some (n, S) ∧ h₂.task.pool = some (n, S) ∧ j ∈ S

theorem Forks.not_chain {G : Setting Mem File Coins} {off t₁ t₂ key} (h : Forks G off t₁ t₂ key) : ¬ ChainAt off := fun c => by
  obtain ⟨h₁, h₂, i, o₁, o₂, a, b, e, d, -⟩ := h
  exact d ((c _ _ _ G).2.2.2 _ _ _ _ _ _ _ a b e).1

theorem Retests.not_marks {G : Setting Mem File Coins} {off t₁ t₂ j} (h : Retests G off t₁ t₂ j) : ¬ MarksAt off := fun c => by
  obtain ⟨h₁, h₂, i₁, i₂, n, S, lt, a, b, -, p₁, p₂, hj⟩ := h
  exact Finset.disjoint_singleton_right.1 ((c _ _ _ G).2.1 _ _ _ _ _ _ _ _ _ _ _ lt a b p₁ p₂) hj

theorem not_order (G : Setting Mem File Coins) {off} (t : ℕ) (h : last (G.logged off t).2 ≠ last (G.reduced off t).2) :
    ¬ OrderAt off := fun c => h (congrArg last (c _ _ _ G t).1)

/-- A copy after the start, and two requests for an answer. -/
def twoTakes : List Move :=
  [.start (pool 0) 0, .step 0, .step 0, .copy 0, .take 0 [answer 1], .take 1 [answer 2], .step 0, .step 0, .step 1, .step 1]

/-- A resume on another list than that of the entry. -/
def otherList : List Move :=
  [.start (pool 0) 0, .step 0, .step 0, .take 0 [answer 1], .step 0, .step 0,
   .resume ⟨1, pool 0, 0, [[answer 2]]⟩, .step 1, .step 1, .step 1, .step 1]

/-- Three pools read side by side, two on guesses of partner 5 and one on true messages, and then write in turn. -/
def sideBySide : List Move :=
  [.start (pool 0) 0, .start (pool 0) 0, .start (pool 0) 0, .step 0, .step 0, .step 1, .step 1, .step 2, .step 2,
   .take 0 [guess 5 1], .take 1 [guess 5 2], .take 2 [3], .step 0, .step 1, .step 2, .step 0, .step 1, .step 2]

/-- A wrong guess, a drop, and a second guess in a pool on the old file. -/
def oldFile : List Move :=
  [.start (pool 0) 0, .step 0, .step 0, .take 0 [guess 5 1], .step 0, .step 0, .drop,
   .start (pool 0) 0, .step 1, .step 1, .take 1 [guess 5 2], .step 1, .step 1]

/-- A copy from before the last write of a set-up makes this write after a wrong guess and a drop. A second guess follows. -/
def lateWrite : List Move :=
  [.start setup 0, .step 0, .take 0 [answer 0, 4], .step 0, .step 0, .step 0, .copy 0, .step 0,
   .start (pool 1) 0, .step 2, .step 2, .take 2 [guess 5 1], .step 2, .step 2, .drop, .step 1,
   .start (pool 1) 0, .step 3, .step 3, .take 3 [guess 5 2], .step 3, .step 3]

/-- The answer of the first pool on the challenge `e`. -/
def reply (e : ℕ) : Shown := ⟨∅, coins ⟨1, pool 0, 0, []⟩ 0 % 2 ^ 256 + e * 12345, false⟩

/-- Without the test on the entry at a take, two answers on one nonce differ by the key. -/
theorem take_needed : Forks (setting true twoTakes) (without .take) 7 9 12345 ∧ (setting true twoTakes).event rules 9 = .quiet ∧
    ¬ ChainAt (without .take) ∧ ¬ OrderAt (without .take) := by
  have h : Forks (setting true twoTakes) (without .take) 7 9 12345 :=
    ⟨⟨1, pool 0, 0, [[answer 1]]⟩, ⟨1, pool 0, 0, [[answer 2]]⟩, 1, reply 1, reply 2, by decide +kernel⟩
  exact ⟨h, by decide +kernel, h.not_chain, not_order (setting true twoTakes) 10 (by decide +kernel)⟩

/-- Without the test on the list at a resume, two answers on one nonce differ by the key. -/
theorem list_needed : Forks (setting true otherList) (without .list) 5 10 12345 ∧ (setting true otherList).event rules 10 = .quiet ∧
    ¬ ChainAt (without .list) ∧ ¬ OrderAt (without .list) := by
  have h : Forks (setting true otherList) (without .list) 5 10 12345 :=
    ⟨⟨1, pool 0, 0, [[answer 1]]⟩, ⟨1, pool 0, 0, [[answer 2]]⟩, 1, reply 1, reply 2, by decide +kernel⟩
  exact ⟨h, by decide +kernel, h.not_chain, not_order (setting true otherList) 11 (by decide +kernel)⟩

/-- Without the test on marks and version in the write of M1, two guesses of one partner get verdicts, and a stale list then
erases the mark. -/
theorem version_needed : Retests (setting true sideBySide) (without .version) 15 16 5 ∧
    ((setting true sideBySide).state (without .version) 18).log.marks = ∅ ∧
    (setting true sideBySide).event rules 16 = .quiet ∧ ((setting true sideBySide).state rules 18).log.marks = {5} ∧
    ¬ MarksAt (without .version) ∧ ¬ OrderAt (without .version) := by
  have h : Retests (setting true sideBySide) (without .version) 15 16 5 :=
    ⟨⟨1, pool 0, 0, [[guess 5 1]]⟩, ⟨2, pool 0, 0, [[guess 5 2]]⟩, 1, 1, 0, Finset.range 17, by decide +kernel⟩
  exact ⟨h, by decide +kernel, by decide +kernel, by decide +kernel, h.not_marks,
    not_order (setting true sideBySide) 17 (by decide +kernel)⟩

/-- Without the tests on the name, a pool on an old file gives a second verdict after a drop. The play also needs that a load makes no
test on the name, which the model leaves out under all rules. -/
theorem name_needed : Retests (setting true oldFile) (without .name) 5 12 5 ∧ (setting true oldFile).event rules 12 = .quiet ∧
    ¬ MarksAt (without .name) ∧ ¬ OrderAt (without .name) := by
  have h : Retests (setting true oldFile) (without .name) 5 12 5 :=
    ⟨⟨1, pool 0, 0, [[guess 5 1]]⟩, ⟨2, pool 0, 0, [[guess 5 2]]⟩, 1, 1, 0, Finset.range 17, by decide +kernel⟩
  exact ⟨h, by decide +kernel, h.not_marks, not_order (setting true oldFile) 13 (by decide +kernel)⟩

/-- Three pools start while the name stands. One fails partner 5, the store is dropped, and the others move. -/
def outlive : List Move :=
  [.start (pool 0) 0, .start (pool 0) 0, .start (pool 0) 0, .step 0, .step 0, .step 1, .step 1, .step 2, .step 2,
   .take 1 [answer 1], .take 2 [guess 5 2], .take 0 [guess 5 1], .step 0, .step 0, .drop, .step 1, .step 1, .step 2, .step 2, .step 2]

/-- Without the tests on the name, and with no load of an old file, a read passes after a mark and a drop, and an answer shows.
A third pool reads for a second guess, and its write fails by the closed entry alone. -/
theorem name_outlives :
    (setting true outlive).event (without .name) 13 = .passed ⟨1, pool 0, 0, [[guess 5 1]]⟩ 1 {5} ∧
    (setting true outlive).event (without .name) 15 = .passed ⟨2, pool 0, 0, [[answer 1]]⟩ 1 ∅ ∧
    (out ((setting true outlive).event (without .name) 16)).isSome ∧ (setting true outlive).event rules 16 = .quiet ∧
    let l := ((setting true outlive).state (without .name) 18).log
    let h : Hist := ⟨3, pool 0, 0, [[guess 5 2]]⟩
    (((setting true outlive).state (without .name) 18).procs[2]?.map fun p => (p.h, p.phase)) = some (h, .read none ∅ 2) ∧
    l.passes (without .name) h (.read none ∅ 2) = false ∧ ({ l with entries := [h] } : Log).passes (without .name) h (.read none ∅ 2) = true ∧
    (setting true outlive).event (without .name) 18 = .quiet := by
  decide +kernel

/-- Two starts on equal bytes and one answer in each, on a table of coins that reads bytes and place alone. -/
def noCount : Setting (Option Digits × ℕ) Digits ℕ :=
  { setting true [.start (pool 0) 0, .start (pool 0) 0, .step 0, .step 0, .step 1, .step 1,
      .take 0 [answer 1], .take 1 [answer 2], .step 0, .step 0, .step 1, .step 1] with
    coins := fun h i => 3 ^ (200 + h.bytes + i) }

/-- If the coins do not read the count, two answers differ by the key under all rules, in game L and in the plain game. On the
table that reads the count they do not. -/
theorem count_needed :
    (out (noCount.event rules 9)).isSome ∧
    (out (noCount.event rules 11)).map Shown.reply = (out (noCount.event rules 9)).map (·.reply + 12345) ∧
    ((noCount.reduced rules 12).1.2.shown 2).getLast?.map Shown.reply =
      ((noCount.reduced rules 12).1.2.shown 1).getLast?.map (·.reply + 12345) ∧
    (out (({ noCount with coins := coins } : Setting _ _ _).event rules 11)).map Shown.reply ≠
      (out (({ noCount with coins := coins } : Setting _ _ _).event rules 9)).map (·.reply + 12345) := by
  decide +kernel

/-- Without the test on the note in the last write of a set-up, the name comes back after a drop with no mark. -/
theorem last_needed : Retests (setting false lateWrite) (without .last) 13 21 5 ∧ (setting false lateWrite).event rules 21 = .quiet ∧
    ¬ MarksAt (without .last) ∧ ¬ OrderAt (without .last) := by
  have h : Retests (setting false lateWrite) (without .last) 13 21 5 :=
    ⟨⟨2, pool 1, 0, [[guess 5 1]]⟩, ⟨3, pool 1, 0, [[guess 5 2]]⟩, 1, 1, 1, Finset.range 17, by decide +kernel⟩
  exact ⟨h, by decide +kernel, h.not_marks, not_order (setting false lateWrite) 22 (by decide +kernel)⟩

/-- If the last write of a set-up leaves the note, the name comes back after a drop with no mark. -/
theorem clear_needed : Retests (setting false lateWrite) (without .clear) 13 21 5 ∧ (setting false lateWrite).event rules 21 = .quiet ∧
    ¬ MarksAt (without .clear) ∧ ¬ OrderAt (without .clear) := by
  have h : Retests (setting false lateWrite) (without .clear) 13 21 5 :=
    ⟨⟨2, pool 1, 0, [[guess 5 1]]⟩, ⟨3, pool 1, 0, [[guess 5 2]]⟩, 1, 1, 1, Finset.range 17, by decide +kernel⟩
  exact ⟨h, by decide +kernel, h.not_marks, not_order (setting false lateWrite) 22 (by decide +kernel)⟩

end Glaze.Lasting.Copies.Witness
