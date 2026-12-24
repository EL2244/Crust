import Refine.ChainBoard.Proof.CarryModel

/-! # Posts that came in the block of a root

The model's premise on time looks for an entry in the w blocks after the start of a stage. A post may also stand in the
block whose root opened its round. Blocks that repeat each post on the board have the same run, and meet the premise. -/

namespace Refine.ChainBoard.Proof.Model
open Finset Consensus.Receipts
variable {N q w : ℕ} {B : Blocks N}

/-- The posts on a board, as entries. -/
def posted (b : Board N) : List (Entry N) :=
  (List.finRange N).filterMap fun j => (b.now.posts j).map (.post b.round j)

theorem mem_posted {b : Board N} {e : Entry N} : e ∈ posted b ↔ ∃ j p, b.now.posts j = some p ∧ e = .post b.round j p := by
  simp only [posted, List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]
  exact ⟨fun ⟨j, p, h1, h2⟩ => ⟨j, p, h1, h2.symm⟩, fun ⟨j, p, h1, h2⟩ => ⟨j, p, h1, h2.symm⟩⟩

theorem fold_skips {b : Board N} (l : List (Entry N)) (h : ∀ e ∈ l, ¬ b.Admits q e) : l.foldl (Board.apply q) b = b := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldl_cons, Board.apply, if_neg (h e List.mem_cons_self)]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- Each block ends with the posts that are on the board. -/
def again (q w : ℕ) (B : Blocks N) : Blocks N where
  roots := B.roots
  entries k := B.entries k ++ posted (filled q w B (k - 1))

theorem run_again (h : ℕ) : run q w (again q w B) h = run q w B h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [run_succ, run_succ]
    congr 1
    have e : before q w (again q w B) h = before q w B h := by rw [before, ih]; rfl
    rw [filled, e]
    show (B.entries (h + 1) ++ posted (filled q w B h)).foldl _ _ = _
    rw [List.foldl_append]
    refine fold_skips _ fun x hx ha => ?_
    obtain ⟨j, p, h1, rfl⟩ := mem_posted.1 hx
    have : (filled q w B h).now.posts j = none := ha.2.2.2
    rw [h1] at this
    cases this

theorem before_again (h : ℕ) : before q w (again q w B) h = before q w B h := by rw [before, run_again]; rfl

theorem of_again {k : ℕ} {e : Entry N} (he : e ∈ (again q w B).entries k) : e ∈ B.entries k ∨ ∃ r j p, e = .post r j p :=
  (List.mem_append.1 he).imp_right fun h => by
    obtain ⟨j, p, -, rfl⟩ := mem_posted.1 h
    exact ⟨_, _, _, rfl⟩

variable {E : ℕ} {honest : Finset (Fin N)} {live : ℕ → Bool} {D : Data N}

theorem truthful_again (ht : Truthful q w B E honest D) : Truthful q w (again q w B) E honest D := by
  intro h hh e he
  rw [before_again]
  rcases of_again he with he | ⟨r, j, p, rfl⟩
  · exact ht h hh e he
  · trivial

/-- The model's premise on time, where a post may also be on the board already. -/
def InTime (q w : ℕ) (B : Blocks N) (E : ℕ) (honest : Finset (Fin N)) (live : ℕ → Bool) : Prop :=
  ∀ h < E, live (before q w B h).round → (∀ e ∈ B.entries (h + 1), Fair honest (before q w B h) e) ∧
    ((before q w B h).since + w = h + 1 → ∀ j ∈ honest,
      ((before q w B h).stage = .shows → j ∈ (before q w B h).now.owing q) →
      (∃ k < w, ∃ e ∈ B.entries (h + 1 - k), Due (before q w B h).round (before q w B h).stage j e) ∨
        (before q w B h).stage = .posts ∧ ∃ p, (before q w B h).now.posts j = some p)

theorem timely_again (hw : 0 < w) (ht : InTime q w B E honest live) : Timely q w (again q w B) E honest live := by
  intro h hh
  rw [before_again]
  intro hl
  obtain ⟨h1, h2⟩ := ht h hh hl
  refine ⟨fun e he => ?_, fun hs j hj ho => ?_⟩
  · rcases of_again he with he | ⟨r, j, p, rfl⟩
    · exact h1 e he
    · trivial
  · rcases h2 hs j hj ho with ⟨k, hk, e, he, hd⟩ | ⟨hst, p, hp⟩
    · exact ⟨k, hk, e, List.mem_append_left _ he, hd⟩
    · exact ⟨0, hw, .post (filled q w B h).round j p,
        List.mem_append_right _ (mem_posted.2 ⟨j, p, (filled_grows h).1 j p hp, rfl⟩), hst, (filled_same h).round, rfl⟩

/-! ## The start of a stage -/

theorem rank_inj {a b : Stage} (h : a.rank = b.rank) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem stage_step (h : ℕ) (hr : (run q w B h).round = (run q w B (h + 1)).round) :
    (run q w B h).stage.rank ≤ (run q w B (h + 1)).stage.rank ∧
      ((run q w B h).stage = (run q w B (h + 1)).stage → (run q w B (h + 1)).since = (run q w B h).since) := by
  have h0 : B.roots (h + 1) = 0 := by
    by_contra h0
    have := root_ends (q := q) (w := w) h0
    omega
  have hs := filled_same (q := q) (w := w) (B := B) h
  rw [before_zero h0] at hs
  rw [run_succ] at hr ⊢
  rcases ends (q := q) (w := w) (filled q w B h) (h + 1) with he | ⟨s, he, hk⟩ | ⟨he, -⟩ <;> rw [he] at hr ⊢
  · exact ⟨by rw [hs.stage], fun _ => hs.since⟩
  · rw [hs.stage] at hk
    refine ⟨show _ ≤ s.rank by omega, fun x => ?_⟩
    have : (run q w B h).stage = s := x
    rw [this] at hk
    omega
  · have h1 : (run q w B h).round = (filled q w B h).round + 1 := hr
    have := hs.round
    omega

theorem same_stage {g k : ℕ} (h : g ≤ k) (hr : (run q w B g).round = (run q w B k).round) :
    (run q w B g).stage.rank ≤ (run q w B k).stage.rank ∧
      ((run q w B g).stage = (run q w B k).stage → (run q w B k).since = (run q w B g).since) := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨le_rfl, fun _ => rfl⟩
  | succ k hk ih =>
    have h1 := round_mono (q := q) (w := w) (B := B) hk
    have h2 := (round_step (q := q) (w := w) (B := B) k).1
    have h3 := ih (by omega)
    have h4 := stage_step (q := q) (w := w) (B := B) k (by omega)
    refine ⟨h3.1.trans h4.1, fun x => ?_⟩
    have h5 : (run q w B g).stage = (run q w B k).stage := rank_inj (by have := h4.1; rw [← x] at this; omega)
    exact (h4.2 (h5.symm.trans x)).trans (h3.2 h5)

theorem since_le (k : ℕ) : (run q w B k).since ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hs := (filled_same (q := q) (w := w) (B := B) k).since
    have : (filled q w B k).since ≤ k + 1 := by
      by_cases h0 : B.roots (k + 1) = 0
      · rw [before_zero h0] at hs
        omega
      · rw [before_root h0] at hs
        exact hs.le
    rw [run_succ]
    rcases ends (q := q) (w := w) (filled q w B k) (k + 1) with he | ⟨s, he, -⟩ | ⟨he, -⟩ <;> rw [he]
    · exact this
    · exact le_rfl
    · exact le_rfl

end Refine.ChainBoard.Proof.Model
