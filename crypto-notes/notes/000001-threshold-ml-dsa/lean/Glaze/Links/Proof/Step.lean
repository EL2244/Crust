import Glaze.Links.Statement.Lost
import Glaze.Lasting.Proof.ColumnsBounds

/-! # One test in the game with lost marks -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Links

open Finset Glaze.Lasting
open scoped Classical

variable {Pair Digit : Type} [Fintype Digit] {n : ℕ}

theorem mem_of_lt_firstMiss {A : Fin n → Finset Digit} {x : Fin n → Digit} {c : Fin n}
    (h : (c : WithTop (Fin n)) < firstMiss A x) : x c ∈ A c :=
  by_contra fun e => absurd (min_le (mem_filter.2 ⟨mem_univ c, e⟩)) (not_le.2 h)

theorem not_mem_of_firstMiss {A : Fin n → Finset Digit} {x : Fin n → Digit} {c : Fin n} (h : firstMiss A x = c) : x c ∉ A c :=
  (mem_filter.1 (mem_of_min h)).2

theorem firstMiss_eq {A : Fin n → Finset Digit} {x : Fin n → Digit} {r : WithTop (Fin n)}
    (h1 : ∀ c : Fin n, (c : WithTop (Fin n)) < r → x c ∈ A c) (h2 : ∀ c : Fin n, r = c → x c ∉ A c) : firstMiss A x = r := by
  refine le_antisymm ?_ (Finset.le_min fun c hc => not_lt.1 fun e => (mem_filter.1 hc).2 (h1 c e))
  induction r using WithTop.recTopCoe with
  | top => exact le_top
  | coe c => exact min_le (mem_filter.2 ⟨mem_univ c, h2 c rfl⟩)

/-- The sets of the columns before `r` are narrowed. -/
def narrow (G A : Fin n → Finset Digit) (r : WithTop (Fin n)) (c : Fin n) : Finset Digit :=
  if (c : WithTop (Fin n)) < r then G c ∩ A c else G c

theorem narrow_subset (G A : Fin n → Finset Digit) (r : WithTop (Fin n)) (c : Fin n) : narrow G A r c ⊆ G c := by
  unfold narrow; split_ifs; exacts [inter_subset_left, Subset.refl _]

theorem mem_narrow {G A : Fin n → Finset Digit} {x : Fin n → Digit} (h : ∀ c, x c ∈ G c) (c : Fin n) :
    x c ∈ narrow G A (firstMiss A x) c := by
  unfold narrow; split_ifs with e; exacts [mem_inter.2 ⟨h c, mem_of_lt_firstMiss e⟩, h c]

theorem card_eq_one_of_subset {g g' : Finset Digit} {x : Digit} (hx : x ∈ g') (h : g' ⊆ g) (one : g.card ≤ 1) : g'.card = 1 :=
  le_antisymm ((card_le_card h).trans one) (card_pos.2 ⟨x, hx⟩)

namespace Book

/-- The count of failures after a test with the outcome `r`. -/
def count (F : ℕ) (s : Book Pair Digit n) (t : Probe Pair Digit n) (r : WithTop (Fin n)) : ℕ :=
  if r = ⊤ then s.fails t.pair else if t.late then s.fails t.pair + 1 else F + 1

/-- The state after a test with the outcome `r`. -/
def next (F : ℕ) (s : Book Pair Digit n) (t : Probe Pair Digit n) (r : WithTop (Fin n)) : Book Pair Digit n where
  view := some r :: s.view
  stored := if t.late then insert t.pair s.stored else s.stored
  fails := Function.update s.fails t.pair (s.count F t r)
  fits := Function.update s.fits t.pair (narrow (s.fits t.pair) t.pass r)

/-- The test is refused. -/
def Refuses (F : ℕ) (s : Book Pair Digit n) (t : Probe Pair Digit n) : Prop := F < s.fails t.pair ∨ (t.pair ∈ s.stored ∧ ¬ t.late)

variable {F : ℕ} (σ : List (Shown n) → Probe Pair Digit n) {s : Book Pair Digit n}

theorem step_refused (Δ : Pair → Fin n → Digit) (h : s.Refuses F (σ s.view)) :
    step F σ Δ s = { s with view := none :: s.view } := if_pos h

theorem step_taken (Δ : Pair → Fin n → Digit) (h : ¬ s.Refuses F (σ s.view)) :
    step F σ Δ s = s.next F (σ s.view) (firstMiss (σ s.view).pass (Δ (σ s.view).pair)) := if_neg h

theorem play_succ (Δ : Pair → Fin n → Digit) (s : Book Pair Digit n) (t : ℕ) :
    play F σ Δ s (t + 1) = step F σ Δ (play F σ Δ s t) := Function.iterate_succ_apply' _ _ _

theorem le_count {t : Probe Pair Digit n} (h : ¬ s.Refuses F t) (r : WithTop (Fin n)) : s.fails t.pair ≤ s.count F t r := by
  have := not_lt.1 (not_or.1 h).1
  unfold count; split_ifs <;> omega

theorem fails_self (t : Probe Pair Digit n) (r : WithTop (Fin n)) : (s.next F t r).fails t.pair = s.count F t r := by
  simp only [next, Function.update_self]

theorem fails_ne (t : Probe Pair Digit n) (r : WithTop (Fin n)) {p : Pair} (h : p ≠ t.pair) : (s.next F t r).fails p = s.fails p :=
  Function.update_of_ne h ..

theorem fits_self (t : Probe Pair Digit n) (r : WithTop (Fin n)) :
    (s.next F t r).fits t.pair = narrow (s.fits t.pair) t.pass r := by simp only [next, Function.update_self]

theorem fits_ne (t : Probe Pair Digit n) (r : WithTop (Fin n)) {p : Pair} (h : p ≠ t.pair) : (s.next F t r).fits p = s.fits p :=
  Function.update_of_ne h ..

theorem known_next (t : Probe Pair Digit n) (r : WithTop (Fin n)) :
    (s.next F t r).known = Function.update s.known t.pair (univ.filter fun c => (narrow (s.fits t.pair) t.pass r c).card = 1) :=
  funext fun p => by
    by_cases e : p = t.pair
    · subst e; simp only [known, next, Function.update_self]
    · simp only [known, next, Function.update_of_ne e]

/-- The digits fit. -/
def Fits (s : Book Pair Digit n) (Δ : Pair → Fin n → Digit) : Prop := ∀ p c, Δ p c ∈ s.fits p c

theorem Fits.next {Δ : Pair → Fin n → Digit} (h : s.Fits Δ) (t : Probe Pair Digit n) :
    (s.next F t (firstMiss t.pass (Δ t.pair))).Fits Δ := fun p c => by
  by_cases e : p = t.pair
  · subst e; simp only [Book.next, Function.update_self]; exact mem_narrow (h _) c
  · simp only [Book.next, Function.update_of_ne e]; exact h p c

theorem fits_next_subset (t : Probe Pair Digit n) (r : WithTop (Fin n)) (p : Pair) (c : Fin n) :
    (s.next F t r).fits p c ⊆ s.fits p c := by
  by_cases e : p = t.pair
  · subst e; simp only [Book.next, Function.update_self]; exact narrow_subset _ _ _ _
  · simp only [Book.next, Function.update_of_ne e]; exact Subset.refl _

theorem Fits.step {Δ : Pair → Fin n → Digit} (h : s.Fits Δ) :
    (step F σ Δ s).Fits Δ ∧ (∀ p, s.known p ⊆ (step F σ Δ s).known p) ∧ ∀ p, s.fails p ≤ (step F σ Δ s).fails p := by
  by_cases e : s.Refuses F (σ s.view)
  · rw [step_refused σ Δ e]; exact ⟨h, fun _ => Subset.refl _, fun _ => le_rfl⟩
  · rw [step_taken σ Δ e]
    refine ⟨h.next _, fun p c hc => mem_filter.2 ⟨mem_univ _,
      card_eq_one_of_subset (h.next _ p c) (fits_next_subset _ _ p c) (mem_filter.1 hc).2.le⟩, fun p => ?_⟩
    by_cases e' : p = (σ s.view).pair
    · subst e'; simp only [Book.next, Function.update_self]; exact le_count e _
    · simp only [Book.next, Function.update_of_ne e', le_refl]

theorem Fits.play {Δ : Pair → Fin n → Digit} (h : s.Fits Δ) (t : ℕ) :
    (play F σ Δ s t).Fits Δ ∧ (∀ p, s.known p ⊆ (play F σ Δ s t).known p) ∧ ∀ p, s.fails p ≤ (play F σ Δ s t).fails p := by
  induction t with
  | zero => exact ⟨h, fun _ => Subset.refl _, fun _ => le_rfl⟩
  | succ t ih =>
    rw [play_succ]
    obtain ⟨h1, h2, h3⟩ := ih.1.step (F := F) σ
    exact ⟨h1, fun p => (ih.2.1 p).trans (h2 p), fun p => (ih.2.2 p).trans (h3 p)⟩

theorem fits_start (Δ : Pair → Fin n → Digit) : (start : Book Pair Digit n).Fits Δ := fun _ _ => mem_univ _

end Book

theorem lostPassedClaim : LostPassedClaim := by
  intro V f q n b F t σ Δ s test s'
  have fit : s.Fits Δ := ((Book.fits_start Δ).play σ t).1
  have e : s' = Book.step F σ Δ s := Book.play_succ σ Δ _ t
  refine ⟨fun p => ⟨fit p, e ▸ (fit.step σ).2.1 p⟩, fun h => ?_⟩
  by_cases hr : s.Refuses F test
  · rw [e, Book.step_refused σ Δ hr] at h; simp at h
  rw [e, Book.step_taken σ Δ hr] at h ⊢
  have top : firstMiss test.pass (Δ test.pair) = ⊤ := by simpa [Book.next] using h
  have fit' := fit.next (F := F) test
  rw [top] at fit' ⊢
  have eq : ∀ c, (s.next F test ⊤).fits test.pair c = s.fits test.pair c ∩ test.pass c := fun c => by
    simp only [Book.next, Function.update_self, narrow, WithTop.coe_lt_top, if_true]
    congr!
  refine ⟨?_, fun c => ⟨eq c ▸ fit' _ c, eq c, fun h1 => mem_filter.2 ⟨mem_univ _, card_eq_one_of_subset (fit' _ c) ?_ h1⟩⟩⟩
  · exact (Book.fails_self test ⊤).trans_le ((if_pos rfl).trans_le (not_lt.1 (not_or.1 hr).1))
  · rw [eq c]; exact inter_subset_right

end Glaze.Links

end
