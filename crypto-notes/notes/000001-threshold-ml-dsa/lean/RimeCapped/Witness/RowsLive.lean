import RimeCapped.Proof.Rows.All
import RimeCapped.Proof.Early.Known
import RimeCapped.Witness.Samplers
import RimeCapped.Witness.Toy
/-! # The premises of the bound in numbers hold together at each of the eight rows -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Real Common Row

/-- The row with tests that pass nothing. It serves to read the values that do not depend on the tests. -/
def bare (r : Ints) : Row := r.row ⟨fun _ => False, fun _ _ => False, fun _ _ => False⟩
/-- The widest sound tests: each passes just what the premises allow. -/
def widest (r : Ints) : Tests r where
  passes c := c ∈ Ball ∧ Peak 490 c
  admits I c := (c ∈ Ball ∧ Peak 490 c) ∧ (bare r).Admissible I c
  check x s := (bare r).excess (real x) ≤ 0 ∧ ∀ z < r.counts.length, #{i | ∀ y ∈ s i,
    ((y.2 ∈ Ball ∧ Peak 490 y.2) ∧ (bare r).Admissible y.1 y.2) ∧ (bare r).level z < nu (ρ := bare r) y.1 y.2 (real x)} ≤ r.counts.getD z 0
/-- **The rows are live.** At each row the widest tests are sound, some samplers meet the premise on draws within the allowance of Figures, a draw
passes the key check with positive chance, and empty books have room for a session. The chance is shown to be positive and no more. -/
def RowsLive : Prop := ∀ r ∈ rows, (widest r).Sound ∧ (1 / 2 ^ 60 + 0 : ℝ) ≤ 1 / 2 ^ 59 ∧
  (∃ D : Draws (r.row (widest r)), D.Near (r.choice (1 / 2 ^ 60) 0) ∧ 0 < D.passRate) ∧
  r.K ≤ r.Qa ∧ (Books.empty : Books (r.row (widest r))).Holds r.ns

set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball
theorem widest_sound (r : Ints) : (widest r).Sound := ⟨fun _ h => h, fun _ _ h => h, fun _ _ h => ⟨h.1, fun z hz => by
  have := h.2 z hz
  convert this using 3
  exact Iff.rfl⟩⟩
theorem real_zero : real (0 : Pair) = 0 := by ext <;> simp [real]
theorem zero_mem_piece {r} (hr : r ∈ rows) (t : Tests r) (h : t.Sound) : 0 ∈ (r.row t).piece.support := by
  have F := Rows.rowsFit r hr t h 0 0
  have s1 := F.pieces.1
  have s2 := F.pieces.2.1
  simp only [Row.piece, gauss₂, Bool.false_eq_true, if_false, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨0, mem_each fun _ => Gauss.mem_support_gauss (by positivity) _ _, 0, mem_each fun _ => Gauss.mem_support_gauss (by positivity) _ _, rfl⟩
theorem widest_check (r : Ints) (y) : (widest r).check 0 fun _ => some y := by
  refine ⟨?_, fun z _ => le_trans (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ h => ?_))) (Nat.zero_le _)⟩
  · rw [real_zero]; simp [bare, Row.excess, energy]; positivity
  · have := (h _ rfl).2
    rw [real_zero] at this
    simp [bare, nu, Row.inner, Row.shift, turn, scale_zero] at this
    exact absurd this (not_lt.2 (by positivity))
theorem rows_room : ∀ r ∈ rows, ∀ t : Tests r, r.K ≤ r.Qa ∧ (Books.empty : Books (r.row t)).Holds r.ns := by
  intro r hr t
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, fun v => ?_, fun v => ?_⟩ <;>
    simp only [Books.empty, List.map_nil, List.sum_nil, zero_add, card_empty, Nat.cast_zero, Books.reserve1, Books.reserve2] <;>
    exact mul_le_mul_of_nonneg_right (by norm_num) (energy_nonneg v)
theorem rowsLive : RowsLive := fun r hr => by
  obtain ⟨D, h, hp⟩ := samplers (r.row (widest r)) (r.choice (1 / 2 ^ 60) 0) (by simp [Ints.choice]; positivity) (by simp [Ints.choice])
    (by simp [Ints.choice]) (by simp [Ints.choice])
  obtain ⟨I⟩ : Nonempty (Places r.m) := Early.nonempty_places (Rows.rowsFit r hr _ (widest_sound r) 0 0).sizes.2.2.1
  obtain ⟨o, ho⟩ := exists_ball
  exact ⟨widest_sound r, by norm_num, ⟨D, h, hp 0 (zero_mem_piece hr _ (widest_sound r)) _ (fun _ => ⟨(I, _), Option.mem_def.2 rfl, ho⟩)
    (widest_check r _)⟩, rows_room r hr _⟩
end RimeCapped.Wit
