import KeyMoves.Bytes.Witness.Figures

/-! # The terms that are no advantages over a century of committees

A new committee of 25 on each day of a century has 913,125 places, and one in each term of 532 seconds has 148,296,975 (section 6 of
proofs/key-moves-by-rows.md). `century_figures` gives the slots and both sides of the sum at these counts, for strings of 512 bits and `Q = 2 ^ 128`. The bound
`2 ^ 70` on `made` holds `2 ^ 64` moves of 51 calls. Neither count of places meets the premise of `rest_figures`. -/
noncomputable section
namespace KeyMoves.Bytes.Witness

/-- An entry holds the places and the logarithms of the cap, of a bound under the slots, and of a figure under and a figure over the sum. -/
def CenturyFigures : Prop :=
  (∀ y ∈ [(913125, 20, 60, 66, 54), (913125, 64, 104, 22, 20), (148296975, 20, 75, 51, 49), (148296975, 64, 119, 7, 5)],
    ∀ (T : Sorts) (F : Frame T) (γ : ℝ) (calls made held : ℕ), F.n = y.1 → F.cap = 2 ^ y.2.1 → F.bits = 512 → calls + held = 2 ^ 128 → made ≤ 2 ^ 70 →
      1 / 2 ^ 256 ≤ γ → γ ≤ 1 / 2 ^ 255 → (2 ^ y.2.2.1 < Fintype.card F.Slot ∧ Fintype.card F.Slot < 2 ^ (y.2.2.1 + 1)) ∧
        faults F + 1 / 2 ^ y.2.2.2.1 < rest F γ calls made held ∧ rest F γ calls made held < faults F + 1 / 2 ^ y.2.2.2.2) ∧
  ∀ (T : Sorts) (F : Frame T), 0 < F.cap → 913125 ≤ F.n → 2 ^ 40 < Fintype.card F.Slot

theorem le_rest {T : Sorts} {F : Frame T} {γ g : ℝ} {calls made held : ℕ} (hg : 0 ≤ g) (h : g ≤ γ) :
    faults F + 4 * Fintype.card F.Slot * (calls + held : ℕ) * g ≤ rest F γ calls made held := by
  have a : 4 * Fintype.card F.Slot * (calls + held : ℕ) * g ≤ 4 * (made + Fintype.card F.Slot : ℝ) * (calls + held + Fintype.card F.Slot) * γ := by
    have x : (Fintype.card F.Slot : ℝ) ≤ made + Fintype.card F.Slot := le_add_of_nonneg_left (by positivity)
    have y : ((calls + held : ℕ) : ℝ) ≤ calls + held + Fintype.card F.Slot := by push_cast; exact le_add_of_nonneg_right (by positivity)
    gcongr
  have b : 0 ≤ 16 * (calls + held : ℝ) ^ 2 / 2 ^ F.bits := by positivity
  have c : 0 ≤ 4 * (calls + held : ℝ) / 2 ^ 256 := by positivity
  unfold faults rest; linarith

set_option exponentiation.threshold 600 in
theorem century_figures : CenturyFigures := by
  refine ⟨fun y hy T F γ calls made held n cap bits hQ hm lo hi => ?_, fun T F cap n => ?_⟩
  · have s : Fintype.card F.Slot = 2 * y.1 ^ 2 * 2 ^ y.2.1 := by rw [card_slot, n, cap]
    have below := le_rest (F := F) (calls := calls) (made := made) (held := held) (by positivity) lo
    have above : rest F γ calls made held ≤ faults F + guesses 512 (1 / 2 ^ 255) (2 ^ 128 : ℕ) (2 ^ 70 + 2 * y.1 ^ 2 * 2 ^ y.2.1 : ℕ) := by
      refine (rest_le (x := 2 ^ 70 + 2 * y.1 ^ 2 * 2 ^ y.2.1) (le_trans (by positivity) lo) hQ.le (by rw [s]; omega)).trans ?_
      rw [bits]; unfold guesses; gcongr
    rw [s, hQ] at below
    rw [s]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, lt_of_lt_of_le (by norm_num) below, above.trans_lt (by norm_num [guesses, strings])⟩
  · rw [card_slot]
    calc 2 ^ 40 < 2 * 913125 ^ 2 * 1 := by norm_num
      _ ≤ _ := by gcongr; exact cap

end KeyMoves.Bytes.Witness
