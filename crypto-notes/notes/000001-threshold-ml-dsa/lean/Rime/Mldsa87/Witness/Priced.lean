import Rime.Mldsa87.Proof.Bound.Num
import Rime.Mldsa87.Proof.Commitments.RowA
import Rime.Mldsa87.Witness.PricedStatement
import Rime.Proof.Bound.SmallGain
set_option exponentiation.threshold 600
namespace Rime.Mldsa87.Priced
open Common Rime.Lemmas.OneRound Rime.Bound
theorem challenge_count : (2 ^ 257 : ℝ) ≤ Nat.choose 256 60 * 2 ^ 60 ∧ (Nat.choose 256 60 * 2 ^ 60 : ℝ) ≤ 2 ^ 258 := by
  have : 2 ^ 257 ≤ Nat.choose 256 60 * 2 ^ 60 ∧ Nat.choose 256 60 * 2 ^ 60 ≤ 2 ^ 258 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
theorem searched : Searched := by
  obtain ⟨lo, hi⟩ := challenge_count
  have p : (0 : ℝ) < Nat.choose 256 60 * 2 ^ 60 := lt_of_lt_of_le (by norm_num) lo
  refine ⟨fun q d h N n w hn => ?_, lt_of_eq_of_lt (by norm_num) (search_corner_lt _ (by norm_num)),
    lt_of_le_of_lt ?_ (search_corner_lt _ (one_div_pos.2 p))⟩
  · have ⟨w3, w4⟩ : d * q ≤ 2 ^ 150 ∧ h ≤ 2 ^ 90 := w.elim (fun w => ⟨w.2.2.1, w.2.2.2.1⟩) fun w => ⟨w.2.2.1, w.2.2.2.1⟩
    refine ⟨(search_price_le w3 (by omega) hn (by norm_num)).trans (by norm_num),
      (search_price_le w3 (by omega) hn (div_nonneg (by norm_num) p.le)).trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by norm_num) lo) (by norm_num)).trans (by norm_num)
  · exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le p hi) (by norm_num))
theorem wider_passes : ∀ e ∈ Num.table, (wider e).Passes ∧
    7000000 ≤ e.row.V ∧ e.row.lam < 2 ^ 19 ∧ e.row.K ≤ 256 ∧ e.row.m ≤ 256 := by decide +kernel
theorem wider_fits : Wider := fun e h => by
  obtain ⟨a, b⟩ := Num.Listed.of (P := fun e => (wider e).Passes ∧
    7000000 ≤ e.row.V ∧ e.row.lam < 2 ^ 19 ∧ e.row.K ≤ 256 ∧ e.row.m ≤ 256) wider_passes (fun _ _ h => h) e h
  obtain ⟨-, -, -, -, -, -, -, -, b₁, b₂⟩ := a.holds
  exact Tok.given e.row _ _ b₁ b₂ b
/-- The claims of Rime.Mldsa87.Witness.PricedStatement. -/
theorem room : Searched ∧ Wider := ⟨searched, wider_fits⟩
end Rime.Mldsa87.Priced
