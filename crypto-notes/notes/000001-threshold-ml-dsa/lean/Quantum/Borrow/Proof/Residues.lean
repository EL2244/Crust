import Quantum.Borrow.Statement
/-! # Residues of a uniform number -/
noncomputable section
namespace Quantum.Borrow
open Classical Common Finset

set_option exponentiation.threshold 300 in
theorem residues : Residues := by
  refine ⟨fun N M _ _ v => ?_, by norm_num⟩
  have N0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have M0 : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have mass : (((fun x : Fin N => Fin.ofNat M x) <$> unif (Fin N)) v).toReal = (Nat.count (· ≡ v [MOD M]) N : ℝ) / N := by
    rw [PMF.monad_map_eq_map, PMF.map_apply, tsum_fintype, Nat.count_eq_card_filter_range, card_filter, Finset.sum_range]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [ENNReal.toReal_sum fun _ _ => by split <;> simp [NeZero.ne N], Nat.cast_sum, sum_div]
    refine sum_congr rfl fun n _ => ?_
    have : v = Fin.ofNat M n ↔ (n : ℕ) ≡ v [MOD M] := by
      rw [Fin.ext_iff, Fin.val_ofNat, Nat.ModEq, Nat.mod_eq_of_lt v.2, eq_comm]
    by_cases e : (n : ℕ) ≡ v [MOD M]
    · rw [if_pos (this.2 e), if_pos e]; simp
    · rw [if_neg (mt this.1 e), if_neg e]; simp
  have div : (N : ℝ) = M * (N / M : ℕ) + (N % M : ℕ) := by exact_mod_cast (Nat.div_add_mod N M).symm
  have rem : ((N % M : ℕ) : ℝ) < M := by exact_mod_cast Nat.mod_lt N (NeZero.pos M)
  have rem0 : (0 : ℝ) ≤ (N % M : ℕ) := Nat.cast_nonneg _
  rw [mass, Nat.count_modEq_card _ (NeZero.pos M), PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← one_div, div_sub_div _ _ N0.ne' M0.ne', abs_div, abs_of_pos (mul_pos N0 M0),
    div_le_iff₀ (mul_pos N0 M0), show (M : ℝ) / N * (1 / M) * (N * M) = M by field_simp, abs_le]
  split_ifs <;> push_cast <;> constructor <;> nlinarith
end Quantum.Borrow
