import Moulin.Proof.Renyi.Flat109A
import Moulin.Proof.Renyi.Flat109B
import Moulin.Proof.Renyi.Flat109C

open Matrix Finset
open scoped Kronecker

namespace Moulin.Proof.Renyi.FlatM

theorem pairs109 : ∀ a b, a < b → b < 220 → pairOK 220 (tbl109.getD a 0) (tbl109.getD b 0) = true := by
  intro a b hab hb
  have key : ∀ k < 22, pairsIn 220 tbl109 (10 * k) (10 * k + 10) = true := by
    intro k hk
    interval_cases k
    exacts [c109_0, c109_1, c109_2, c109_3, c109_4, c109_5, c109_6, c109_7, c109_8, c109_9, c109_10, c109_11, c109_12, c109_13, c109_14, c109_15, c109_16, c109_17, c109_18, c109_19, c109_20, c109_21]
  exact pairsIn_get (key (a / 10) (by omega)) (by omega) (by omega) hab hb

noncomputable def Un (n : ℕ) (f : ℕ → ℕ → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  (√(n : ℝ))⁻¹ • (Pm n f).map (Int.cast : ℤ → ℝ)

theorem flat_p2_109 : Flat (Un 220 (p2 109)) := by
  unfold Un
  rw [← pmOf_rowsOf pm_p2_109, tbl_eq]
  exact flat_of_pairs tbl_len pairs109
theorem flat_p2_5 : Flat (Un 12 (p2 5)) := flat_Pm chk_p2_5 pm_p2_5
theorem flat_syl_5 : Flat (Un 32 (syl 5)) := flat_Pm chk_syl_5 pm_syl_5

abbrev I84480 := Fin 220 × (Fin 12 × Fin 32)

def builtM : Matrix I84480 I84480 ℤ := Pm 220 (p2 109) ⊗ₖ (Pm 12 (p2 5) ⊗ₖ Pm 32 (syl 5))

noncomputable def Ubuilt : Matrix I84480 I84480 ℝ := Un 220 (p2 109) ⊗ₖ (Un 12 (p2 5) ⊗ₖ Un 32 (syl 5))

theorem flat_Ubuilt : Flat Ubuilt := flat_kron flat_p2_109 (flat_kron flat_p2_5 flat_syl_5)

theorem Ubuilt_eq (r c : I84480) : Ubuilt r c = (√(84480 : ℝ))⁻¹ * builtM r c := by
  simp only [Ubuilt, builtM, kroneckerMap_apply, Un, Pm, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul]
  push_cast
  have e : √(84480 : ℝ) = √220 * (√12 * √32) := by
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]; norm_num
  rw [e, mul_inv, mul_inv]
  ring

end Moulin.Proof.Renyi.FlatM
