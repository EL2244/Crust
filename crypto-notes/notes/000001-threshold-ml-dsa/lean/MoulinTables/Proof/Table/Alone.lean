import MoulinTables.Statement.Alone
import MoulinTables.Proof.Table.Tails

/-! # The far end on row 3s -/
noncomputable section
namespace MoulinTables.Alone
open Common Common.Gauss Real Moment
open MoulinCores (bits exp_le_bits bits_natCast)

theorem widest_le {m : ℕ} (hm : m + 1 ≤ mostSeeds) : widest m ≤ 0.075 := by
  have m₁ : (m : ℝ) + 1 ≤ 5200300 := by exact_mod_cast hm
  have s : √((m : ℝ) + 1) ≤ 2281 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have L : 1.7129 ≤ Row.twoSmall.circle ∧ Row.twoSmall.circle ≤ 1.713 := by
    norm_num [Row.circle, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n]
  have L0 : 0 < Row.twoSmall.circle := by linarith [L.1]
  have up : lead m ≤ Row.twoSmall.level / Row.twoSmall.circle + 0.006 := by
    have c := (Int.ceil_lt_add_one (2 ^ 40 * (Row.twoSmall.level / Row.twoSmall.circle + 10.9 * √((m : ℝ) + 1) / 2 ^ 22 + 25 * (m + 2) / prime))).le
    have P : 25 * ((m : ℝ) + 2) / prime ≤ 0.000001 := by rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
    rw [lead, div_le_iff₀ (by norm_num)]
    generalize 25 * ((m : ℝ) + 2) / prime = y at c P ⊢
    linarith
  have := mul_le_mul_of_nonneg_left up L0.le
  rw [mul_add, mul_div_cancel₀ _ L0.ne'] at this
  rw [widest]; linarith [L.2]

theorem farEnd : FarEnd := by
  refine ⟨fun m hm => ?_, ?_⟩
  · have hω := widest_le hm
    refine ⟨hω.trans (by norm_num [Row.mostWide]), fun ν h => ?_⟩
    generalize widest m = ω₀ at hω ⊢
    have g := table_mgf (r := .twoSmall) h (s := -252) (by norm_num)
    have c := chernoff Row.twoSmall.table (fun x => -logRatio .twoSmall ν x) (T := Row.twoSmall.farEnd ω₀) (show (0 : ℝ) ≤ 252 by norm_num)
      (by simpa only [mul_neg, neg_mul] using g)
    rw [← mean_ind]
    refine (mean_ind_mono _ fun x _ hx => by linarith).trans (c.trans (ENNReal.ofReal_le_ofReal (exp_le_bits (by norm_num) ?_)))
    have lv := level_mem .twoSmall
    norm_num [spread, Row.farEnd, Row.top, Row.circle, Row.cells, Row.k₀, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n, bits_fourteen] at lv hω ⊢
    linarith [lv.2]
  · have a := bits_natCast 175; have b := bits_natCast 109
    push_cast at a b; rw [a, b]; norm_num

end MoulinTables.Alone
