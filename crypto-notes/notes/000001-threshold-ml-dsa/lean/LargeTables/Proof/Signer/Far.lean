import LargeTables.Statement.Numbers
import MoulinTables.Proof.Table.Tails

/-! # The far end -/
noncomputable section
namespace LargeTables.Signer
open Common Common.Gauss Finset Real Classical MoulinTables MoulinTables.Moment
open MoulinCores (bits exp_le_bits bits_natCast)

theorem circle_eq : Row.three.circle = 2 ^ 17 / (8 / 3 * (516 * 8380417 / 2 ^ 17)) := by
  norm_num [Row.circle, Row.n, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, q]
theorem widest_small : widest ≤ Row.three.circle / 128 + 1 / 2 ^ 28 := by
  have L0 : 0 < Row.three.circle := by rw [circle_eq]; norm_num
  have L1 : Row.three.circle ≤ 1.5 := by rw [circle_eq]; norm_num
  have b : bits 30 = 1 / 2 ^ 30 := by simpa using bits_natCast 30
  have lv := level_mem .three
  have p : 0 ≤ 2 ^ 64 * (Row.three.level + bits 30) / Row.three.circle := by
    have : 0 ≤ Row.three.level := le_trans (by norm_num) lv.1
    rw [b]; positivity
  have c := (Nat.ceil_lt_add_one p).le
  have m : Row.three.circle * lead ≤ 2 ^ 64 * (Row.three.level + bits 30) + Row.three.circle := by
    have := mul_le_mul_of_nonneg_left c L0.le
    rwa [mul_add Row.three.circle, mul_one, mul_div_cancel₀ _ L0.ne'] at this
  have : margin ≤ 1 / 2 ^ 29 := by
    rw [margin, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    rw [b] at m; norm_num at m ⊢; linarith
  rw [widest]; norm_num at this ⊢; linarith

theorem farEnd : FarEnd := by
  intro ν h
  have m := table_mgf (r := .three) h (s := -261) (by norm_num)
  have c := chernoff Row.three.table (fun x => -logRatio .three ν x) (T := Row.three.farEnd widest) (l := 261) (by norm_num)
    (by simpa only [mul_neg, neg_mul] using m)
  rw [← mean_ind]
  refine (mean_ind_mono _ fun x _ hx => by linarith).trans (c.trans (ENNReal.ofReal_le_ofReal (exp_le_bits (by norm_num) ?_)))
  have lv := level_mem .three
  have w := widest_small
  norm_num [spread, Row.farEnd, Row.top, Row.circle, Row.cells, Row.k₀, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n, bits_fourteen] at lv w ⊢
  linarith [lv.2]

end LargeTables.Signer
