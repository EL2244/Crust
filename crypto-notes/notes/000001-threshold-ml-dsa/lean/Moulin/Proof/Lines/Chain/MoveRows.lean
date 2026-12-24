import Moulin.Proof.Gauss.Core.Renyi
import Moulin.Proof.Lines.Chain.MoveNum
import Moulin.Proof.Lines.Chain.MoveSub
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Move
open Classical Finset Function Shared.Games Common Moulin.Proof.Lines.Box Shared.Gauss.Core
open scoped ENNReal

def norm2 (s1 : Vec 5 ℤ) : ℝ := ∑ i, (s1 i : ℝ) ^ 2
def rows (w : Weights) (s1 : Vec 5 ℤ) : ℝ := ∑ l, (weigh w s1 l : ℝ) ^ 2
def Fair (a : ℝ) (g : (z : Ora) → z.Ans) : Prop := ∀ rid s1, norm2 s1 ≤ 250040 →
  avg (unif Omega) (fun ω => xp (lam a * rows (g (.tie rid ω)) s1)) ≤ .ofReal (Psi a ^ 21 + 1 / 2 ^ 100)
theorem avg_unif {β : Type} [Fintype β] [Nonempty β] {h : β → ℝ} (h0 : ∀ b, 0 ≤ h b) :
    avg (unif β) (fun b => .ofReal (h b)) = .ofReal ((∑ b, h b) / Fintype.card β) := by
  unfold avg
  rw [tsum_fintype, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_sum_of_nonneg fun b _ => h0 b, ENNReal.ofReal_natCast, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun b _ => by rw [PMF.uniformOfFintype_apply, mul_comm]
variable {a : ℝ}
theorem norm2_nonneg (s1 : Vec 5 ℤ) : 0 ≤ norm2 s1 := sum_nonneg fun _ _ => sq_nonneg _
theorem rows_nonneg (w : Weights) (s1 : Vec 5 ℤ) : 0 ≤ rows w s1 := sum_nonneg fun _ _ => sq_nonneg _
theorem weigh_cast (w : Weights) (s1 : Vec 5 ℤ) (l : Fin 21) :
    (weigh w s1 l : ℝ) = ∑ i, (((w l i : ℕ) : ℝ) - 128) * s1 i := by
  unfold weigh; push_cast; rfl
theorem rows_le (w : Weights) {s1 : Vec 5 ℤ} (h : norm2 s1 ≤ 250040) : rows w s1 ≤ 21 * 16384 * 1280 * 250040 := by
  have one (l : Fin 21) : (weigh w s1 l : ℝ) ^ 2 ≤ 16384 * 1280 * 250040 := by
    rw [weigh_cast]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul ?_ h (norm2_nonneg s1) (by norm_num))
    refine (sum_le_card_nsmul _ _ 16384 fun i _ => ?_).trans (by rw [card_univ, Fintype.card_fin]; norm_num)
    have b0 : (0 : ℝ) ≤ ((w l i : ℕ) : ℝ) := Nat.cast_nonneg _
    have b1 : ((w l i : ℕ) : ℝ) ≤ 256 := by exact_mod_cast (w l i).2.le
    nlinarith
  refine (sum_le_card_nsmul _ _ _ fun l _ => one l).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fin]; norm_num
theorem row_sq {n : ℕ} (s : Fin n → ℤ) {l : ℝ} (hl : 0 ≤ l) (h2 : 2 * l * (5461.25 * ∑ i, (s i : ℝ) ^ 2) < 1) :
    let x := 1 - 2 * l * (5461.25 * ∑ i, (s i : ℝ) ^ 2)
    ∑ r : Fin n → Fin 256, Real.exp (l * (∑ i, (((r i : ℕ) : ℝ) - 128) * s i) ^ 2) ≤ Fintype.card (Fin n → Fin 256) *
      (x ^ (-1 / 2 : ℝ) * Real.exp (l * (-(∑ i, (s i : ℝ)) / 2) ^ 2 / x)) :=
  sq_mgf _ hl h2 fun t => by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]; exact mgf_row s t
theorem row_mean (ha : 1 < a) (hb : a ≤ 2 ^ 16) {s1 : Vec 5 ℤ} (h : norm2 s1 ≤ 250040) :
    ∑ r : Vec 5 (Fin 256), Real.exp (lam a * (∑ i, (((r i : ℕ) : ℝ) - 128) * s1 i) ^ 2) ≤
      Fintype.card (Vec 5 (Fin 256)) * Psi a := by
  have l := lam_pos ha
  have e := (ex_pos ha hb).1
  have x : ex a ≤ 1 - 2 * lam a * (5461.25 * norm2 s1) := by unfold ex; nlinarith
  have m : (-(∑ i, (s1 i : ℝ)) / 2) ^ 2 ≤ 320 * 250040 := by
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => (s1 i : ℝ))
    rw [card_univ, Fintype.card_fin] at this
    have c : ((5 * 256 : ℕ) : ℝ) = 1280 := by norm_num
    rw [c] at this
    unfold norm2 at h; nlinarith
  refine (row_sq s1 l.le (by unfold norm2 at x; linarith)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos (by linarith) x (by norm_num)) (Real.exp_le_exp.2 ?_)
    (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _)
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left m l.le) (by linarith) x
theorem mean_prod {k : ℕ} {β : Type} [Fintype β] [Nonempty β] {f : β → ℝ} {c : ℝ} (f0 : ∀ b, 0 ≤ f b)
    (h : ∑ b, f b ≤ Fintype.card β * c) : (∑ w : Fin k → β, ∏ l, f (w l)) / Fintype.card (Fin k → β) ≤ c ^ k := by
  rw [← Fintype.prod_sum fun (_ : Fin k) (b : β) => f b, prod_const, card_univ, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, ← div_pow]
  have p : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  exact pow_le_pow_left₀ (div_nonneg (sum_nonneg fun b _ => f0 b) p.le) ((div_le_iff₀' p).2 h) k
theorem rows_mean (ha : 1 < a) (hb : a ≤ 2 ^ 16) {s1 : Vec 5 ℤ} (h : norm2 s1 ≤ 250040) :
    (∑ w : Weights, Real.exp (lam a * rows w s1)) / Fintype.card Weights ≤ Psi a ^ 21 := by
  simp only [rows, weigh_cast, mul_sum (a := lam a), Real.exp_sum]
  exact mean_prod (f := fun r : Vec 5 (Fin 256) => Real.exp (lam a * (∑ i, (((r i : ℕ) : ℝ) - 128) * s1 i) ^ 2))
    (fun _ => (Real.exp_pos _).le) (row_mean ha hb h)
end Moulin.Proof.Lines.Chain.Move
