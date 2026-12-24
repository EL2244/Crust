import Gyre.Online.Proof.RateCount
/-! # The first failing view among many uniform ones -/
noncomputable section
namespace Gyre.Online
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable {H : Bytes → Out} {t : Vec 6 Fq} {mu : Bytes}

theorem failStep : FailStep := by
  intro H t mu n
  rw [failing, failing, firstSome, law_map, law_map, law_bind, law_bind, law_sample, PMF.bind_bind, PMF.map_bind]
  refine congrArg _ (funext fun v => ?_)
  simp only [challengeOf_fixed, pure_bind, law_pure, PMF.pure_bind]
  split_ifs
  · rfl
  · simp only [Option.elim_some, law_pure, PMF.pure_map, Option.getD_some]

/-- The chance that a uniform view passes. -/
def viewRate (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) : ℝ≥0∞ :=
  mean (unif View) fun v => ind (Passes t (cOf H mu v.1) v)

theorem ofReal_ratio (a b : ℕ) (hb : 0 < b) : ((a : ℝ≥0∞) / b) = .ofReal ((a : ℝ) / b) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hb), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

theorem viewRate_bound : viewRate H t mu ≤ .ofReal (19 / 100) := by
  let E (x : Fq) : Prop := 8 * 196 ≤ x.val ∧ x.val < q - 8 * 196
  let F (w : ZMod 16) (x : Fq) : Prop := -261683 ≤ (((x.val + w.val) / 16 : ℕ) : ℤ) - 261880 ∧
    (((x.val + w.val) / 16 : ℕ) : ℤ) - 261880 ≤ 261682
  have h1 : mean (unif (Vec 5 Fq)) (fun p => ind (∀ i, E (p i))) = ((8377281 : ℕ) / (q : ℕ)) ^ 1280 := by
    rw [unif_pi, mean_each_all _ fun _ => E]
    simp only [E, psi_rate, prod_const, card_univ, Fintype.card_fin]
  have h2 (w : Vec 6 (ZMod 16)) :
      mean (unif (Vec 6 Fq)) (fun p => ind (∀ k, F (w k) (p k))) = ((8373856 : ℕ) / (q : ℕ)) ^ 1536 := by
    rw [unif_pi, mean_each_all _ fun k => F (w k)]
    simp only [F, window_rate, prod_const, card_univ, Fintype.card_fin]
  calc viewRate H t mu ≤ mean (unif View) fun v => ind (∀ i, E (v.2.1 i)) * ind (∀ k, F (v.1 k) (v.2.2 k)) :=
        mean_mono _ fun v _ => by rw [← ind_and]; exact ind_mono fun h => ⟨h.1, h.2.1⟩
    _ = ((8377281 : ℕ) / (q : ℕ)) ^ 1280 * ((8373856 : ℕ) / (q : ℕ)) ^ 1536 := by
      rw [mean_unif_prod]
      refine (congrArg _ (funext fun w => ?_)).trans (mean_const _ _)
      rw [mean_unif_prod]
      simp only [mean_mul, h2, mean_mul_const, h1]
    _ ≤ .ofReal (19 / 100) := by
      rw [ofReal_ratio _ _ (by norm_num [q]), ofReal_ratio _ _ (by norm_num [q]), ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.cast_ofNat] using viewRate_le)

theorem failing_succ (φ : View → ℝ≥0∞) (n : ℕ) : mean (law (failing (fixedHash H) t mu (n + 1))) φ =
    mean (unif View) fun v => if Passes t (cOf H mu v.1) v then mean (law (failing (fixedHash H) t mu n)) φ else φ v := by
  rw [← failStep, mean_bind]
  refine congrArg _ (funext fun v => ?_)
  split_ifs
  · rfl
  · exact mean_pure _ _

theorem failing_near {φ : View → ℝ≥0∞} (hφ : ∀ v, φ v ≤ 1) (n : ℕ) : mean (law (failing (fixedHash H) t mu (n + 1))) φ ≤
    mean (law (failing (fixedHash H) t mu n)) φ + viewRate H t mu ^ n := by
  induction n with
  | zero => exact (mean_le_one _ hφ).trans (by rw [pow_zero]; exact le_add_self)
  | succ n ih =>
    rw [pow_succ']
    generalize viewRate H t mu ^ n = e at ih ⊢
    rw [failing_succ φ (n + 1)]
    conv_rhs => rw [failing_succ φ n, viewRate, ← mean_mul_const, ← mean_add]
    refine mean_mono _ fun v _ => ?_
    split_ifs with h
    · rw [ind_pos h, one_mul]; exact ih
    · exact le_self_add

set_option exponentiation.threshold 400 in
theorem failNear : FailNear := by
  intro H t mu φ hφ
  refine (failing_near hφ 127).trans (add_le_add le_rfl ((pow_le_pow_left' viewRate_bound 127).trans ?_))
  have e : (2⁻¹ : ℝ≥0∞) = .ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [e, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end Gyre.Online
