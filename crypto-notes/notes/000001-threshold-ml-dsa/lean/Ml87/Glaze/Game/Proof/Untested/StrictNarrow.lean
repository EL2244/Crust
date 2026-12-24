import Ml87.Glaze.Game.Proof.Untested.StrictPlan
import Ml87.Glaze.Game.Proof.Untested.Narrow
-- A copy of `Glaze.Game.Proof.Untested.StrictNarrow` at the constants of ML-DSA-87.
/-! # Picks that are kept with a fixed chance have energy at each root -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.KeyOnly Function Classical JointTest Glaze.Game.Run Real Narrow
open Finset hiding image
open scoped ENNReal
namespace StrictNarrow
variable {Γ : Setting} {ν : (z : Bytes ⊕ Ora Γ) → PMF (Hashes Γ z)} (sz : ℕ) (a : ℝ≥0∞) (k : Public) (mu : Bytes)

/-- One steering, whose pick is kept with the chance `a`. -/
def thin : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) (Option Pick) :=
  once sz k mu >>= fun p => sample (biased a) >>= fun b => pure (if b then p else none)
theorem thin_calls : (thin (Γ := Γ) sz a k mu).Calls (fun _ => true) 128 :=
  Prog.Calls.bind_le (Prog.Calls.sample_bind fun x => steerAt_calls sz k mu x)
    (fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ 0) (le_refl (128 + 0))
theorem thin_moment {a : ℝ≥0∞} (hi : a ≤ 1) (j : Fin 256) (hν : ∀ y, ν (.inl y) = Common.unif Out)
    {T : Tab (Hashes Γ)} (hT : Tab.size T ≤ (2 ^ 72 : ℕ)) :
    mean (lawWith (ro ν) (thin sz a k mu) T) (fun r => .ofReal (exp (-(gain j r.1 / 3600)))) ≤
      .ofReal (exp (-(a.toReal * steers / 1960) + 2⁻¹ ^ 280)) := by
  have e : mean (lawWith (ro ν) (thin sz a k mu) T) (fun r => .ofReal (exp (-(gain j r.1 / 3600)))) =
      a * mean (lawWith (ro ν) (once sz k mu) T) (fun r => .ofReal (exp (-(gain j r.1 / 3600)))) + (1 - a) := by
    rw [thin, mean_lawWith_seq, ← mean_mul, ← mean_add_const]
    refine congrArg _ (funext fun r => ?_)
    rw [mean_lawWith_sample_seq, mean_biased, min_eq_left hi]
    simp [lawWith, gain]
  lift a to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top hi
  have a1 : (a : ℝ) ≤ 1 := by exact_mod_cast hi
  rw [e, ENNReal.coe_toReal]
  refine (add_le_add (mul_le_mul_right (once_moment sz k mu j hν hT le_rfl) _) le_rfl).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ a.coe_nonneg, ← ENNReal.ofReal_mul a.coe_nonneg,
    ← ENNReal.ofReal_add (by positivity) (by linarith), exp_add, exp_add]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨x0, x1⟩ := steers_mem
  have t : 1 ≤ exp (2⁻¹ ^ 280) := one_le_exp (by positivity)
  have u : exp (-(steers / 1920)) ≤ 1 - steers / 1960 := by
    have b := add_one_le_exp (steers / 1920)
    have c : exp (-(steers / 1920)) * exp (steers / 1920) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have d := exp_pos (-(steers / 1920))
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left b d.le, mul_nonneg x0 (sub_nonneg.2 x1)]
  have v := add_one_le_exp (-(a * steers / 1960))
  have w : (a : ℝ) * exp (-(steers / 1920)) + (1 - a) ≤ exp (-(a * steers / 1960)) := by
    nlinarith [mul_le_mul_of_nonneg_left u a.coe_nonneg]
  generalize exp (2⁻¹ ^ 280) = s at t
  nlinarith [mul_le_mul_of_nonneg_right w (zero_le_one.trans t), mul_le_mul_of_nonneg_left t (sub_nonneg.2 a1)]
theorem figure {n : ℕ} {b : ℝ} (few : n ≤ 2 ^ 64) (many : 2 ^ 40 ≤ n * b * steers) :
    256 * (exp (2 ^ 40 / 3600) * exp (-(b * steers / 1960) + 2⁻¹ ^ 280) ^ n) ≤ 2⁻¹ ^ 100 := by
  have a : (n : ℝ) * 2⁻¹ ^ 280 ≤ 1 := by
    have b : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast few
    exact (mul_le_mul b (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 64 ≤ 280 by norm_num)) (by positivity)
      (by positivity)).trans (by norm_num)
  have c : exp (-108 : ℝ) ≤ 2⁻¹ ^ 108 := by
    rw [show (-108 : ℝ) = (108 : ℕ) * (-1) by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (exp_neg_one_lt_d9.le.trans (by norm_num)) _
  rw [← exp_nat_mul, ← exp_add]
  refine (mul_le_mul_of_nonneg_left ((exp_le_exp.2 ?_).trans c) (by norm_num)).trans (by norm_num)
  rw [mul_add]
  generalize (n : ℝ) * 2⁻¹ ^ 280 = t at a
  linarith
end StrictNarrow
open StrictNarrow

theorem rarelyNarrowAt : RarelyNarrowAt := by
  intro Γ sz a k M n hi few many
  obtain ⟨ν, e, hν⟩ : ∃ ν : (z : Bytes ⊕ Ora Γ) → PMF (Hashes Γ z), (world Γ).env = .random ν ∧ ∀ y, ν (.inl y) = Common.unif Out :=
    ⟨_, rfl, fun _ => rfl⟩
  let rest (mu : Bytes) : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Prop := each n (fun _ => thin sz a k mu) >>= fun p =>
    pure ¬ ∀ j, 2 ^ 40 ≤ ∑ b, gain j (p b)
  let first : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Bytes := digest (fun y => call (R := Hashes Γ) (.inl y)) k.pk M
  have calls : first.Calls (fun _ => true) (2 * 1) := Prog.Calls.digest (fun _ => Prog.Calls.call_one _) ..
  rw [e]
  change (Env.random ν).law (first >>= rest) True ≤ _
  rw [Env.law_true]
  refine mean_le _ fun T₀ h₀ => ?_
  cases (PMF.mem_support_pure_iff ..).1 h₀
  change mean (lawWith (ro ν) (first >>= rest) fun _ => none) (fun r : Prop × Tab (Hashes Γ) => ind r.1) ≤ _
  rw [mean_lawWith_seq]
  refine mean_le _ fun r hr => ?_
  have size : Tab.size r.2 + (n * 128 : ℕ) ≤ (2 ^ 72 : ℕ) := by
    have := ro_table_grows ν calls.law (fun _ => rfl) _ r hr
    rw [show Tab.size (V := Hashes Γ) (fun _ => none) = 0 by simp [Tab.size, Tab.dom], zero_add] at this
    refine (add_le_add_left this _).trans ?_
    rw [← Nat.cast_add, Nat.cast_le]; omega
  simp only [rest, mean_lawWith_seq, mean_lawWith_pure]
  refine (mean_mono _ (g' := fun p => ∑ j, .ofReal (exp (2 ^ 40 / 3600)) * ∏ b, .ofReal (exp (-(gain j (p.1 b) / 3600)))) fun p _ => ?_).trans ?_
  · by_cases h : ∀ j, 2 ^ 40 ≤ ∑ b, gain j (p.1 b)
    · exact (ind_neg (not_not.2 h)).trans_le zero_le
    obtain ⟨j, h⟩ := not_forall.1 h
    refine (ind_le_one _).trans <| le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ j))
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add,
      ENNReal.one_le_ofReal, sum_neg_distrib, ← sum_div]
    exact one_le_exp (by linarith [not_le.1 h])
  rw [mean_sum]
  refine (sum_le_card_nsmul _ _ _ fun j _ => (mean_mul ..).trans_le (mul_le_mul_right (mean_prod ν (thin_calls sz a k r.1)
    (G := fun o => .ofReal (exp (-(gain j o / 3600)))) (fun T hT => thin_moment sz k r.1 hi j hν hT) n r.2 size) _)).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal (by exact_mod_cast StrictNarrow.figure few many)).trans_eq ?_
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

end Glaze.Game.Untested.Proof
