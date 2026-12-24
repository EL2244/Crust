import Ml87.Glaze.Game.Proof.Untested.NarrowSteer
-- A copy of `Glaze.Game.Proof.Untested.Narrow` at the constants of ML-DSA-87.
/-! # Many picks have energy at each root -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.KeyOnly Function Classical JointTest Glaze.Game.Run Real
open Finset hiding image
open scoped ENNReal
namespace Narrow

/-- Bounds on one run multiply along a sequence of runs, while the table stays small. -/
theorem mean_prod {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V α} {m N : ℕ} (calls : p.Calls (fun _ => true) m)
    {G : α → ℝ≥0∞} {b : ℝ≥0∞} (one : ∀ T : Tab V, Tab.size T ≤ N → mean (lawWith (ro ν) p T) (fun r => G r.1) ≤ b) (n : ℕ) (T : Tab V)
    (room : Tab.size T + (n * m : ℕ) ≤ N) : mean (lawWith (ro ν) (each n fun _ => p) T) (fun r => ∏ i, G (r.1 i)) ≤ b ^ n := by
  induction n generalizing T with
  | zero => exact mean_le _ fun _ _ => by simp
  | succ n ih =>
    rw [each_succ, mean_lawWith_seq, pow_succ']
    refine le_trans (mean_mono _ (g' := fun r => G r.1 * b ^ n) fun r hr => ?_)
      ((mean_mul_const ..).trans_le (mul_le_mul_left (one T (le_self_add.trans room)) _))
    rw [mean_lawWith_seq]
    simp only [mean_lawWith_pure, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [mean_mul]
    refine mul_le_mul_right (ih r.2 (le_trans ?_ room)) _
    rw [Nat.succ_mul, Nat.cast_add, add_comm _ (m : ℕ∞), ← add_assoc]
    exact add_le_add_left (ro_table_grows ν calls.law (fun _ => rfl) T r hr) _
theorem figure {n : ℕ} (few : n ≤ 2 ^ 64) (many : 2 ^ 40 ≤ n * steers) :
    256 * (exp (2 ^ 40 / 3600) * exp (-(steers / 1920) + 2⁻¹ ^ 280) ^ n) ≤ 2⁻¹ ^ 100 := by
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
end Narrow
open Narrow

theorem rarelyNarrow : RarelyNarrow := by
  intro Γ sz k M n few many
  obtain ⟨ν, e, hν⟩ : ∃ ν : (z : Bytes ⊕ Ora Γ) → PMF (Hashes Γ z), (world Γ).env = .random ν ∧ ∀ y, ν (.inl y) = Common.unif Out :=
    ⟨_, rfl, fun _ => rfl⟩
  let rest (mu : Bytes) : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Prop := each n (fun _ => once sz k mu) >>= fun p =>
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
  have steps : (once (Γ := Γ) sz k r.1).Calls (fun _ => true) 128 := Prog.Calls.sample_bind fun x => steerAt_calls sz k r.1 x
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
  refine (sum_le_card_nsmul _ _ _ fun j _ => (mean_mul ..).trans_le (mul_le_mul_right (mean_prod ν steps
    (G := fun o => .ofReal (exp (-(gain j o / 3600)))) (fun T hT => once_moment sz k r.1 j hν hT le_rfl) n r.2 size) _)).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal (by exact_mod_cast figure few many)).trans_eq ?_
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

end Glaze.Game.Untested.Proof
