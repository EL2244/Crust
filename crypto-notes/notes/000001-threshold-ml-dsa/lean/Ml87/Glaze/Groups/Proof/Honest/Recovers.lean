import Ml87.Glaze.Groups.Proof.Key.Apart
import Ml87.Glaze.Groups.Proof.Key.Splits
import Ml87.Glaze.Groups.Statement.Controls
/-! # The stores of a signer set give the key -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Gauss Common.Subgaussian Classical Real Groups
open Finset hiding image
open scoped ENNReal

theorem centre_cast {n : ℕ} [NeZero n] {x : ℤ} (h : 2 * |x| < n) : (x : ZMod n).valMinAbs = x :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by have := neg_abs_le x; omega, by have := le_abs_self x; omega⟩
theorem far_draw {ι : Type} [Fintype ι] (v : Place → ι → ℝ) (x : ι) (k : Place) (h : 0 < v k x ∧ v k x ≤ 10 ^ 6) :
    mean (indep fun x => indep₂ (fun c => gauss √(v (.inl c) x)) fun c => gauss √(v (.inr c) x)) (fun n => ind (300000 ≤ |(cf (n x) k : ℝ)|)) ≤ 2⁻¹ ^ 1020 := by
  rw [indep_turn fun k x => gauss √(v k x), mean_map]
  simp only [cf_turn]
  have a := mean_pi_apart (fun k => pi fun x => gauss √(v k x)) k (fun y => ind (300000 ≤ |(y x : ℝ)|)) (fun _ => 1) fun _ _ => rfl
  have b := mean_pi_apart (fun x => gauss √(v k x)) x (fun y => ind (300000 ≤ |(y : ℝ)|)) (fun _ => 1) fun _ _ => rfl
  simp only [mul_one, mean_const] at a b
  refine (a.trans b).trans_le ((tail_abs (sqrt_pos.2 h.1).ne' (by norm_num)).trans ?_)
  have e : exp (-300000 ^ 2 / (2 * √(v k x) ^ 2)) ≤ exp (-1) ^ 1021 := by
    rw [← exp_nat_mul, sq_sqrt h.1.le]
    exact exp_le_exp.2 (by rw [div_le_iff₀ (by linarith)]; push_cast; linarith)
  have f := pow_le_pow_left₀ (exp_pos _).le (exp_neg_one_lt_d9.le.trans (show _ ≤ (2⁻¹ : ℝ) by norm_num)) 1021
  refine (ENNReal.ofReal_le_ofReal (show _ ≤ (2⁻¹ : ℝ) ^ 1020 from (mul_le_mul_of_nonneg_left (e.trans f) zero_le_two).trans_eq (by rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]))).trans_eq ?_
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
theorem recovers : Recovers := by
  intro ρ row
  have c := keys_class row
  refine ⟨fun S big d hd small a => ?_, ?_⟩
  · have one : (fun c => (((ρ.D : ZMod 1048573)⁻¹ • ∑ i ∈ S, modp ((d.heldBy i).share S i).1) c).valMinAbs) = d.secret.1 := funext fun k => by
      simp only [share_held]
      rw [shares_sum d c big hd, ← Nat.cast_smul_eq_nsmul (ZMod 1048573), smul_smul, mul_comm (_ : ZMod _), ZMod.coe_mul_inv_eq_one _ (scale_prime c), one_smul]
      exact centre_cast (small.1 k)
    rw [recovered, one]
    exact Prod.ext rfl (funext fun k => by rw [image, add_sub_cancel_left]; exact centre_cast (small.2 k))
  · have ⟨m, N⟩ : 4 ≤ ρ.m ∧ ρ.N ≤ 25 := (by decide +kernel : ∀ ρ ∈ keys, 4 ≤ ρ.m ∧ ρ.N ≤ 25) ρ row
    have m9 := c.sizes.2.2.2.2.2
    have own (k : Place) : (0 : ℝ) < ρ.steps 1 (wd ρ k) ∧ (ρ.steps 1 (wd ρ k) : ℝ) ≤ 10 ^ 6 := by
      have := (by decide +kernel : ∀ ρ ∈ keys, ∀ w ∈ [ρ.width.1, ρ.width.2], 0 < ρ.steps 1 w ∧ ρ.steps 1 w ≤ 10 ^ 6) ρ row (wd ρ k) (by cases k <;> simp [wd])
      exact_mod_cast this
    have noise : (0 : ℝ) < 8192 * ρ.m ^ 2 ∧ (8192 * ρ.m ^ 2 : ℝ) ≤ 10 ^ 6 := ⟨by positivity, by exact_mod_cast (by nlinarith : 8192 * ρ.m ^ 2 ≤ 10 ^ 6)⟩
    rw [← mean_ind, mean_deal]
    calc _ ≤ mean (indep fun x : Copy ρ => gauss₂ √(ρ.steps #x.set ρ.width.1) √(ρ.steps #x.set ρ.width.2)) fun n => mean (indep fun _ : Party ρ => gauss₂ √(8192 * ρ.m ^ 2) √(8192 * ρ.m ^ 2)) fun ψ =>
          ∑ y : Party ρ × Place, (ind (300000 ≤ |(cf (n (.own y.1)) y.2 : ℝ)|) + ind (300000 ≤ |(cf (ψ y.1) y.2 : ℝ)|)) := by
          refine mean_mono _ fun n _ => mean_mono _ fun ψ _ => mean_le _ fun f _ => le_trans (ind_mono fun h => ?_)
            ((ind_exists_mem_le univ fun y : Party ρ × Place => 300000 ≤ |(cf (n (.own y.1)) y.2 : ℝ)| ∨ 300000 ≤ |(cf (ψ y.1) y.2 : ℝ)|).trans (sum_le_sum fun _ _ => ind_or_le ..))
          by_contra no
          have each (k : Place) : |cf (made n ψ f).secret k| ≤ 25 * 5000 := by
            rw [Deal.secret, cf_sum]
            refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ 5000 fun i _ => ?_).trans (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; omega))
            obtain ⟨a, b⟩ := not_or.1 fun o => no ⟨(i, k), mem_univ _, o⟩
            have a : |cf (n (.own i)) k| < 300000 := by exact_mod_cast not_le.1 a
            have b : |cf (ψ i) k| < 300000 := by exact_mod_cast not_le.1 b
            rw [Deal.part, cf_divided, cf_add]
            change |(cf (n (.own i)) k + cf (ψ i) k + 16 * ρ.m) / (32 * ρ.m)| ≤ _
            have M : (0 : ℤ) < 32 * ρ.m := by omega
            rw [abs_lt] at a b
            exact abs_le.2 ⟨Int.le_ediv_of_mul_le M (by omega), Int.ediv_le_of_le_mul M (by omega)⟩
          exact h ⟨fun k => by have := each (.inl k); change |_| ≤ _ at this; simp only [cf, Sum.elim_inl] at this; omega,
            fun k => by have := each (.inr k); simp only [cf, Sum.elim_inr] at this; unfold q; omega⟩
      _ ≤ ∑ _ : Party ρ × Place, (2⁻¹ ^ 1020 + 2⁻¹ ^ 1020) := by
          simp only [mean_sum, mean_add, mean_const]
          exact sum_le_sum fun y _ => add_le_add (far_draw (fun k (x : Copy ρ) => ρ.steps #x.set (wd ρ k)) (.own y.1) y.2 (own y.2)) (far_draw (fun _ (_ : Party ρ) => 8192 * ρ.m ^ 2) y.1 y.2 noise)
      _ ≤ _ := by
          rw [sum_const, card_univ, ← two_mul, nsmul_eq_mul, ← mul_assoc, show 1020 = 20 + 1000 from rfl, pow_add, ← mul_assoc]
          refine mul_le_of_le_one_left' ?_
          rw [← ENNReal.inv_pow, ← div_eq_mul_inv]
          refine ENNReal.div_le_of_le_mul ?_
          simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, one_mul]
          exact_mod_cast (by omega : ρ.N * (7 * 256 + 8 * 256) * 2 ≤ 2 ^ 20)

end Glaze.Game.Joined.Run
