import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function Finset
variable {n : ℕ}

def side (s : ℝ) (b : Bool) : ℝ := if b then s else 1 - s
def sign (b : Bool) : ℝ := if b then 1 else -1
def coins (s : ℝ) (κ : Fin n → Bool) : ℝ := ∏ θ, if κ θ then s else 1 - s
def mean (f : (Fin n → Bool) → ℝ) (s : ℝ) : ℝ := ∑ κ, coins s κ * f κ

theorem coins_nonneg {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (κ : Fin n → Bool) : 0 ≤ coins s κ :=
  prod_nonneg fun θ _ => by split_ifs <;> linarith
theorem sum_coins (s : ℝ) : ∑ κ : Fin n → Bool, coins s κ = 1 := by
  have h := Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then s else 1 - s)
  unfold coins
  rw [← h]
  simp
theorem continuous_coins (κ : Fin n → Bool) : Continuous fun s => coins s κ := by
  unfold coins
  refine continuous_finsetProd _ fun θ _ => ?_
  cases κ θ <;> simp <;> fun_prop
theorem continuous_mean (f : (Fin n → Bool) → ℝ) : Continuous (mean f) :=
  continuous_finsetSum _ fun κ _ => (continuous_coins κ).mul continuous_const
theorem mean_zero (f : (Fin n → Bool) → ℝ) : mean f 0 = f fun _ => false := by
  unfold mean
  rw [sum_eq_single fun _ => false]
  · simp [coins]
  · intro κ _ hκ
    obtain ⟨θ, hθ⟩ := Function.ne_iff.1 hκ
    have : coins 0 κ = 0 := prod_eq_zero (mem_univ θ) (by simp_all)
    rw [this, zero_mul]
  · simp
theorem mean_one (f : (Fin n → Bool) → ℝ) : mean f 1 = f fun _ => true := by
  unfold mean
  rw [sum_eq_single fun _ => true]
  · simp [coins]
  · intro κ _ hκ
    obtain ⟨θ, hθ⟩ := Function.ne_iff.1 hκ
    have : coins 1 κ = 0 := prod_eq_zero (mem_univ θ) (by simp_all)
    rw [this, zero_mul]
  · simp

theorem sum_halves (θ : Fin n) (φ : (Fin n → Bool) → ℝ) :
    2 * ∑ κ, φ κ = ∑ κ, (φ (update κ θ true) + φ (update κ θ false)) := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    Function.Involutive.toPerm (fun κ => update κ θ (!κ θ)) fun κ => by simp
  have h : ∑ κ, φ κ = ∑ κ, φ (update κ θ (!κ θ)) := (e.sum_comp φ).symm
  rw [two_mul]
  nth_rewrite 2 [h]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun κ _ => ?_
  cases hκ : κ θ
  · have : update κ θ false = κ := by rw [← hκ]; exact update_eq_self θ κ
    simp [this, add_comm]
  · have : update κ θ true = κ := by rw [← hκ]; exact update_eq_self θ κ
    simp [this]

def rest (s : ℝ) (θ : Fin n) (κ : Fin n → Bool) : ℝ := ∏ j ∈ univ.erase θ, side s (κ j)
theorem rest_update (s : ℝ) (θ : Fin n) (κ : Fin n → Bool) (b : Bool) : rest s θ (update κ θ b) = rest s θ κ :=
  prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
theorem coins_eq (s : ℝ) (θ : Fin n) (κ : Fin n → Bool) : coins s κ = side s (κ θ) * rest s θ κ :=
  (mul_prod_erase univ (fun j => side s (κ j)) (mem_univ θ)).symm

theorem sum_coins_free (s : ℝ) (θ : Fin n) (g : (Fin n → Bool) → ℝ) (hg : ∀ κ b, g (update κ θ b) = g κ) :
    2 * ∑ κ, coins s κ * g κ = ∑ κ, rest s θ κ * g κ := by
  rw [sum_halves θ]
  refine sum_congr rfl fun κ _ => ?_
  simp only [coins_eq s θ, rest_update, update_self, hg, side, if_true, Bool.false_eq_true, if_false]
  ring
theorem mean_split (f : (Fin n → Bool) → ℝ) (s : ℝ) (θ : Fin n) :
    mean f s = ∑ κ, coins s κ * (s * f (update κ θ true) + (1 - s) * f (update κ θ false)) := by
  have h1 := sum_coins_free s θ (fun κ => s * f (update κ θ true) + (1 - s) * f (update κ θ false))
    fun κ b => by simp
  have h2 : 2 * mean f s = ∑ κ, rest s θ κ * (s * f (update κ θ true) + (1 - s) * f (update κ θ false)) := by
    unfold mean
    rw [sum_halves θ]
    refine sum_congr rfl fun κ _ => ?_
    simp only [coins_eq s θ, rest_update, update_self, side, if_true, Bool.false_eq_true, if_false]
    ring
  linarith

theorem hasDerivAt_side (s : ℝ) (b : Bool) : HasDerivAt (fun s => side s b) (sign b) s := by
  cases b
  · simpa [side, sign] using (hasDerivAt_id s).const_sub 1
  · simpa [side, sign] using hasDerivAt_id' s
theorem hasDerivAt_mean (f : (Fin n → Bool) → ℝ) (s : ℝ) :
    HasDerivAt (mean f) (∑ κ, coins s κ * ∑ θ, (f (update κ θ true) - f (update κ θ false))) s := by
  have h : ∀ κ : Fin n → Bool, HasDerivAt (fun s => coins s κ * f κ) ((∑ θ, rest s θ κ * sign (κ θ)) * f κ) s :=
    fun κ => by
      have := HasDerivAt.fun_finsetProd (u := univ) (f := fun θ s => side s (κ θ)) (f' := fun θ => sign (κ θ))
        (x := s) fun θ _ => hasDerivAt_side s (κ θ)
      simpa [smul_eq_mul, rest, coins, side] using this.mul_const (f κ)
  refine (HasDerivAt.fun_sum fun κ _ => h κ).congr_deriv ?_
  simp only [sum_mul, mul_sum]
  rw [sum_comm, sum_comm (f := fun κ θ => coins s κ * (f (update κ θ true) - f (update κ θ false)))]
  refine sum_congr rfl fun θ _ => ?_
  have h1 := sum_coins_free s θ (fun κ => f (update κ θ true) - f (update κ θ false)) fun κ b => by simp
  have h2 := sum_halves θ fun κ => rest s θ κ * sign (κ θ) * f κ
  have h3 : ∑ κ, (rest s θ (update κ θ true) * sign (update κ θ true θ) * f (update κ θ true) +
      rest s θ (update κ θ false) * sign (update κ θ false θ) * f (update κ θ false)) =
      ∑ κ, rest s θ κ * (f (update κ θ true) - f (update κ θ false)) :=
    sum_congr rfl fun κ _ => by
      simp only [rest_update, update_self, sign, if_true, Bool.false_eq_true, if_false]
      ring
  linarith
end Rime.Lemmas.OneRound.Tok
