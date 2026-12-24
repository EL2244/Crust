import LowerBounds.Votes.Proof.Cert.Hops
/-! The arithmetic of the bound. -/

namespace LowerBounds.Votes.Cert
open Real

noncomputable section

theorem choose_le_epow (n k : ℕ) (hk : 0 < k) : (n.choose k : ℝ) ≤ (exp 1 * n / k) ^ k := by
  have h1 := Nat.choose_le_pow_div (α := ℝ) k n
  have h2 : (k : ℝ) ^ k / k.factorial ≤ exp k := Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have he : exp (k : ℝ) = exp 1 ^ k := by rw [← Real.exp_nat_mul]; ring_nf
  calc (n.choose k : ℝ) ≤ (n:ℝ) ^ k / k.factorial := h1
    _ = ((n:ℝ) / k) ^ k * ((k:ℝ) ^ k / k.factorial) := by
        rw [div_pow]; field_simp
    _ ≤ ((n:ℝ) / k) ^ k * exp k := by gcongr
    _ = (exp 1 * n / k) ^ k := by rw [he, ← mul_pow]; ring

theorem neg_log_one_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 128) : -log (1 - x) ≤ 0.02 * log 2 := by
  have hpos : 0 < 1 - x := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  rw [Real.log_inv] at hl
  have : (1 - x)⁻¹ - 1 ≤ 1 / 127 := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_div_iff₀ hpos (by norm_num)]; nlinarith
  have h2 := Real.log_two_gt_d9
  nlinarith

variable {Ω Party S X Pub O Y : Type} [Fintype Ω] [Fintype X] [Fintype O] [Fintype Y] {m : ℕ}
  {W : World Ω Party S X Pub m} {s QV QE : ℕ}

theorem compose (Sc : Scheme W O Y s QV QE) (lam g : ℕ) (hm : 1 ≤ m) (hQ : m * QV * 2 ^ 10 ≤ 2 ^ lam)
    (hA : HopA (W := W) (8 * m / 2 ^ lam) g) (hB : HopB Sc (8 * m / 2 ^ lam) g)
    (hC : HopC Sc (8 * m / 2 ^ lam) g) :
    ((g : ℝ) + 1) * (lam - logb 2 (8 * m) - logb 2 (exp 1 * QV / (g + 1)) - 0.02) - 3 ≤ s := by
  set θ : ℝ := 8 * m / 2 ^ lam with hθ
  set r : ℕ := g + 1 with hr
  have hr0 : (0:ℝ) < r := by positivity
  have h2l : (0:ℝ) < 2 ^ lam := by positivity
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hθpos : 0 < θ := by rw [hθ]; positivity
  have hQR : (m:ℝ) * QV * 2 ^ 10 ≤ 2 ^ lam := by exact_mod_cast hQ
  have hx0 : 0 ≤ (QV:ℝ) * θ := by positivity
  have hx1 : (QV:ℝ) * θ ≤ 1 / 128 := by
    rw [hθ, mul_div_assoc', div_le_iff₀ h2l]; nlinarith
  have hx1' : 0 < 1 - (QV:ℝ) * θ := by linarith
  set θ' := θ / (1 - QV * θ) with hθ'
  have hθ'pos : 0 < θ' := div_pos hθpos hx1'
  have hδ : (1 / 8 : ℝ) < 1 - W.delta θ g := by unfold HopA at hA; linarith
  have h2s : (0:ℝ) < 2 ^ s := by positivity
  have hch := choose_le_epow QV r (by omega)
  have hkey : (1 / 8) / (2:ℝ) ^ s < (exp 1 * QV * θ' / r) ^ r := by
    calc (1 / 8) / (2:ℝ) ^ s < (1 - W.delta θ g) / 2 ^ s := by gcongr
      _ ≤ PL Sc θ r := hC
      _ ≤ (QV.choose r : ℝ) * θ' ^ r := hB
      _ ≤ (exp 1 * QV / r) ^ r * θ' ^ r := by gcongr
      _ = (exp 1 * QV * θ' / r) ^ r := by rw [← mul_pow]; ring
  have hbpos : 0 < exp 1 * QV * θ' / r := by
    by_contra hb
    push_neg at hb
    have : (exp 1 * QV * θ' / r) ^ r ≤ 0 := by
      have hb0 : exp 1 * QV * θ' / r = 0 := le_antisymm hb (by positivity)
      rw [hb0, zero_pow (by omega)]
    linarith [show (0:ℝ) < (1 / 8) / 2 ^ s by positivity]
  have hQVpos : (0:ℝ) < QV := by
    rcases Nat.eq_zero_or_pos QV with h | h
    · simp [h] at hbpos
    · exact_mod_cast h
  have hlog := Real.log_lt_log (by positivity) hkey
  rw [Real.log_pow, Real.log_div (by norm_num) h2s.ne', Real.log_pow] at hlog
  have e1 : log (exp 1 * QV * θ' / r) = log (exp 1 * QV / r) + log (8 * m) - lam * log 2 - log (1 - QV * θ) := by
    rw [show exp 1 * QV * θ' / r = (exp 1 * QV / r) * ((8 * m) / 2 ^ lam) / (1 - QV * θ) by rw [hθ', hθ]; ring]
    rw [Real.log_div (by positivity) hx1'.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) h2l.ne', Real.log_pow]
    ring
  rw [e1] at hlog
  have hnl := neg_log_one_sub_le hx0 hx1
  have hl2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hlog8 : log (1 / 8) = -(3 * log 2) := by
    rw [show (1:ℝ) / 8 = (2 ^ 3)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [hlog8] at hlog
  unfold logb
  have hr' : ((g:ℝ) + 1) = (r:ℝ) := by rw [hr]; push_cast; ring
  rw [hr', mul_sub, mul_sub, mul_sub, ← mul_div_assoc, ← mul_div_assoc]
  rw [show ((exp 1 * QV / r : ℝ)) = exp 1 * QV / r from rfl]
  have key : (r:ℝ) * log (8 * m) + r * log (exp 1 * QV / r) ≥ (r * lam - r * 0.02 - 3 - s) * log 2 := by
    nlinarith
  rw [ge_iff_le, ← sub_nonneg] at key
  rw [← sub_nonneg]
  have : (s:ℝ) - ((r:ℝ) * lam - r * log (8 * m) / log 2 - r * log (exp 1 * QV / r) / log 2 - r * 0.02 - 3)
      = ((r:ℝ) * log (8 * m) + r * log (exp 1 * QV / r) - (r * lam - r * 0.02 - 3 - s) * log 2) / log 2 := by
    field_simp; ring
  rw [this]; positivity

end
end LowerBounds.Votes.Cert
