import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.SizesRoots
import Glaze.Game.Quantum.Proof.Joined.SizesScaled
/-! # The join with the engine: the roots as functions of the counts -/
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (bound challengeReads digestReads extractions keyRoot lowGains lowered own plain plainTerm rootTerm seedRoot)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument.Numbers
export Glaze.Game.Quantum.Argument.Numbers (cast_le reads_le root_le tiny)
end Glaze.Game.At228.Quantum.Argument.Numbers
namespace Glaze.Game.At228.Quantum.Joining
export Glaze.Game.Quantum.Joining (bound_le counts_le factor_le key_low plainTerm_le poolLoss_le poolPlain_scaled poolRoot_nonneg poolRoot_scaled reads_le reads_scaled rootTerm_nonneg rootTerm_scaled root_scaled roots_sum sqrt_add_le' sqrt_five)
end Glaze.Game.At228.Quantum.Joining
set_option exponentiation.threshold 6000
noncomputable section
namespace Glaze.Game.At228.Quantum.Joining
open Common Real JointTest _root_.Quantum
open Argument.Numbers (root_le cast_le tiny)

section Argument
variable {q d h m cap : ℕ} (hq : q ≤ 2 ^ 128) (hh : h ≤ 2 ^ 96) (hm : m ≤ 2 ^ 78) (hc : cap ≤ 20 * 2 ^ 72) {S : ℝ} (hS : S = q + h + 2 ^ 89)
include hm hc hS
include hh
theorem round_scaled {ε e : ℝ} (ε0 : 0 ≤ ε) (e0 : 0 ≤ e) (he : ε ≤ e ^ 2) (e1 : ε ≤ 1 / 2 ^ 198) : √(roundLoss q d h m cap ε) ≤
    4.4432 * e * √(d * q) + 18.983 * (S * √S) / 2 ^ 256 + 12.002 * S / 2 ^ 203 + 1 / 2 ^ 49 := by
  have s := reads_scaled hm hc hS
  have S0 : 0 ≤ S := le_trans (by positivity) s
  have c : (challengeReads h m : ℝ) ≤ 2 ^ 97 := cast_le (by unfold challengeReads; omega)
  have x : (extractions m : ℝ) ≤ 2 ^ 106 := cast_le (by unfold extractions; omega)
  have a₁ : √(d * q * ε) ≤ √(d * q) * e := root_scaled (by positivity) e0 (mul_le_mul_of_nonneg_left he (by positivity))
  have a₂ : √(shifting q h m cap) ≤ (2.237 * √S + 1.4143 * 2 ^ 53) / 2 ^ 256 := root_le (by positivity) (by
    rw [shifting, div_pow, ← pow_mul]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [add_sq, mul_pow, sq_sqrt S0]
    have : 0 ≤ 2 * (2.237 * √S) * (1.4143 * 2 ^ 53) := by positivity
    linarith)
  have a₃ : √(5 * challengeReads h m * ε) ≤ 1 / 2 ^ 49 := root_le (by positivity)
    (le_trans (b := 5 * 2 ^ 97 * (1 / 2 ^ 198)) (by gcongr) (by norm_num))
  have a₄ : √2 ≤ 1.4143 := root_le (by norm_num) (by norm_num)
  have a₅ : π * √(d * q * ε) ≤ 3.1416 * (√(d * q) * e) := by have := pi_lt_d4; gcongr
  have a₆ : 6 * ((q : ℝ) + digestReads h m cap) * √(shifting q h m cap) ≤ 6 * S * ((2.237 * √S + 1.4143 * 2 ^ 53) / 2 ^ 256) := by gcongr
  rw [roundLoss, sqrt_sq (by positivity)]
  have z₁ : 0 ≤ √((d : ℝ) * q) * e := by positivity
  have z₂ : 0 ≤ S * √S := by positivity
  calc _ ≤ 1.4143 * (3.1416 * (√(d * q) * e) + 6 * S * ((2.237 * √S + 1.4143 * 2 ^ 53) / 2 ^ 256)) + 1 / 2 ^ 49 := by gcongr
    _ ≤ _ := by ring_nf at z₁ z₂ ⊢; linarith
include hq
theorem argument_scaled : proofRoot q d h m cap + √(proofPlain q d h m cap) ≤
    3.179 * √(d * q) / 2 ^ 114 + 76 * (S * √S) / 2 ^ 256 + 56.1 * S / 2 ^ 203 + 1 / 2 ^ 45 := by
  have s := reads_scaled hm hc hS
  have q' := cast_le hq; have h' := cast_le hh; have m' := cast_le hm
  have S0 : 0 ≤ S := le_trans (by positivity) s
  have r : (digestReads h m cap : ℝ) ≤ 2 ^ 97 := cast_le (by unfold digestReads argumentCalls; omega)
  have c : (challengeReads h m : ℝ) ≤ 2 ^ 97 := cast_le (by unfold challengeReads; omega)
  have x : (extractions m : ℝ) ≤ 2 ^ 106 := cast_le (by unfold extractions; omega)
  have s₁ : (q : ℝ) + digestReads h m cap ≤ 2 ^ 129 := by linarith
  have s₂ : (q : ℝ) + challengeReads h m ≤ 2 ^ 129 := by linarith
  have b₁ : ((q : ℝ) + digestReads h m cap) * m / 2 ^ 512 ≤ 2 ^ 129 * 2 ^ 78 / 2 ^ 512 := by gcongr
  have b₂ : ((q : ℝ) + challengeReads h m) * m / 2 ^ 6000 ≤ 2 ^ 129 * 2 ^ 78 / 2 ^ 512 :=
    le_trans (b := ((q : ℝ) + challengeReads h m) * m / 2 ^ 512)
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))) (by gcongr)
  have a₁ : √((d : ℝ) * q / 2 ^ 256) ≤ √(d * q) * (1 / 2 ^ 128) := root_scaled (by positivity) (by positivity) (le_of_eq (by ring))
  have a₂ := root_le (y := 1 / 2 ^ 88) (by positivity) (b₁.trans (by norm_num))
  have a₃ := root_le (y := 1 / 2 ^ 88) (by positivity) (b₂.trans (by norm_num))
  have a₄ : √((extractions m : ℝ) / 2 ^ 512) ≤ 1 / 2 ^ 203 := root_le (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  have root : proofRoot q d h m cap ≤ 2 * (√(d * q) * (1 / 2 ^ 128)) + 17 * (1 / 2 ^ 88) + 1 / 2 ^ 88 + 8 * S * (1 / 2 ^ 203) := by
    unfold proofRoot; dsimp only; gcongr
  have r₁ := round_scaled (q := q) (d := d) hh hm hc hS (ε := 2⁻¹ ^ 242) (e := 1 / 2 ^ 121) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have r₂ := round_scaled (q := q) (d := d) hh hm hc hS (ε := 2⁻¹ ^ 263) (e := 1 / 2 ^ 131) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have r₃ := round_scaled (q := q) (d := d) hh hm hc hS (ε := 2⁻¹ ^ 252) (e := 1 / 2 ^ 126) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have r₄ := round_scaled (q := q) (d := d) hh hm hc hS (ε := 2⁻¹ ^ 229) (e := 0.7072 / 2 ^ 114) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have b₃ : (digestReads h m cap : ℝ) / 2 ^ 256 ≤ 2 ^ 97 / 2 ^ 256 := by gcongr
  have b₄ : (18 * (m : ℝ)) ^ 2 / 2 ^ 512 ≤ (18 * 2 ^ 78) ^ 2 / 2 ^ 512 := by gcongr
  have z (ε) : 0 ≤ roundLoss q d h m cap ε := sq_nonneg _
  have plain : √(proofPlain q d h m cap) ≤ 1 / 2 ^ 47 + √(roundLoss q d h m cap (2⁻¹ ^ 242)) + √(roundLoss q d h m cap (2⁻¹ ^ 263)) +
      √(roundLoss q d h m cap (2⁻¹ ^ 252)) + √(roundLoss q d h m cap (2⁻¹ ^ 229)) := by
    have k : (2 ^ 97 / 2 ^ 256 + 17 * (2 ^ 129 * 2 ^ 78 / 2 ^ 512) + 2 ^ 129 * 2 ^ 78 / 2 ^ 512 + (18 * 2 ^ 78) ^ 2 / 2 ^ 512 : ℝ) ≤ (1 / 2 ^ 47) ^ 2 := by
      norm_num
    refine (sqrt_le_sqrt (show _ ≤ (1 / 2 ^ 47) ^ 2 + roundLoss q d h m cap (2⁻¹ ^ 242) + roundLoss q d h m cap (2⁻¹ ^ 263) +
      roundLoss q d h m cap (2⁻¹ ^ 252) + roundLoss q d h m cap (2⁻¹ ^ 229) by unfold proofPlain; dsimp only; linarith only [k, b₁, b₂, b₃, b₄])).trans ?_
    exact sqrt_five (by positivity) (z _) (z _) (z _) (z _)
  have z₁ := sqrt_nonneg ((d : ℝ) * q)
  have z₂ : 0 ≤ S * √S := by positivity
  generalize S * √S = W at *
  generalize √((d : ℝ) * q) = A at *
  have k : (17 * (1 / 2 ^ 88) + 1 / 2 ^ 88 + 1 / 2 ^ 47 + 4 * (1 / 2 ^ 49) : ℝ) ≤ 1 / 2 ^ 45 := by norm_num
  linarith only [root, plain, r₁, r₂, r₃, r₄, z₁, z₂, S0, k]
end Argument

variable {n : Numbers} {Qr q d h M N m : ℕ} {x : ℝ}
/-- The bound over exact draws, through the samplers' term, factor and power and the terms for seeds, as a function of the counts. -/
theorem redrawn_scaled (c : n.extracted.realized.AtCaps) (hs : 0 ≤ n.spill) (hr : Qr ≤ 2 ^ 64) (hq : q ≤ 2 ^ 128) (hd : d ≤ 2 ^ 64) (hh : h ≤ 2 ^ 96)
    (hM : M ≤ 2 ^ 73) (hN : N ≤ 20) (hm : m ≤ 7) (hx : 0 ≤ x) {a : ℕ} (ha : a ≤ 2 ^ 72 * 20) {s : ℝ} (s1 : s ≤ 1 / 2 ^ 121) :
    √(redrawn a (2⁻¹ ^ 209) 16384 (price (2⁻¹ ^ 44)) (wholeBound n Qr q d h M N m x) + s) + seedRoot q d 256 ≤ keyRoot n x + otherRoots q d h := by
  obtain ⟨h', M', z, qM, own, calls⟩ := counts_le hh hM
  have H := reads_le h' M'
  have b : bound (lowered n M) (lowGains q d h M) m x ≤ 1 / 2 ^ 89 + 2 ^ (0.47 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + 2⁻¹ ^ 180) :=
    bound_le (n := { n with q := 0, qM := 2 ^ 6 * M }) hq hd H z qM hm
      ⟨c.figures, c.counts.1, c.counts.2.1, c.counts.2.2.1, c.counts.2.2.2.1, calls, c.counts.2.2.2.2.2⟩ hx hs
  rw [max_eq_right (key_low hs hx)] at b
  have p₁ := poolPlain_scaled hq h' M' hN hr
  have p₂ : plainTerm (lowered n M) (lowGains q d h M) m ≤ 1 / 2 ^ 120 := plainTerm_le hq hd H z qM hm
  have p₃ := poolLoss_le (n := { n with q := 2 ^ 25 * (2 ^ 5 * M + 1), qM := 2 ^ 5 * M }) hN hr c.counts.1 own M'
  have r₁ := poolRoot_scaled hq hd h' M' hN hr
  have r₂ : rootTerm (lowered n M) (lowGains q d h M) m ≤ 12 * √(d * q) / 2 ^ 128 := rootTerm_scaled hm
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = q + h + 2 ^ 89 := ⟨_, rfl⟩
  have r₃ : proofRoot q d h (2 ^ 5 * M) (N * n.Qa) + √(proofPlain q d h (2 ^ 5 * M) (N * n.Qa)) ≤ _ :=
    argument_scaled (d := d) hq hh M' (Nat.mul_le_mul hN c.counts.1) hS
  have r₄ : seedRoot q d 256 ≤ 2 * (√(d * q) * (16 / 2 ^ 128)) :=
    mul_le_mul_of_nonneg_left (root_scaled (by positivity) (by positivity) (le_of_eq (by push_cast; ring))) zero_le_two
  have a' : (a : ℝ) ≤ 2 ^ 72 * 20 := by exact_mod_cast ha
  have t : 2⁻¹ ^ 219 + (a : ℝ) * 2⁻¹ ^ 209 + s ≤ 1 / 2 ^ 120 :=
    (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right a' (pow_nonneg (by norm_num) _)) _) s1).trans (by norm_num)
  have k1 : 1 ≤ 2 ^ (0.47 : ℝ) * n.R := one_le_mul_of_one_le_of_one_le (one_le_rpow one_le_two (by norm_num)) c.counts.2.2.2.2.2
  have y1 := key_low (n := n) hs hx
  have p0 : 0 ≤ proofPlain q d h (2 ^ 5 * M) (N * n.Qa) := proofPlain_nonneg
  have root : √(proofPlain q d h (2 ^ 5 * M) (N * n.Qa) + (q * (2 / 2 ^ 192) + (0.3925 / 2 ^ 32) ^ 2)) ≤
      √(proofPlain q d h (2 ^ 5 * M) (N * n.Qa)) + (√q * (1.4143 / 2 ^ 96) + 0.3925 / 2 ^ 32) :=
    (sqrt_add_le' p0 (by positivity)).trans (add_le_add_right ((sqrt_add_le' (by positivity) (by positivity)).trans
      (add_le_add (root_scaled q.cast_nonneg (by positivity) (by gcongr; norm_num)) (sqrt_sq (by positivity)).le)) _)
  have k : (1 / 2 ^ 89 + 1 / 2 ^ 86 + 1 / 2 ^ 120 + 0.077 / 2 ^ 63 : ℝ) ≤ (0.3925 / 2 ^ 32) ^ 2 := by norm_num
  have z₁ := sqrt_nonneg ((d : ℝ) * q); have z₂ := sqrt_nonneg (q : ℝ)
  have z₃ : 0 ≤ S := by rw [hS]; positivity
  have z₄ := mul_nonneg z₃ (sqrt_nonneg S)
  have other : otherRoots q d h = 3.28 * √(d * q) / 2 ^ 114 + 80 * (S * √S) / 2 ^ 256 + S / 2 ^ 197 + 3 * √q / 2 ^ 96 + 0.42 / 2 ^ 32 := by
    rw [hS, ← mul_assoc]; rfl
  rw [other]
  generalize S * √S = W at *
  generalize √((d : ℝ) * q) = A at *
  generalize √(q : ℝ) = B at *
  have main := roots_sum (B := bound (lowered n M) (lowGains q d h M) m x) (p := wholePlain n Qr q d h M N m) (r := wholeRoot n Qr q d h M N m)
    (P := proofPlain q d h (2 ^ 5 * M) (N * n.Qa) + (q * (2 / 2 ^ 192) + (0.3925 / 2 ^ 32) ^ 2))
    (v := 3.182 * A / 2 ^ 114 + 76 * W / 2 ^ 256 + 56.1 * S / 2 ^ 203 + 2.83 * B / 2 ^ 96 + 0.394 / 2 ^ 32)
    (y1.trans (le_mul_of_one_le_left ((pow_nonneg (by norm_num) _).trans y1) k1)) (by positivity)
    (add_nonneg (add_nonneg proofRoot_nonneg poolRoot_nonneg) rootTerm_nonneg) (exp_pos _).le (by unfold wholePlain; linarith only [b, p₁, p₂, p₃, k])
    (by unfold wholeRoot; linarith only [root, r₁, r₂, r₃, z₁, z₂]) (by linarith only [z₁, z₂, z₃, z₄]) (factor_le ha) t
  have e (y : ℝ) : (2 : ℝ) ^ (0.09 : ℝ) * (2 ^ (0.47 : ℝ) * n.R * y) = 2 ^ (0.56 : ℝ) * n.R * y := by
    rw [← mul_assoc, ← mul_assoc, ← rpow_add two_pos]; norm_num
  rw [e] at main
  unfold redrawn wholeBound keyRoot
  linarith only [main, r₄, z₁, z₂, z₃, z₄]
/-- The same bound, with the argument's plain term under the root. -/
theorem redrawn_under (c : n.extracted.realized.AtCaps) (hs : 0 ≤ n.spill) (hr : Qr ≤ 2 ^ 64) (hq : q ≤ 2 ^ 128) (hd : d ≤ 2 ^ 64) (hh : h ≤ 2 ^ 96)
    (hM : M ≤ 2 ^ 73) (hN : N ≤ 20) (hm : m ≤ 7) (hx : 0 ≤ x) {a : ℕ} (ha : a ≤ 2 ^ 72 * 20) {s : ℝ} (s1 : s ≤ 1 / 2 ^ 121) :
    √(redrawn a (2⁻¹ ^ 209) 16384 (price (2⁻¹ ^ 44)) (wholeBound n Qr q d h M N m x) + s) ≤ √(keyRoot n x ^ 2 + 10.58 / 2 ^ 36) + 46 / 2 ^ 32 := by
  obtain ⟨l₁, l₂⟩ := Game.Quantum.Joining.layers_le c hs hr hq hd hh hM hN hm hx
  rw [max_eq_right (key_low hs hx)] at l₁
  have cap : N * n.Qa ≤ 2 ^ 85 := (Nat.mul_le_mul hN c.counts.1).trans (by norm_num)
  have r := Argument.root_small (h := h) (m := 2 ^ 5 * M) hq hd (by omega) (by omega) cap
  have p := Argument.plain_small (h := h) (m := 2 ^ 5 * M) hq hd (by omega) (by omega) cap
  have a' : (a : ℝ) ≤ 2 ^ 72 * 20 := by exact_mod_cast ha
  have t : 2⁻¹ ^ 219 + (a : ℝ) * 2⁻¹ ^ 209 + s ≤ 1 / 2 ^ 120 :=
    (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right a' (pow_nonneg (by norm_num) _)) _) s1).trans (by norm_num)
  have k1 : 1 ≤ 2 ^ (0.47 : ℝ) * n.R := one_le_mul_of_one_le_of_one_le (one_le_rpow one_le_two (by norm_num)) c.counts.2.2.2.2.2
  have y1 := key_low (n := n) hs hx
  have y0 := (pow_nonneg (by norm_num) _).trans y1
  have k : (1.08 / 2 ^ 63 + (3.15 / 2 ^ 18) ^ 2 : ℝ) ≤ 9.93 / 2 ^ 36 := by norm_num
  have k' : (1.001 / 2 ^ 31 + 42.153 / 2 ^ 32 : ℝ) ≤ 44.2 / 2 ^ 32 := by norm_num
  have main := roots_sum (B := bound (lowered n M) (lowGains q d h M) m x) (p := wholePlain n Qr q d h M N m) (r := wholeRoot n Qr q d h M N m)
    (K := 2 ^ (0.47 : ℝ) * n.R * (x + n.Qa * n.spill + 2⁻¹ ^ 180) + 9.93 / 2 ^ 36) (P := 0) (v := 44.2 / 2 ^ 32)
    (le_add_of_le_of_nonneg (y1.trans (le_mul_of_one_le_left y0 k1)) (by positivity)) le_rfl
    (add_nonneg (add_nonneg proofRoot_nonneg poolRoot_nonneg) rootTerm_nonneg) (exp_pos _).le (by unfold wholePlain; linarith only [l₁, p, k])
    (by rw [sqrt_zero]; unfold wholeRoot; linarith only [r, l₂, k']) (by norm_num) (factor_le ha) t
  have two : (2 : ℝ) ^ (0.09 : ℝ) ≤ 1.0645 := le_of_pow_le_pow_left₀ (n := 100) (by norm_num) (by norm_num) (by
    rw [← rpow_natCast, ← rpow_mul (by norm_num), show (0.09 : ℝ) * (100 : ℕ) = (9 : ℕ) by norm_num, rpow_natCast]; norm_num)
  have e (y : ℝ) : (2 : ℝ) ^ (0.09 : ℝ) * (2 ^ (0.47 : ℝ) * n.R * y) = 2 ^ (0.56 : ℝ) * n.R * y := by
    rw [← mul_assoc, ← mul_assoc, ← rpow_add two_pos]; norm_num
  have R0 : 0 ≤ n.R := zero_le_one.trans c.counts.2.2.2.2.2
  have under : √(2 ^ (0.09 : ℝ) * (2 ^ (0.47 : ℝ) * n.R * (x + n.Qa * n.spill + 2⁻¹ ^ 180) + 9.93 / 2 ^ 36)) ≤ √(keyRoot n x ^ 2 + 10.58 / 2 ^ 36) := by
    rw [keyRoot, sq_sqrt (mul_nonneg (mul_nonneg (by positivity) R0) y0), mul_add, e]
    exact sqrt_le_sqrt (add_le_add_right ((mul_le_mul_of_nonneg_right two (by positivity)).trans (by norm_num)) _)
  have last : (1.028 * (44.2 / 2 ^ 32) + 1 / 2 ^ 60 : ℝ) ≤ 46 / 2 ^ 32 := by norm_num
  unfold redrawn wholeBound
  linarith only [main, under, last]
end Glaze.Game.At228.Quantum.Joining
