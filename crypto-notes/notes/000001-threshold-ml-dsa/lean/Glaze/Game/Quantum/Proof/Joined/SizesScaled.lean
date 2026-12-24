import Glaze.Game.Quantum.Proof.Joined.SizesRoots
/-! # The join with the engine: the roots as functions of the counts -/
set_option exponentiation.threshold 6000
noncomputable section
namespace Glaze.Game.Quantum.Joining
open Common Real JointTest _root_.Quantum
open Argument.Numbers (root_le cast_le tiny)

theorem root_scaled {x y e : ℝ} (x0 : 0 ≤ x) (e0 : 0 ≤ e) (h : y ≤ x * e ^ 2) : √y ≤ √x * e :=
  root_le (by positivity) (by rwa [mul_pow, sq_sqrt x0])
theorem sqrt_five {a b c d e : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (d0 : 0 ≤ d) (e0 : 0 ≤ e) : √(a ^ 2 + b + c + d + e) ≤ a + √b + √c + √d + √e :=
  (sqrt_add_le' (by positivity) e0).trans (add_le_add_left ((sqrt_add_le' (by positivity) d0).trans (add_le_add_left
    ((sqrt_add_le' (by positivity) c0).trans (add_le_add_left ((sqrt_add_le' (by positivity) b0).trans_eq (by rw [sqrt_sq a0])) _)) _)) _)
/-- All roots but that of the key-only term pass the factor and the power together. -/
theorem roots_sum {B K p P r v t f s : ℝ} (hK : 2⁻¹ ^ 192 ≤ K) (P0 : 0 ≤ P) (r0 : 0 ≤ r) (f0 : 0 ≤ f) (hB : B + p ≤ K + P) (hv : r + √P ≤ v)
    (low : 1 / 2 ^ 34 ≤ v) (hf : f ≤ exp 0.05155) (ht : t + s ≤ 1 / 2 ^ 120) :
    √(t + f * ((√(B + p) + r) ^ 2) ^ (1 - 1 / 16384 : ℝ) + s) ≤ √(2 ^ (0.09 : ℝ) * K) + 1.028 * v + 1 / 2 ^ 60 := by
  have K0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have v0 : 0 ≤ v := le_trans (by positivity) low
  have small := power_le v0 le_rfl 34 low (c := 0.00144) (by norm_num) (by norm_num)
  set θ : ℝ := 1 - 1 / 16384 with hθ
  have θ0 : 0 ≤ θ := by norm_num [hθ]
  have θ1 : θ ≤ 1 := by norm_num [hθ]
  set u := √(B + p) + r
  have u0 : 0 ≤ u := by positivity
  have hu : u ≤ √K + v := by
    have a : √(B + p) ≤ √K + √P := (sqrt_le_sqrt hB).trans (sqrt_add_le' K0.le P0)
    simp only [u]; linarith
  clear_value u θ
  have split : u ^ θ ≤ √K ^ θ + v ^ θ := (rpow_le_rpow u0 hu θ0).trans (rpow_add_le_add_rpow (by positivity) v0 θ0 θ1)
  have f1 : √f ≤ 1.0262 := root_le (by norm_num) (hf.trans (Fixed.exp_le_of (by norm_num) (by norm_num) (by norm_num)))
  have sq (v : ℝ) (v0 : 0 ≤ v) : (v ^ 2) ^ θ = (v ^ θ) ^ 2 := by
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul v0, ← rpow_mul v0, mul_comm]
  have main : √(t + f * (u ^ 2) ^ θ + s) ≤ √f * u ^ θ + 1 / 2 ^ 60 := by
    have w0 := rpow_nonneg u0 θ
    rw [sq u u0]
    generalize u ^ θ = w at w0 ⊢
    refine (sqrt_le_sqrt (show _ ≤ f * w ^ 2 + 1 / 2 ^ 120 by linarith only [ht])).trans
      ((sqrt_add_le' (mul_nonneg f0 (sq_nonneg w)) (by norm_num)).trans (add_le_add (le_of_eq ?_) (root_le (by norm_num) (by norm_num))))
    rw [sqrt_mul f0, sqrt_sq w0]
  have key : √f * √K ^ θ ≤ √(2 ^ (0.09 : ℝ) * K) := le_sqrt_of_sq_le (by
    rw [mul_pow, sq_sqrt f0, ← sq _ (sqrt_nonneg K), sq_sqrt K0.le, hθ]
    exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans (Proof.power_loss (a := 1 / 16384)
      (by rwa [Proof.bits_lit, one_div, ← inv_pow]) (by norm_num) (by linarith [log_two_gt_d9, log_two_lt_d9])))
  have a := mul_le_mul_of_nonneg_left split (sqrt_nonneg f)
  have c : √f * v ^ θ ≤ 1.0262 * (v / (1 - 0.00144)) := mul_le_mul f1 small (by positivity) (by norm_num)
  have e : 1.0262 * (v / (1 - 0.00144)) ≤ 1.028 * v := by rw [mul_div_assoc', div_le_iff₀ (by norm_num)]; linarith
  rw [mul_add] at a
  linarith

section Argument
variable {q d h m cap : ℕ} (hq : q ≤ 2 ^ 128) (hh : h ≤ 2 ^ 96) (hm : m ≤ 2 ^ 78) (hc : cap ≤ 20 * 2 ^ 72) {S : ℝ} (hS : S = q + h + 2 ^ 89)
include hm hc hS
theorem reads_scaled : (q : ℝ) + digestReads h m cap ≤ S := by
  rw [hS]; exact_mod_cast (show q + digestReads h m cap ≤ q + h + 2 ^ 89 by unfold digestReads argumentCalls; omega)
include hh
theorem round_scaled {ε e : ℝ} (ε0 : 0 ≤ ε) (e0 : 0 ≤ e) (he : ε ≤ e ^ 2) (e1 : ε ≤ 1 / 2 ^ 198) : √(roundLoss q d h m cap ε) ≤
    4.4432 * e * √(d * q) + 18.983 * (S * √S) / 2 ^ 192 + 12.002 * S / 2 ^ 139 + 1 / 2 ^ 49 := by
  have s := reads_scaled hm hc hS
  have S0 : 0 ≤ S := le_trans (by positivity) s
  have c : (challengeReads h m : ℝ) ≤ 2 ^ 97 := cast_le (by unfold challengeReads; omega)
  have x : (extractions m : ℝ) ≤ 2 ^ 106 := cast_le (by unfold extractions; omega)
  have a₁ : √(d * q * ε) ≤ √(d * q) * e := root_scaled (by positivity) e0 (mul_le_mul_of_nonneg_left he (by positivity))
  have a₂ : √(shifting q h m cap) ≤ (2.237 * √S + 1.4143 * 2 ^ 53) / 2 ^ 192 := root_le (by positivity) (by
    rw [shifting, div_pow, ← pow_mul]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [add_sq, mul_pow, sq_sqrt S0]
    have : 0 ≤ 2 * (2.237 * √S) * (1.4143 * 2 ^ 53) := by positivity
    linarith)
  have a₃ : √(5 * challengeReads h m * ε) ≤ 1 / 2 ^ 49 := root_le (by positivity)
    (le_trans (b := 5 * 2 ^ 97 * (1 / 2 ^ 198)) (by gcongr) (by norm_num))
  have a₄ : √2 ≤ 1.4143 := root_le (by norm_num) (by norm_num)
  have a₅ : π * √(d * q * ε) ≤ 3.1416 * (√(d * q) * e) := by have := pi_lt_d4; gcongr
  have a₆ : 6 * ((q : ℝ) + digestReads h m cap) * √(shifting q h m cap) ≤ 6 * S * ((2.237 * √S + 1.4143 * 2 ^ 53) / 2 ^ 192) := by gcongr
  rw [roundLoss, sqrt_sq (by positivity)]
  have z₁ : 0 ≤ √((d : ℝ) * q) * e := by positivity
  have z₂ : 0 ≤ S * √S := by positivity
  calc _ ≤ 1.4143 * (3.1416 * (√(d * q) * e) + 6 * S * ((2.237 * √S + 1.4143 * 2 ^ 53) / 2 ^ 192)) + 1 / 2 ^ 49 := by gcongr
    _ ≤ _ := by ring_nf at z₁ z₂ ⊢; linarith
include hq
theorem argument_scaled : proofRoot q d h m cap + √(proofPlain q d h m cap) ≤
    2.592 * √(d * q) / 2 ^ 96 + 76 * (S * √S) / 2 ^ 192 + 56.1 * S / 2 ^ 139 + 1 / 2 ^ 45 := by
  have s := reads_scaled hm hc hS
  have q' := cast_le hq; have h' := cast_le hh; have m' := cast_le hm
  have S0 : 0 ≤ S := le_trans (by positivity) s
  have r : (digestReads h m cap : ℝ) ≤ 2 ^ 97 := cast_le (by unfold digestReads argumentCalls; omega)
  have c : (challengeReads h m : ℝ) ≤ 2 ^ 97 := cast_le (by unfold challengeReads; omega)
  have x : (extractions m : ℝ) ≤ 2 ^ 106 := cast_le (by unfold extractions; omega)
  have s₁ : (q : ℝ) + digestReads h m cap ≤ 2 ^ 129 := by linarith
  have s₂ : (q : ℝ) + challengeReads h m ≤ 2 ^ 129 := by linarith
  have b₁ : ((q : ℝ) + digestReads h m cap) * m / 2 ^ 384 ≤ 2 ^ 129 * 2 ^ 78 / 2 ^ 384 := by gcongr
  have b₂ : ((q : ℝ) + challengeReads h m) * m / 2 ^ 6000 ≤ 2 ^ 129 * 2 ^ 78 / 2 ^ 384 :=
    le_trans (b := ((q : ℝ) + challengeReads h m) * m / 2 ^ 384)
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))) (by gcongr)
  have a₁ : √((d : ℝ) * q / 2 ^ 192) ≤ √(d * q) * (1 / 2 ^ 96) := root_scaled (by positivity) (by positivity) (le_of_eq (by ring))
  have a₂ := root_le (y := 1 / 2 ^ 88) (by positivity) (b₁.trans (by norm_num))
  have a₃ := root_le (y := 1 / 2 ^ 88) (by positivity) (b₂.trans (by norm_num))
  have a₄ : √((extractions m : ℝ) / 2 ^ 384) ≤ 1 / 2 ^ 139 := root_le (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  have root : proofRoot q d h m cap ≤ 2 * (√(d * q) * (1 / 2 ^ 96)) + 17 * (1 / 2 ^ 88) + 1 / 2 ^ 88 + 8 * S * (1 / 2 ^ 139) := by
    unfold proofRoot; dsimp only; gcongr
  have r₁ := round_scaled (q := q) (d := d) hh hm hc hS (ε := 2⁻¹ ^ 206) (e := 1 / 2 ^ 103) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have r₂ := round_scaled (q := q) (d := d) hh hm hc hS (ε := 2⁻¹ ^ 219) (e := 1 / 2 ^ 109) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have r₃ := round_scaled (q := q) (d := d) hh hm hc hS (ε := 2⁻¹ ^ 217) (e := 1 / 2 ^ 108) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have r₄ := round_scaled (q := q) (d := d) hh hm hc hS (ε := 2⁻¹ ^ 198) (e := 1 / 2 ^ 99) (by positivity) (by positivity) (by norm_num) (by norm_num)
  have b₃ : (digestReads h m cap : ℝ) / 2 ^ 192 ≤ 2 ^ 97 / 2 ^ 192 := by gcongr
  have b₄ : (18 * (m : ℝ)) ^ 2 / 2 ^ 512 ≤ (18 * 2 ^ 78) ^ 2 / 2 ^ 512 := by gcongr
  have z (ε) : 0 ≤ roundLoss q d h m cap ε := sq_nonneg _
  have plain : √(proofPlain q d h m cap) ≤ 1 / 2 ^ 47 + √(roundLoss q d h m cap (2⁻¹ ^ 206)) + √(roundLoss q d h m cap (2⁻¹ ^ 219)) +
      √(roundLoss q d h m cap (2⁻¹ ^ 217)) + √(roundLoss q d h m cap (2⁻¹ ^ 198)) := by
    have k : (2 ^ 97 / 2 ^ 192 + 17 * (2 ^ 129 * 2 ^ 78 / 2 ^ 384) + 2 ^ 129 * 2 ^ 78 / 2 ^ 384 + (18 * 2 ^ 78) ^ 2 / 2 ^ 512 : ℝ) ≤ (1 / 2 ^ 47) ^ 2 := by
      norm_num
    refine (sqrt_le_sqrt (show _ ≤ (1 / 2 ^ 47) ^ 2 + roundLoss q d h m cap (2⁻¹ ^ 206) + roundLoss q d h m cap (2⁻¹ ^ 219) +
      roundLoss q d h m cap (2⁻¹ ^ 217) + roundLoss q d h m cap (2⁻¹ ^ 198) by unfold proofPlain; dsimp only; linarith only [k, b₁, b₂, b₃, b₄])).trans ?_
    exact sqrt_five (by positivity) (z _) (z _) (z _) (z _)
  have z₁ := sqrt_nonneg ((d : ℝ) * q)
  have z₂ : 0 ≤ S * √S := by positivity
  generalize S * √S = W at *
  generalize √((d : ℝ) * q) = A at *
  have k : (17 * (1 / 2 ^ 88) + 1 / 2 ^ 88 + 1 / 2 ^ 47 + 4 * (1 / 2 ^ 49) : ℝ) ≤ 1 / 2 ^ 45 := by norm_num
  linarith only [root, plain, r₁, r₂, r₃, r₄, z₁, z₂, S0, k]
end Argument

section Below
variable {q d h M N Qr : ℕ} (hq : q ≤ 2 ^ 128) (hd : d ≤ 2 ^ 64) (hh : h ≤ 2 ^ 97) (hM : M ≤ 2 ^ 78) (hN : N ≤ 20) (hr : Qr ≤ 2 ^ 64)
include hq hd hh hM hN hr in
theorem poolRoot_scaled : poolRoot q d h M N Qr ≤ 30 * √(d * q) / 2 ^ 128 + 1.4143 * √q / 2 ^ 96 + 1 / 2 ^ 43 := by
  have q' := cast_le hq; have c := cast_le (reads_le hh hM); have r := cast_le hr; have M' := cast_le hM; have dq := depth_le hq hd
  have ch : (N.choose 2 : ℝ) ≤ 190 := by exact_mod_cast (Nat.choose_le_choose 2 hN).trans (by decide)
  have s : (q : ℝ) + poolReads h M ≤ 2 ^ 129 := by linarith
  have z : (0 : ℝ) ≤ d * q := by positivity
  have a₁ : √((d : ℝ) * q * N.choose 2 / 2 ^ 256) ≤ √(d * q) * (14 / 2 ^ 128) := root_scaled z (by positivity)
    (le_trans (b := (d : ℝ) * q * 190 / 2 ^ 256) (by gcongr) (by linarith only [z]))
  have a₂ : √((d : ℝ) * q / 2 ^ 256) ≤ √(d * q) * (1 / 2 ^ 128) := root_scaled z (by positivity) (le_of_eq (by ring))
  have a₃ : √((2 : ℝ) ^ 6 * (M + 1) / 2 ^ 512) ≤ 1 / 2 ^ 213 := root_le (by positivity)
    (le_trans (b := 2 ^ 6 * (2 ^ 78 + 1) / 2 ^ 512) (by gcongr) (by norm_num))
  have a₄ : √(((q : ℝ) + poolReads h M) * (2 * Qr) / 2 ^ 256) ≤ √q * (1.4143 / 2 ^ 96) + 1.4143 / 2 ^ 44 :=
    (sqrt_le_sqrt (le_trans (b := ((q : ℝ) + 2 ^ 104) * (2 * 2 ^ 64) / 2 ^ 256) (by gcongr) (le_of_eq (by ring) : _ ≤ (q : ℝ) * (2 / 2 ^ 192) + 2 / 2 ^ 88))).trans
      ((sqrt_add_le' (by positivity) (by positivity)).trans (add_le_add (root_scaled q.cast_nonneg (by positivity) (by gcongr; norm_num))
        (root_le (by positivity) (by norm_num))))
  have a₅ : √((d : ℝ) * q * (2 * Qr) / 2 ^ 512) ≤ 1 / 2 ^ 127 := root_le (by positivity)
    (le_trans (b := 2 ^ 64 * 2 ^ 128 * (2 * 2 ^ 64) / 2 ^ 512) (by gcongr) (by norm_num))
  have a₆ : 8 * ((q : ℝ) + poolReads h M) * √((2 : ℝ) ^ 6 * (M + 1) / 2 ^ 512) ≤ 8 * 2 ^ 129 * (1 / 2 ^ 213) := by gcongr
  have k : (8 * 2 ^ 129 * (1 / 2 ^ 213) + 1.4143 / 2 ^ 44 + 2 * (1 / 2 ^ 127) : ℝ) ≤ 1 / 2 ^ 43 := by norm_num
  unfold poolRoot; dsimp only
  linarith only [a₁, a₂, a₄, a₅, a₆, k]
include hq hh hM hN hr in
theorem poolPlain_scaled : poolPlain q h M N Qr ≤ q * (2 / 2 ^ 192) + 1 / 2 ^ 86 := by
  have q' := cast_le hq; have c := cast_le (reads_le hh hM); have r := cast_le hr
  have N' : (N : ℝ) ≤ 20 := by exact_mod_cast hN
  have ch : (N.choose 2 : ℝ) ≤ 190 := by exact_mod_cast (Nat.choose_le_choose 2 hN).trans (by decide)
  have s : (q : ℝ) + poolReads h M ≤ 2 ^ 129 := by linarith
  refine le_trans (b := (2 ^ 104 * (190 + 2) + 20 ^ 4 + ((q : ℝ) + 2 ^ 104) * (2 * 2 ^ 64)) / 2 ^ 256 +
    (72 * (2 ^ 129) ^ 3 + (2 ^ 104 + 2 * 2 ^ 64) * (2 * 2 ^ 64)) / 2 ^ 512) ?_ (by ring_nf; linarith)
  have s0 : (0 : ℝ) ≤ q + poolReads h M := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have r2 : (2 * Qr : ℝ) ≤ 2 * 2 ^ 64 := by linarith
  exact add_le_add (div_le_div_of_nonneg_right (add_le_add (add_le_add (mul_le_mul c (add_le_add_left ch _) (by positivity) (by positivity))
    (pow_le_pow_left₀ N.cast_nonneg N' 4)) (mul_le_mul (add_le_add_right c _) r2 (by positivity) (by positivity))) (by positivity))
    (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0 s 3) (by norm_num))
      (mul_le_mul (add_le_add c r2) r2 (by positivity) (by positivity))) (by positivity))
theorem rootTerm_scaled {n : Numbers} {H z m : ℕ} (hm : m ≤ 7) : rootTerm n ((sharp q d H).under (max · 1) z) m ≤ 12 * √(d * q) / 2 ^ 128 := by
  have c' : (m.choose 2 : ℝ) ≤ 21 := by exact_mod_cast (Nat.choose_le_choose 2 hm).trans (by decide)
  have z : (0 : ℝ) ≤ d * q := by positivity
  simp only [rootTerm, Gains.under, sharp, Gains.quantum, max_self, Nat.cast_one, one_mul]
  have r₁ := root_scaled (y := d * q * (m.choose 2 / 2 ^ 256)) (e := 5 / 2 ^ 128) z (by positivity)
    (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right c' (by positivity)).trans (by norm_num)) z)
  have r₂ := root_scaled (y := d * q * (1 / 2 ^ 256)) (e := 1 / 2 ^ 128) z (by positivity) (le_of_eq (by ring))
  linarith only [r₁, r₂]
end Below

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
  have other : otherRoots q d h = 2.7 * √(d * q) / 2 ^ 96 + 80 * (S * √S) / 2 ^ 192 + S / 2 ^ 133 + 3 * √q / 2 ^ 96 + 0.42 / 2 ^ 32 := by
    rw [hS, ← mul_assoc]; rfl
  rw [other]
  generalize S * √S = W at *
  generalize √((d : ℝ) * q) = A at *
  generalize √(q : ℝ) = B at *
  have main := roots_sum (B := bound (lowered n M) (lowGains q d h M) m x) (p := wholePlain n Qr q d h M N m) (r := wholeRoot n Qr q d h M N m)
    (P := proofPlain q d h (2 ^ 5 * M) (N * n.Qa) + (q * (2 / 2 ^ 192) + (0.3925 / 2 ^ 32) ^ 2))
    (v := 2.6 * A / 2 ^ 96 + 76 * W / 2 ^ 192 + 56.1 * S / 2 ^ 139 + 2.83 * B / 2 ^ 96 + 0.394 / 2 ^ 32)
    (y1.trans (le_mul_of_one_le_left ((pow_nonneg (by norm_num) _).trans y1) k1)) (by positivity)
    (add_nonneg (add_nonneg proofRoot_nonneg poolRoot_nonneg) rootTerm_nonneg) (exp_pos _).le (by unfold wholePlain; linarith only [b, p₁, p₂, p₃, k])
    (by unfold wholeRoot; linarith only [root, r₁, r₂, r₃, z₁, z₂]) (by linarith only [z₁, z₂, z₃, z₄]) (factor_le ha) t
  have e (y : ℝ) : (2 : ℝ) ^ (0.09 : ℝ) * (2 ^ (0.47 : ℝ) * n.R * y) = 2 ^ (0.56 : ℝ) * n.R * y := by
    rw [← mul_assoc, ← mul_assoc, ← rpow_add two_pos]; norm_num
  rw [e] at main
  unfold redrawn wholeBound keyRoot
  linarith only [main, r₄, z₁, z₂, z₃, z₄]
end Glaze.Game.Quantum.Joining
