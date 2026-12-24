import Graupel.Proof.Delivery.QuietMoment
import Graupel.Proof.Delivery.ZTail
open Common Graupel.Proof Graupel.Proof.Games.Engine
/-! # Graupel: a sharper tail of z in the clear

The summed noise of m signers is at most a factor near 1 above a discrete Gaussian of m times the variance, at each value.
The tail of a discrete Gaussian lies below Chernoff's bound by the factor 1 / (λ σ √(2 π)), where λ is the slope and σ the
deviation. The nonce is independent of the noise and enters by its generating function, so the factor carries over to
the tail of z. -/
noncomputable section
namespace Graupel.Luck.ZTail
open Classical Finset Function Real Common Graupel.Luck.Ideal Graupel.Luck.Tail
open Common (mean ind mean_mono mean_mul mean_le mean_bind' mean_pure' mean_map ext_mean mean_unif_equiv mean_law_le mean_const)
open Graupel.Proof.Games.Engine (Near J join one_le_J theta_ge)
open Common.Gauss (rho theta theta_pos gauss_apply)
open Graupel.Proof.Games.Wit (prob prob_exists outer_eq)
open scoped ENNReal

/-! ## Sums of independent values near a Gaussian -/
/-- One value of a uniform function may be drawn again. -/
theorem mean_update {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (i : ι) (g : (ι → β) → ℝ≥0∞) :
    mean (unif (ι → β)) g = mean (unif (ι → β)) fun v => mean (unif β) fun b => g (update v i b) := by
  have inv : Involutive fun x : (ι → β) × β => (update x.1 i x.2, x.1 i) := fun x => by simp
  have h := mean_unif_equiv inv.toPerm fun x => g x.1
  rw [_root_.Common.mean_unif_prod, _root_.Common.mean_unif_prod] at h
  simp only [mean_const] at h
  exact h.symm
/-- The sum over a nonempty set of independent values, each near a Gaussian of deviation s. -/
theorem near_sum {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] {f : β → ℤ} {s F : ℝ} (hs : 3 ≤ s)
    (h : Games.Engine.Near ((unif β).map f) s F) {S : Finset ι} (hS : S.Nonempty) :
    Games.Engine.Near ((unif (ι → β)).map fun v => ∑ j ∈ S, f (v j)) (√(#S) * s) ((F * J (13.2 / 6.8542)) ^ #S) := by
  have F1 := h.one_le
  have J1 := one_le_J (13.2 / 6.8542)
  induction hS using Nonempty.cons_induction with
  | singleton i =>
    have e : ((unif (ι → β)).map fun v => ∑ j ∈ {i}, f (v j)) = (unif β).map f := ext_mean fun g => by
      rw [mean_map, mean_map, mean_update i]
      simp only [sum_singleton, update_self, mean_const]
    rw [e, card_singleton, Nat.cast_one, sqrt_one, one_mul, pow_one]
    exact h.mono (le_mul_of_one_le_right (by linarith) J1)
  | cons i S hi hS ih =>
    have m1 : (1 : ℝ) ≤ #S := by exact_mod_cast hS.card_pos
    have r1 : 1 ≤ √(#S : ℝ) := one_le_sqrt.2 m1
    have root : √((√(#S) * s) ^ 2 + (1 : ℕ) ^ 2 * s ^ 2) = √(#S + 1) * s := by
      rw [mul_pow, sq_sqrt (by linarith), show (#S : ℝ) * s ^ 2 + (1 : ℕ) ^ 2 * s ^ 2 = (#S + 1) * s ^ 2 by push_cast; ring,
        sqrt_mul (by linarith), sqrt_sq (by linarith)]
    have two : √(#S + 1 : ℝ) ≤ 1.5 * √(#S) := by
      rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by linarith)]; linarith
    have key := Games.Engine.join _ _ (√(#S) * s) s _ F (13.2 / 6.8542) 1 ih h (by nlinarith) hs (by norm_num) (by
      rw [root, le_div_iff₀ (by positivity)]
      have : 0 ≤ √(#S : ℝ) * s := by positivity
      nlinarith [mul_le_mul_of_nonneg_right two (show 0 ≤ s by linarith)])
    have e : ((unif (ι → β)).map fun v => ∑ j ∈ cons i S hi, f (v j)) =
        (do let v ← (unif (ι → β)).map fun v => ∑ j ∈ S, f (v j); let x ← (unif β).map f; pure (v + (1 : ℕ) * x)) :=
      ext_mean fun g => by
        simp only [mean_map, mean_bind', mean_pure']
        rw [mean_update i]
        refine congrArg _ (funext fun v => congrArg _ (funext fun b => congrArg g ?_))
        rw [sum_cons, update_self, sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]]
        push_cast; ring
    rw [root] at key
    rw [e, card_cons, Nat.cast_add_one (#S), pow_succ, ← mul_assoc]
    exact key

/-! ## The tail of a discrete Gaussian -/
theorem geometric {μ K : ℝ} (hμ : 0 < μ) (hK : 0 ≤ K) (c : ℝ) :
    ∑' x : ℤ, ENNReal.ofReal (K * exp (-(μ * x))) * ind (c < x) ≤ .ofReal (K * exp (-(μ * c)) * ((1 + μ) / μ)) := by
  have inj : Injective fun j : ℕ => ⌊c⌋ + 1 + (j : ℤ) := fun a b e => by simpa using e
  rw [← inj.tsum_eq fun x hx => ?_]
  · have r : exp (-μ) < 1 := exp_lt_one_iff.2 (by linarith)
    calc _ ≤ ∑' j : ℕ, ENNReal.ofReal (K * exp (-(μ * c)) * exp (-μ) ^ j) := ENNReal.tsum_le_tsum fun j => by
          refine (mul_le_of_le_one_right' (ind_le_one _)).trans (ENNReal.ofReal_le_ofReal ?_)
          rw [mul_assoc, ← exp_nat_mul, ← exp_add]
          refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hK
          push_cast
          nlinarith [Int.lt_floor_add_one c]
      _ = .ofReal (K * exp (-(μ * c)) * (1 - exp (-μ))⁻¹) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
            ((summable_geometric_of_lt_one (exp_pos _).le r).mul_left _), tsum_mul_left,
            tsum_geometric_of_lt_one (exp_pos _).le r]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have : exp (-μ) ≤ (1 + μ)⁻¹ := by rw [exp_neg]; exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp μ])
          rw [inv_le_comm₀ (by linarith) (by positivity), inv_div, show μ / (1 + μ) = 1 - (1 + μ)⁻¹ by field_simp; ring]
          linarith
  · have lt : c < x := by by_contra n; simp [ind, n] at hx
    have : ⌊c⌋ < x := Int.floor_lt.2 lt
    exact ⟨(x - ⌊c⌋ - 1).toNat, by simp only; omega⟩
/-- The chance that the Gaussian value times a sign lies above c. -/
theorem gauss_tail {s μ : ℝ} (hs : 0 < s) (hμ : 0 < μ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (c : ℝ) :
    mean (gauss s) (fun x => ind (c < (ε * x : ℤ))) ≤
      .ofReal (exp (μ ^ 2 * s ^ 2 / 2) / (s * √(2 * π)) * exp (-(μ * c)) * ((1 + μ) / μ)) := by
  have low : s * √(2 * π) ≤ theta s 0 :=
    le_trans (le_mul_of_one_le_right (by positivity) (by linarith [exp_pos (-2 * π ^ 2 * s ^ 2)])) (theta_ge hs)
  have point (x y : ℤ) (h : (x : ℝ) ^ 2 = y ^ 2) :
      gauss s 0 x ≤ .ofReal (exp (μ ^ 2 * s ^ 2 / 2) / (s * √(2 * π)) * exp (-(μ * y))) := by
    rw [gauss_apply hs.ne', sub_zero, div_mul_eq_mul_div, ← exp_add]
    refine ENNReal.ofReal_le_ofReal (div_le_div₀ (exp_pos _).le (exp_le_exp.2 ?_) (by positivity) low)
    rw [h, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (y - μ * s ^ 2)]
  refine le_trans ?_ (geometric hμ (by positivity) c)
  rcases hε with rfl | rfl
  · exact ENNReal.tsum_le_tsum fun x => mul_le_mul' (point x x rfl) (by simp)
  · rw [mean, ← (Equiv.neg ℤ).tsum_eq]
    exact ENNReal.tsum_le_tsum fun x => mul_le_mul' (point _ x (by simp)) (by simp)

/-! ## The tail of z -/
/-- The summed noise of the signers at one coordinate, on the grid 2 ^ -43. -/
theorem noise_near {S : Finset Party} (hS : S.Nonempty) (i : Fin (5 * 256)) :
    Games.Engine.Near ((unif (Party → Use.Coins .wideNoise)).map fun u => ∑ j ∈ S, Noise.wide.value (u j i))
      (√(#S) * chainDeviation 13.2 (NoiseDraw.weights .wide)) 1.000001 := by
  have law : (unif (Use.Coins .wideNoise)).map (fun v => Noise.wide.value (v i)) = NoiseDraw.noise .wide :=
    (ext_mean fun g => by rw [mean_map, mean_map]; exact mean_unif_at i fun u => g (Noise.wide.value u)).trans
      (Quiet.value_law .wide)
  have wide := (Round.dev_range .wide).1
  rw [NoiseDraw.deviation, le_div_iff₀ (by positivity)] at wide
  have near := near_sum (ι := Party) (f := fun v : Use.Coins .wideNoise => Noise.wide.value (v i))
    (le_trans (by norm_num [NoiseDraw.least, NoiseDraw.bits]) wide) (law ▸ Round.chain_near .wide) hS
  refine near.mono ?_
  have a : Round.factor .wide ≤ 1 / 10 ^ 9 := Quiet.factor_small .wide
  have b : J (13.2 / 6.8542) ≤ exp (1 / 10 ^ 9) := by
    have : (2 : ℝ) ^ (-104.61 : ℝ) ≤ 2 ^ (-((40 : ℕ) : ℝ)) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [rpow_neg (by norm_num) ((40 : ℕ) : ℝ), rpow_natCast] at this
    have c := Games.Engine.constants.2.2
    norm_num at this
    linarith [add_one_le_exp (1 / 10 ^ 9 : ℝ)]
  have few : (#S : ℝ) ≤ 128 := by have := card_le_univ S; rw [Fintype.card_fin] at this; exact_mod_cast this
  have J0 := zero_le_one.trans (one_le_J (13.2 / 6.8542))
  calc _ ≤ (exp (1 / 10 ^ 9) * exp (1 / 10 ^ 9)) ^ #S := by gcongr
    _ = exp (#S * (2 / 10 ^ 9)) := by rw [← exp_add, ← exp_nat_mul]; norm_num
    _ ≤ exp (256 / 10 ^ 9) := exp_le_exp.2 (by linarith)
    _ ≤ 1 / (1 - 256 / 10 ^ 9) := exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ ≤ _ := by norm_num
/-- One side of the noise's tail, at the slope l, for r ^ 2 to n signers. -/
theorem noise_tail {S : Finset Party} {n : ℕ} {r l : ℝ} (r1 : 1 ≤ r) (low : r ^ 2 ≤ #S) (hS : #S ≤ n) (l0 : 0 < l) (l1 : l ≤ 1)
    (i : Fin (5 * 256)) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (c : ℝ) :
    mean (unif (Party → Use.Coins .wideNoise))
      (fun u => ind (c < ε * ∑ j ∈ S, (Noise.wide.value (u j i) : ℝ) / 2 ^ Noise.wide.bits)) ≤
    .ofReal (1.000002 * exp (l ^ 2 * (n * 62215812) / 2) / (l * r * 19762) * exp (-(l * c))) := by
  have ne : S.Nonempty := card_pos.1 (by exact_mod_cast (show (0 : ℝ) < #S by nlinarith))
  obtain ⟨d0, d1⟩ := Round.dev_range .wide
  have es : chainDeviation 13.2 (NoiseDraw.weights .wide) = NoiseDraw.deviation .wide * 2 ^ 43 := by
    rw [NoiseDraw.deviation, NoiseDraw.bits]; field_simp
  have near := noise_near ne i
  rw [es] at near
  simp only [NoiseDraw.least, Round.most] at d0 d1
  generalize NoiseDraw.deviation .wide = σ at d0 d1 near
  have rm : r ≤ √(#S) := le_sqrt_of_sq_le low
  have sq : √(#S : ℝ) ^ 2 = #S := sq_sqrt (by positivity)
  have nm : (#S : ℝ) ≤ n := by exact_mod_cast hS
  have event (u : Party → Use.Coins .wideNoise) :
      ind (c < ε * ∑ j ∈ S, (Noise.wide.value (u j i) : ℝ) / 2 ^ Noise.wide.bits) =
        ind (c * 2 ^ 43 < (ε * ∑ j ∈ S, Noise.wide.value (u j i) : ℤ)) := by
    rw [← sum_div, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    push_cast; rfl
  simp only [event]
  refine ((mean_map _ _ fun x : ℤ => ind (c * 2 ^ 43 < (ε * x : ℤ))).symm.trans_le (mean_law_le near _)).trans ?_
  generalize √(#S : ℝ) = m at rm sq
  have m0 : 0 < m := by linarith
  refine (mul_le_mul' le_rfl (gauss_tail (μ := l / 2 ^ 43) (by positivity) (by positivity) hε _)).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have root : 2.5066 ≤ √(2 * π) := le_sqrt_of_sq_le (by linarith [pi_gt_d6])
  have e1 : exp ((l / 2 ^ 43) ^ 2 * (m * (σ * 2 ^ 43)) ^ 2 / 2) ≤ exp (l ^ 2 * (n * 62215812) / 2) := by
    refine exp_le_exp.2 ?_
    have : m ^ 2 * σ ^ 2 ≤ n * 62215812 := mul_le_mul (sq ▸ nm) (by nlinarith) (by positivity) (by positivity)
    calc _ = l ^ 2 * (m ^ 2 * σ ^ 2) / 2 := by field_simp
      _ ≤ _ := by gcongr
  have e2 : r * 19762 ≤ m * σ * √(2 * π) := by
    have : 19762 ≤ σ * √(2 * π) := le_trans (by norm_num) (mul_le_mul d0 root (by norm_num) (by linarith))
    rw [mul_assoc]; gcongr
  have e3 : 1.000001 * (1 + l / 2 ^ 43) ≤ 1.000002 := by
    have : l / 2 ^ 43 ≤ 1 / 2 ^ 43 := by gcongr
    norm_num at this ⊢; linarith
  rw [show l / 2 ^ 43 * (c * 2 ^ 43) = l * c by field_simp]
  calc _ = 1.000001 * (1 + l / 2 ^ 43) * exp ((l / 2 ^ 43) ^ 2 * (m * (σ * 2 ^ 43)) ^ 2 / 2) / (l * (m * σ * √(2 * π))) *
        exp (-(l * c)) := by field_simp
    _ ≤ _ := by rw [mul_assoc l r]; gcongr
/-- A bound on the variance of a coordinate of z, for n signers. -/
def sharpProxy (n : ℕ) : ℝ := 7475760874 + n * 62215812
/-- The tail of z for r ^ 2 to n signers, at each slope l. -/
theorem ztail_range {S : Finset Party} {n : ℕ} {r l : ℝ} (r1 : 1 ≤ r) (low : r ^ 2 ≤ #S) (hS : #S ≤ n) (l0 : 0 < l)
    (l1 : l ≤ 705 / 10 ^ 7) (k : Fin 7) :
    Ideal.chance (do let φ ← unif Residues; let u ← unif (Party → Use.Coins .wideNoise); pure (φ, u))
      (fun x => ∃ i, zRoom < |zClear S (nonce (plainBlock x.1) k) x.2 i|) ≤
    2560.006 * exp (-(l * 523250 - l ^ 2 * sharpProxy n / 2)) / (l * r * 19762) := by
  let Δ : ℝ := 8380417 * 197256 / 349707832321
  let K : ℝ := 1.000002 * exp (l ^ 2 * (n * 62215812) / 2) / (l * r * 19762)
  have K0 : 0 ≤ K := by positivity
  have side (y : Fin (5 * 256) × Bool) : prob (do let φ ← unif Residues; let u ← unif (Party → Use.Coins .wideNoise); pure (φ, u))
      (fun x => zRoom < (cond y.2 1 (-1) : ℤ) * zClear S (nonce (plainBlock x.1) k) x.2 y.1) ≤
      .ofReal (K * exp (-(l * zRoom)) * exp (l ^ 2 * 7475760874 / 2)) := by
    obtain ⟨i, b⟩ := y
    have hε : (cond b 1 (-1) : ℤ) = 1 ∨ (cond b 1 (-1) : ℤ) = -1 := by cases b <;> simp
    generalize (cond b 1 (-1) : ℤ) = ε at hε
    have unit : (ε : ℝ) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    let X (φ : Residues) : ℝ := nonceCoefficient (Plan.blockOf φ) k (i.divNat.castAdd 6) i.modNat
    have small : |l * ε * Δ| ≤ 1 / 3000 := by
      have : |(ε : ℝ)| = 1 := by rcases hε with rfl | rfl <;> norm_num
      rw [abs_mul, abs_mul, this, mul_one, abs_of_pos l0, abs_of_pos (show 0 < Δ by norm_num [Δ])]
      exact (mul_le_mul_of_nonneg_right l1 (by norm_num [Δ])).trans (by norm_num [Δ])
    simp only [prob, mean_bind', mean_pure']
    refine (mean_mono _ (g' := fun φ => .ofReal (K * exp (-(l * zRoom))) * .ofReal (exp (l * ε * Δ * X φ)))
      fun φ _ => ?_).trans ?_
    · refine le_trans (le_of_eq ?_) ((noise_tail r1 low hS l0 (by linarith) i hε (zRoom - ε * (Δ * X φ))).trans (le_of_eq ?_))
      · refine congrArg _ (funext fun u => congrArg _ (propext ?_))
        have : (scaledNonce (nonce (plainBlock φ) k)).1 i = Δ * X φ := by
          have p : (P4 : ℝ) = 349707832321 := by norm_num [P4, P4, P]
          change (q * 197256 / P4 : ℝ) * X φ = _
          rw [p]; norm_num [Δ, q]
        rw [zClear, this, mul_add, sub_lt_iff_lt_add']
      · rw [← ENNReal.ofReal_mul (by positivity), mul_assoc K, ← exp_add]
        congr 3; ring
    · rw [mean_mul, ENNReal.ofReal_mul (p := K * exp (-(l * zRoom))) (by positivity)]
      refine mul_le_mul' le_rfl ((nonce_mgf k _ _ small).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)))
      have a : Δ ^ 2 * nonceProxy ≤ 7475760874 := by norm_num [Δ, nonceProxy]
      rw [mul_pow, mul_pow, unit, mul_one, mul_assoc]
      gcongr
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [outer_eq]
  refine le_trans (mean_mono _ fun x _ => ?_) ((prob_exists _ _ side).trans ?_)
  · by_cases h : ∃ i, zRoom < |zClear S (nonce (plainBlock x.1) k) x.2 i|
    · obtain ⟨i, hi⟩ := h
      refine (ind_le_one _).trans_eq (if_pos ?_).symm
      rcases lt_abs.1 hi with a | a
      · exact ⟨(i, true), by simpa using a⟩
      · exact ⟨(i, false), by simpa using a⟩
    · exact (if_neg h).trans_le zero_le
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : exp (-(l * 523250 - l ^ 2 * sharpProxy n / 2)) =
        exp (l ^ 2 * (n * 62215812) / 2) * exp (-(l * zRoom)) * exp (l ^ 2 * 7475760874 / 2) := by
      rw [← exp_add, ← exp_add, zRoom, sharpProxy]; congr 1; ring
    rw [e, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    simp only [K]
    calc _ = (2560 * 1.000002) * (exp (l ^ 2 * (n * 62215812) / 2) * exp (-(l * zRoom)) * exp (l ^ 2 * 7475760874 / 2)) /
          (l * r * 19762) := by push_cast; ring
      _ ≤ _ := by gcongr; norm_num
/-- From a bound for up to m signers to a bound for up to n signers, where r ^ 2 ≤ m + 1. -/
theorem ztail_step {m n : ℕ} {r l x δ' δ : ℝ} (h : ZTail m δ') (hδ : δ' ≤ δ) (r1 : 1 ≤ r) (low : r ^ 2 ≤ m + 1) (l0 : 0 < l)
    (l1 : l ≤ 705 / 10 ^ 7) (x0 : 0 ≤ x) (hx : x ≤ l * 523250 - l ^ 2 * sharpProxy n / 2)
    (sum : 2560.006 ≤ δ * (l * r * 19762) * ∑ i ∈ range 45, x ^ i / i.factorial) : ZTail n δ := fun S k hS => by
  by_cases few : #S ≤ m
  · exact (h S k few).trans hδ
  have many : (m : ℝ) + 1 ≤ #S := by exact_mod_cast not_le.1 few
  refine (ztail_range r1 (low.trans many) hS l0 l1 k).trans ?_
  have pos : 0 ≤ δ := (ENNReal.toReal_nonneg.trans (h ∅ k (by simp))).trans hδ
  have b := sum.trans (mul_le_mul_of_nonneg_left ((sum_le_exp_of_nonneg x0 45).trans (exp_le_exp.2 hx)) (by positivity))
  rwa [div_le_iff₀ (by positivity), exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
/-- The tail at eight sizes of the committee. -/
theorem sharp_ztails : ZTail 8 0.00009 ∧ ZTail 16 0.00009 ∧ ZTail 32 0.000222 ∧ ZTail 64 0.00233 ∧ ZTail 80 0.00572 ∧
    ZTail 96 0.0127 ∧ ZTail 112 0.0254 ∧ ZTail 128 0.0467 := by
  have h8 : ZTail 8 0.00009 := by
    refine ztail_of (x := 17.165) ?_ ?_ ?_ ?_ <;> norm_num [zProxy, sum_range_succ, Nat.factorial]
  have h16 : ZTail 16 0.00009 := by
    refine ztail_step (m := 14) (r := 3.87) (l := 637 / 10 ^ 7) (x := 16.144)
      (ztail_step (δ := 0.00009) (m := 8) (r := 3) (l := 647 / 10 ^ 7) (x := 16.384) h8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [sharpProxy, sum_range_succ, Nat.factorial]
  have h32 : ZTail 32 0.000222 := by
    refine ztail_step (m := 29) (r := 5.47) (l := 572 / 10 ^ 7) (x := 14.443)
      (ztail_step (δ := 0.000222) (m := 16) (r := 4.12) (l := 582 / 10 ^ 7) (x := 14.736) h16 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [sharpProxy, sum_range_succ, Nat.factorial]
  have h64 : ZTail 64 0.00233 := by
    refine ztail_step (m := 59) (r := 7.74) (l := 477 / 10 ^ 7) (x := 11.924)
      (ztail_step (δ := 0.00233) (m := 32) (r := 5.74) (l := 489 / 10 ^ 7) (x := 12.26) h32 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [sharpProxy, sum_range_succ, Nat.factorial]
  have h80 : ZTail 80 0.00572 := by
    refine ztail_step (m := 78) (r := 8.88) (l := 438 / 10 ^ 7) (x := 10.973)
      (ztail_step (δ := 0.00572) (m := 64) (r := 8.06) (l := 444 / 10 ^ 7) (x := 11.08) h64 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [sharpProxy, sum_range_succ, Nat.factorial]
  have h96 : ZTail 96 0.0127 := by
    refine ztail_step (m := 94) (r := 9.74) (l := 408 / 10 ^ 7) (x := 10.155)
      (ztail_step (δ := 0.0127) (m := 80) (r := 9) (l := 411 / 10 ^ 7) (x := 10.252) h80 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [sharpProxy, sum_range_succ, Nat.factorial]
  have h112 : ZTail 112 0.0254 := by
    refine ztail_step (m := 110) (r := 10.53) (l := 381 / 10 ^ 7) (x := 9.452)
      (ztail_step (δ := 0.0254) (m := 96) (r := 9.84) (l := 384 / 10 ^ 7) (x := 9.535) h96 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [sharpProxy, sum_range_succ, Nat.factorial]
  have h128 : ZTail 128 0.0467 := by
    refine ztail_step (m := 126) (r := 11.26) (l := 356 / 10 ^ 7) (x := 8.844)
      (ztail_step (δ := 0.0467) (m := 112) (r := 10.63) (l := 361 / 10 ^ 7) (x := 8.91) h112 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [sharpProxy, sum_range_succ, Nat.factorial]
  exact ⟨h8, h16, h32, h64, h80, h96, h112, h128⟩
end Graupel.Luck.ZTail
