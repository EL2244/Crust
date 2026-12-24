import Graupel.Proof.Strong.Release.Join
import Graupel.Turns.Whole.Proof.Pass.Join
/-! # After key generation, the strong forms with tokens: the closed bounds, from a bound over gains -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
open Classical Finset Function Common Common.Threshold Common.Hop Real
open Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Two
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Mixed (mixed part)
open Graupel.Proof.Sign (phi eCell)
open Graupel.Proof.Sign.Tokens (eToken eMask)
open Graupel.Turns.Whole (tokensBound quantumTokensBound tokens_le)
/-- The small terms beside the key-only forger's advantage. -/
def beside (v : Gains) (M : ℕ) : ℝ := 3 * (Whole.atSign v M).freshE 1 (OneMore.own caps + 2) caps.tries eCell +
  2 ^ 14 * (Whole.atSign v M).freshX 1 (OneMore.own caps + 2) caps.tries eCell ^ 2 +
    (max 0 ((Whole.atSign v M).search 1 (Sign.own caps) (1 / 2 ^ 512)) + (1 / 2 ^ 198 + 1 / 2 ^ 300))
def near (M : ℕ) : ℕ := OneMore.own caps + 2 + 1 * (tests (sentWide M) + 6) + 1 * 0 + 1 * (133 * (tests (sentWide M) + 4)) +
  1 * (3 * (tests (sentWide M) + 2)) + 1 * (3 * tests (sentWide M)) + 2 * (32 * (sentWide M + 2)) + 2 * ownWide M
theorem beside_eq (v : Gains) (M : ℕ) : beside v M = 3 * v.freshE 2 (near M) (2 ^ 60) eCell +
    2 ^ 14 * v.freshX 2 (near M) (2 ^ 60) eCell ^ 2 + (Whole.looping v M + (1 / 2 ^ 198 + 1 / 2 ^ 300)) := rfl
theorem near_le (M : ℕ) : (near M : ℝ) ≤ 2 ^ 22 * M + 2 ^ 67 := by
  have : near M ≤ 2 ^ 22 * M + 2 ^ 67 := by simp only [near, tests, OneMore.own, caps, sentWide, ownWide]; omega
  exact_mod_cast this
set_option exponentiation.threshold 6000 in
theorem counted_beside (qH M : ℕ) (top : Whole.calls qH M ≤ 2 ^ 256) :
    0 ≤ beside (Gains.counted qH) M ∧ beside (Gains.counted qH) M ≤ 1 / 2 ^ 197 := by
  have d := near_le M
  have a := Whole.looping_nonneg (Gains.counted qH) M; have b := Whole.counted_looping qH M top
  rw [beside_eq]
  generalize Whole.looping _ _ = l, near M = n at a b d
  simp only [Gains.counted, Whole.calls, eCell, Nat.cast_pow, Nat.cast_ofNat] at top ⊢
  exact ⟨by positivity, by linarith⟩
set_option exponentiation.threshold 6000 in
theorem mixed_beside (q d k M : ℕ) (top : d * q + Whole.calls (q + k) M ≤ 2 ^ 250) :
    0 ≤ beside (mixed q d k) M ∧ beside (mixed q d k) M ≤ 1 / 2 ^ 197 := by
  have u := near_le M
  have a := Whole.looping_nonneg (mixed q d k) M; have b := Whole.mixed_looping q d k M top
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  rw [beside_eq]
  generalize Whole.looping _ _ = l, near M = n at a b u
  simp only [mixed, Gains.quantum, Whole.calls, eCell, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] at top ⊢
  rw [sq_sqrt (by positivity)]
  exact ⟨by positivity, by linarith⟩
/-- The bound over gains, for the terms o on the PRF and the hash, r on the rows, l on the lock and the generator, and c on
the key. -/
def gained (N : ℕ) (o ε r l c : ℝ) (v : Gains) (x e : ℕ → ℕ → ℝ) (M : ℕ) : ℝ :=
  o + 1 / 2 ^ 257 + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ) +
    (√(ε + 2 ^ (-194 : ℝ) + (exp (Flood.lnR N 0) * (splitFactor * (eMask + (r + proved.eK +
      (√(Sign.Tokens.eb caps (Whole.atSign v M) + l + caps.tries * eToken + phi ^ caps.tries *
      (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (c + beside v M)) ^
        (1 - 1 / 450 : ℝ) + proved.est)) + Sign.Tokens.xb caps (Whole.atSign v M)) ^ 2)))) ^ (1 - 1 / 4096 : ℝ) +
      ea caps engine.toEngine (atWide v M) (shifted e M) (sentWide M)) +
      xa caps engine.toEngine (atWide v M) (shifted x M) (sentWide M)) ^ 2
variable {N : ℕ} {a o ε r l c : ℝ} (one : a ≤ 1) (o0 : 0 ≤ o) (most : N ≤ 128) (pos : 0 ≤ ε) (r0 : 0 ≤ r) (l0 : 0 ≤ l) (c0 : 0 ≤ c)
include one o0 most pos r0 l0 c0
set_option exponentiation.threshold 600 in
theorem classical_fold {qH M : ℕ} (main : a ≤ gained N o ε r l c (Gains.counted qH) (fun _ _ => 0)
    (fun k n => (Gains.counted qH).factor k n (2 ^ 512)) M) :
    a ≤ tokensBound (Whole.calls qH M) ε o (r + l + 2 ^ (-131.9 : ℝ)) c := by
  obtain ⟨m0, k1, k2⟩ := tokens_le
  have j := rejection_nonneg c0
  have n0 := Whole.calls_nonneg qH M; have n2 := sq_nonneg (Whole.calls qH M)
  unfold tokensBound
  rcases le_total (2 ^ 256) (Whole.calls qH M) with top | top
  · refine one.trans ((one_le_rpow ?_ (by norm_num)).trans (le_add_of_nonneg_left (by linarith)))
    have := pow_le_pow_left₀ (by positivity) top 2
    linarith
  obtain ⟨e0, out⟩ := Whole.counted_outside qH M
  obtain ⟨x0, b0, ins⟩ := Whole.counted_inside qH M
  obtain ⟨s0, s1⟩ := counted_beside qH M top
  have j' := LastMessage.rejection_le c0 s0 s1
  have g0 := gate_nonneg (add_nonneg c0 s0)
  have k0 : 0 ≤ proved.eK := rpow_nonneg zero_le_two _
  rw [gained, xa_eq, ← mul_assoc _ splitFactor, x0, add_zero, sq_sqrt (by linarith)] at main
  generalize phi ^ caps.tries * _ = g at main g0 j'
  generalize hZ : eMask + _ = W at main
  have Z0 : 0 ≤ W := by linarith
  have p0 : 0 ≤ exp (Flood.lnR N 0) * splitFactor * W := mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) Z0
  have p' : (exp (Flood.lnR N 0) * splitFactor * W) ^ (1 - 1 / 4096 : ℝ) ≤ (1.048 * W) ^ (4095 / 4096 : ℝ) := by
    rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num]
    exact rpow_le_rpow p0 (mul_le_mul_of_nonneg_right (flood_le most) Z0) (by norm_num)
  have p1 := rpow_nonneg p0 (1 - 1 / 4096); have p2 := rpow_nonneg zero_le_two (-194 : ℝ)
  rw [show (Gains.counted qH).hideX _ _ _ = 0 from rfl, add_zero, add_zero,
    sq_sqrt (add_nonneg (add_nonneg (add_nonneg pos p2) p1) e0)] at main
  generalize (exp (Flood.lnR N 0) * splitFactor * W) ^ (1 - 1 / 4096 : ℝ) = u at main p'
  generalize ea _ _ _ _ _ = w at main out
  refine (fold (δ := Whole.calls qH M ^ 2 / 2 ^ 514 + Whole.calls qH M / 2 ^ 320 + 1 / 2 ^ 193) (c := 1.048) (θ := 4095 / 4096) one
    (add_nonneg o0 pos) (by linarith) Z0 (by norm_num) (by norm_num) (by norm_num) ?_).trans
    (add_le_add_right (rpow_le_rpow (by linarith) ?_ (by norm_num)) _)
  all_goals linarith
set_option exponentiation.threshold 600 in
theorem quantum_fold {q d h M : ℕ} (main : a ≤ gained N o ε r l c (mixed q d h) (part q d h) (fun _ _ => 0) M) :
    a ≤ quantumTokensBound (d * q + Whole.calls (q + h) M) ε o (r + l + 2 ^ (-131.9 : ℝ)) c := by
  obtain ⟨m0, k1, k2⟩ := tokens_le
  have j := rejection_nonneg c0
  rcases le_total (2 ^ 250) (d * q + Whole.calls (q + h) M) with top | top
  · refine one.trans (le_add_of_nonneg_of_le o0 (one_le_pow₀ ?_))
    exact le_add_of_nonneg_of_le (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ((one_le_div (by positivity)).2 top)
  obtain ⟨δ0, δ1⟩ := mixed_beside q d h M top
  have j' := LastMessage.rejection_le c0 δ0 δ1
  have g0 := gate_nonneg (add_nonneg c0 δ0)
  have k0 : 0 ≤ proved.eK := rpow_nonneg zero_le_two _
  obtain ⟨x0, b0, s, s0, ins, ins'⟩ := Whole.mixed_inside q d h M
  obtain ⟨x1, e0, t, y, t0, y0, col, out, out'⟩ := Whole.mixed_outside q d h M
  rw [gained, ← mul_assoc _ splitFactor, ← add_assoc eMask, col] at main
  unfold quantumTokensBound
  generalize phi ^ caps.tries * _ = g at main g0 j'
  generalize Sign.Tokens.eb _ _ = eb at main b0 ins
  generalize Sign.Tokens.xb _ _ = xb at main x0 ins'
  generalize ea _ _ _ _ _ = e at main e0 out
  generalize xa _ _ _ _ _ = x at main x1 out'
  have low := gather (c := eMask + (r + proved.eK)) (y := 0) (b := eb + l + caps.tries * eToken + g)
    (b' := r + l + 2 ^ (-131.9 : ℝ) + rejection c)
    (by linarith) le_rfl (by linarith) x0 s0 (by linarith) (by linarith) ((add_zero xb).symm ▸ ins')
  rw [zero_pow two_ne_zero, add_zero] at low
  generalize hZ : eMask + _ + _ = W at main low
  have Z0 : 0 ≤ W := by rw [← hZ]; exact add_nonneg (add_nonneg m0 (add_nonneg r0 k0)) (sq_nonneg _)
  have p0 : 0 ≤ exp (Flood.lnR N 0) * splitFactor * W := mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) Z0
  have p' := rpow_le_rpow p0 (mul_le_mul (flood_le most) low Z0 (by norm_num)) (show 0 ≤ (4095 / 4096 : ℝ) by norm_num)
  have p1 := rpow_nonneg p0 (4095 / 4096)
  rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num] at main
  generalize (exp (Flood.lnR N 0) * splitFactor * W) ^ (4095 / 4096 : ℝ) = u at main p' p1
  dsimp only
  generalize (1.048 * _ : ℝ) ^ (4095 / 4096 : ℝ) = u' at p' ⊢
  have f1 := Flood.two_small (k := 1248) 300 (by norm_num)
  have f2 := Flood.two_small (k := 194) 194 (by norm_num)
  have f3 : (1 : ℝ) / 2 ^ 193 = 2 ^ (-193 : ℝ) := by rw [rpow_neg zero_le_two, one_div]; norm_num
  have f4 := rpow_nonneg zero_le_two (-1248 : ℝ); have f5 := rpow_nonneg zero_le_two (-194 : ℝ)
  generalize (2 : ℝ) ^ (-1248 : ℝ) = w at main f1 f4
  generalize (2 : ℝ) ^ (-194 : ℝ) = w' at main f2 f5
  rw [← f3]
  have up := gather (c := 1 / 2 ^ 257 + w) (b := ε + w' + u + e) (b' := ε + 1 / 2 ^ 193 + u') (by linarith) y0 (by linarith) x1 t0
    (by linarith) (by linarith) out'
  rw [add_assoc (√_)]
  linarith
end Graupel.Turns.Keys.Strong.Tokens
