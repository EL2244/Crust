import Graupel.Proof.LastMessage.NumGains
import Graupel.Proof.Top.NumQuantum
open Graupel.LastMessage
/-! # Graupel: the closed bounds, from a bound over gains with any terms on the named problems -/
noncomputable section
namespace Graupel.OneMore
open Classical Finset Function Common Common.Threshold Real
open Common (Gains)
open Common.Gains (counted)
open Graupel.Proof.Two
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Mixed (mixed part)
open Graupel.Proof.Sign (phi eCell)

/-- The bound over gains. rows and low are the terms on the table and on the evaluation and the lock. -/
def gained (N : ℕ) (outer ε rows low core : ℝ) (v : Gains) (x e : ℕ → ℕ → ℝ) (M : ℕ) : ℝ :=
  outer + 1 / 2 ^ 257 + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ) +
    (√(Up.Held.Z1 N 0 (ε + 2 ^ (-194 : ℝ)) 4096 (splitFactor * (rows + proved.eK + (√(Sign.eb caps (atSign v M) + low +
      phi ^ caps.tries * (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * core) ^ (1 - 1 / 450 : ℝ) + proved.est)) +
      Sign.xb caps (atSign v M)) ^ 2)) + ea caps engine.toEngine (atWide v M) (shifted e M) (sentWide M)) +
      xa caps engine.toEngine (atWide v M) (shifted x M) (sentWide M)) ^ 2
variable {N : ℕ} {p outer ε rows low all c δ : ℝ} (one : p ≤ 1) (o : 0 ≤ outer) (most : N ≤ 128) (pos : 0 ≤ ε) (r : 0 ≤ rows)
  (l : 0 ≤ low) (sum : all = rows + low) (c0 : 0 ≤ c)
include one o most pos r l sum c0
set_option exponentiation.threshold 600 in
theorem classical_fold {qH M : ℕ} (small : calls qH M ≤ 2 ^ 256 → 0 ≤ δ ∧ δ ≤ 1 / 2 ^ 197)
    (main : p ≤ gained N outer ε rows low (c + δ) (Gains.counted qH) (fun _ _ => 0) (fun k n => (Gains.counted qH).factor k n (2 ^ 512)) M) :
    p ≤ bound (calls qH M) ε outer all c := by
  have j := rejection_nonneg c0
  have n0 := calls_nonneg qH M
  subst sum
  unfold bound
  rcases le_total (2 ^ 256) (calls qH M) with top | top
  · refine one.trans ((one_le_rpow ?_ (by norm_num)).trans (le_add_of_nonneg_left (by linarith)))
    have : 2 ≤ calls qH M / 2 ^ 255 := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  obtain ⟨e0, out⟩ := counted_outside qH M top
  obtain ⟨x0, b0, ins⟩ := counted_inside qH M
  obtain ⟨s0, s1⟩ := small top
  have j' := LastMessage.rejection_le c0 s0 s1
  have g0 := gate_nonneg (add_nonneg c0 s0)
  have k0 : 0 ≤ proved.eK := rpow_nonneg zero_le_two _
  rw [gained, xa_eq, Up.Held.Z1, ← mul_assoc _ splitFactor, x0, add_zero, sq_sqrt (by linarith)] at main
  generalize phi ^ caps.tries * _ = g at main g0 j'
  generalize hZ : _ + proved.eK + _ = Z at main
  have Z0 : 0 ≤ Z := by linarith
  have p0 : 0 ≤ exp (Flood.lnR N 0) * splitFactor * Z := mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) Z0
  have p' : (exp (Flood.lnR N 0) * splitFactor * Z) ^ (1 - 1 / 4096 : ℝ) ≤ (1.048 * Z) ^ (4095 / 4096 : ℝ) := by
    rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num]
    exact rpow_le_rpow p0 (mul_le_mul_of_nonneg_right (flood_le most) Z0) (by norm_num)
  have p1 := rpow_nonneg p0 (1 - 1 / 4096); have p2 := rpow_nonneg zero_le_two (-194 : ℝ)
  rw [show (Gains.counted qH).hideX _ _ _ = 0 from rfl, add_zero, add_zero,
    sq_sqrt (add_nonneg (add_nonneg (add_nonneg pos p2) p1) e0)] at main
  generalize (exp (Flood.lnR N 0) * splitFactor * Z) ^ (1 - 1 / 4096 : ℝ) = u at main p'
  generalize ea _ _ _ _ _ = w at main out
  refine (fold (δ := calls qH M / 2 ^ 257 + 1 / 2 ^ 193) (c := 1.048) (θ := 4095 / 4096) one (add_nonneg o pos) (by linarith) Z0
    (by norm_num) (by norm_num) (by norm_num) ?_).trans (add_le_add_right (rpow_le_rpow (by linarith) ?_ (by norm_num)) _)
  all_goals linarith
set_option exponentiation.threshold 600 in
theorem quantum_fold {q d h M : ℕ} (small : d * q + calls (q + h) M ≤ 2 ^ 250 → 0 ≤ δ ∧ δ ≤ 1 / 2 ^ 197)
    (main : p ≤ gained N outer ε rows low (c + δ) (mixed q d h) (Proof.Mixed.part q d h) (fun _ _ => 0) M) :
    p ≤ quantumBound (d * q + calls (q + h) M) ε outer all c := by
  have j := rejection_nonneg c0
  subst sum
  rcases le_total (2 ^ 250) (d * q + calls (q + h) M) with top | top
  · refine one.trans (le_add_of_nonneg_of_le o (one_le_pow₀ ?_))
    exact le_add_of_nonneg_of_le (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ((one_le_div (by positivity)).2 top)
  obtain ⟨δ0, δ1⟩ := small top
  have j' := LastMessage.rejection_le c0 δ0 δ1
  have g0 := gate_nonneg (add_nonneg c0 δ0)
  have k0 : 0 ≤ proved.eK := rpow_nonneg zero_le_two _
  obtain ⟨x0, b0, s, s0, ins, ins'⟩ := mixed_inside q d h M
  obtain ⟨x1, e0, t, y, t0, y0, col, out, out'⟩ := mixed_outside q d h M
  unfold gained at main
  rw [Up.Held.Z1, ← mul_assoc _ splitFactor, col] at main
  unfold quantumBound
  generalize phi ^ caps.tries * _ = g at main g0 j'
  generalize Sign.eb _ _ = eb at main b0 ins
  generalize Sign.xb _ _ = xb at main x0 ins'
  generalize ea _ _ _ _ _ = e at main e0 out
  generalize xa _ _ _ _ _ = x at main x1 out'
  have inner := gather (c := rows + proved.eK) (y := 0) (b := eb + low + g) (b' := rows + low + rejection c)
    (by linarith) le_rfl (by linarith) x0 s0 (by linarith) (by linarith) ((add_zero xb).symm ▸ ins')
  rw [zero_pow two_ne_zero, add_zero] at inner
  generalize hZ : _ + proved.eK + _ = Z at main inner
  have Z0 : 0 ≤ Z := by rw [← hZ]; exact add_nonneg (add_nonneg r k0) (sq_nonneg _)
  have p0 : 0 ≤ exp (Flood.lnR N 0) * splitFactor * Z := mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) Z0
  have p' := rpow_le_rpow p0 (mul_le_mul (flood_le most) inner Z0 (by norm_num)) (show 0 ≤ (4095 / 4096 : ℝ) by norm_num)
  have p1 := rpow_nonneg p0 (4095 / 4096)
  rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num] at main
  generalize (exp (Flood.lnR N 0) * splitFactor * Z) ^ (4095 / 4096 : ℝ) = u at main p' p1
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
end Graupel.OneMore
