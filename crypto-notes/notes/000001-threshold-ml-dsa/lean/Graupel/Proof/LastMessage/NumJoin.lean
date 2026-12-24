import Graupel.Proof.LastMessage.NumGains
import Graupel.Proof.Top.NumQuantum
open Graupel.Proof
/-! # Graupel: the closed bounds for the count at the last message -/
noncomputable section
namespace Graupel.LastMessage
open Classical Finset Function Common Common.Threshold Real
open Common (Gains)
open Common.Gains (counted)
open Graupel.Proof.Two
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Mixed (mixed part)
open Graupel.Proof.Sign (phi eCell)

set_option exponentiation.threshold 6000 in
theorem counted_beside (qH M : ℕ) (top : calls qH M ≤ 2 ^ 256) :
    0 ≤ beside (Gains.counted qH) M ∧ beside (Gains.counted qH) M ≤ 1 / 2 ^ 197 := by
  obtain ⟨-, -, -, d⟩ := counts' M
  have a := looping_nonneg (Gains.counted qH) M; have b := counted_looping qH M top
  rw [beside_eq]
  generalize looping _ _ = l at a b
  simp only [Gains.counted, calls, eCell, Nat.cast_pow, Nat.cast_ofNat] at top ⊢
  exact ⟨by positivity, by linarith⟩
set_option exponentiation.threshold 6000 in
theorem mixed_beside (q d h M : ℕ) (top : d * q + calls (q + h) M ≤ 2 ^ 250) :
    0 ≤ beside (mixed q d h) M ∧ beside (mixed q d h) M ≤ 1 / 2 ^ 197 := by
  obtain ⟨-, -, -, k⟩ := counts' M
  have a := looping_nonneg (mixed q d h) M; have b := mixed_looping q d h M top
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  rw [beside_eq]
  generalize looping _ _ = l at a b
  simp only [mixed, Gains.quantum, calls, eCell, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] at top ⊢
  rw [sq_sqrt (by positivity)]
  exact ⟨by positivity, by linarith⟩
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

set_option exponentiation.threshold 600 in
/-- The bound for a classical adversary. -/
theorem classical (en : Ending) (si : Silenced) (A : Adversary F T N) {p outer ε : ℝ} {qH M : ℕ} (one : p ≤ 1) (o : 0 ≤ outer)
    (top' : Above F T N C A p outer) (tn : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : E.Correct ε)
    (b : Bounded F T N A qH M) :
    p ≤ bound (calls qH M) ε outer (machinery F T N C A) (2 ^ (1.21 : ℝ) * advForgery F T N C A) := by
  have gains : (Gains.counted qH).Bounds Move.isOracle A := (Hop.Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1
  have main := le_gained F T N C A en si top' tn most few pos right gains ((Commit.parted _ _ _ _ _).1 A _ gains)
    (fun x => (b x).2) (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    fun k n => ⟨le_rfl, by
      have := pairs_nonneg (k * qH + n); push_cast at this; simp only [Gains.counted]; positivity⟩
  have r := rows_nonneg F T N C A; have l := low_nonneg F T N C A
  have c := core_nonneg F T N C A
  have j := rejection_nonneg c
  have n0 := calls_nonneg qH M
  unfold bound machinery
  rcases le_total (2 ^ 256) (calls qH M) with top | top
  · refine one.trans ((one_le_rpow ?_ (by norm_num)).trans (le_add_of_nonneg_left (by linarith)))
    have : 2 ≤ calls qH M / 2 ^ 255 := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  obtain ⟨e0, out⟩ := counted_outside qH M top
  obtain ⟨x0, b0, ins⟩ := counted_inside qH M
  obtain ⟨s0, s1⟩ := counted_beside qH M top
  have j' := rejection_le c s0 s1
  have g0 := gate_nonneg (add_nonneg c s0)
  have k0 : 0 ≤ proved.eK := rpow_nonneg zero_le_two _
  rw [gained, xa_eq, Up.Held.Z1, Z2_eq, ← mul_assoc _ splitFactor, x0, add_zero, sq_sqrt (by linarith)] at main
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
/-- The bound for a quantum adversary. -/
theorem quantum (en : Ending) (si : Silenced) (B : QuantumAdversary F T N) {p outer ε : ℝ} {q d h M : ℕ} (one : p ≤ 1)
    (o : 0 ≤ outer) (top' : Above F T N C B.shadow p outer) (tn : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε)
    (right : E.Correct ε) (caps' : B.Caps Move.isOracle 1 q d h) (sends : ∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) :
    let A : Adversary F T N := B.shadow
    p ≤ quantumBound (d * q + calls (q + h) M) ε outer (machinery F T N C A) (2 ^ (1.21 : ℝ) * advForgery F T N C A) := by
  intro A
  have main := le_gained F T N C A en si top' tn most few pos right (Mixed.meets _ _ _ _ _ B q d h caps').1
    (Mixed.meets _ _ _ _ _ B q d h caps').2 sends
    (fun _ _ _ _ _ => by simp only [mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
  have r := rows_nonneg F T N C A; have l := low_nonneg F T N C A
  have c := core_nonneg F T N C A
  have j := rejection_nonneg c
  rcases le_total (2 ^ 250) (d * q + calls (q + h) M) with top | top
  · refine one.trans (le_add_of_nonneg_of_le o (one_le_pow₀ ?_))
    exact le_add_of_nonneg_of_le (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ((one_le_div (by positivity)).2 top)
  obtain ⟨δ0, δ1⟩ := mixed_beside q d h M top
  have j' := rejection_le c δ0 δ1
  have g0 := gate_nonneg (add_nonneg c δ0)
  have k0 : 0 ≤ proved.eK := rpow_nonneg zero_le_two _
  obtain ⟨x0, b0, s, s0, ins, ins'⟩ := mixed_inside q d h M
  obtain ⟨x1, e0, t, y, t0, y0, col, out, out'⟩ := mixed_outside q d h M
  unfold gained at main
  rw [Up.Held.Z1, Z2_eq, ← mul_assoc _ splitFactor, col] at main
  unfold quantumBound machinery
  generalize phi ^ caps.tries * _ = g at main g0 j'
  generalize Sign.eb _ _ = eb at main b0 ins
  generalize Sign.xb _ _ = xb at main x0 ins'
  generalize ea _ _ _ _ _ = e at main e0 out
  generalize xa _ _ _ _ _ = x at main x1 out'
  have low := gather (c := advOpening F T N C A + advCircular F T N C A + proved.eK) (y := 0)
    (b := eb + (advLock F T N C A + advGenerator F T N C A) + g) (b' := advOpening F T N C A + advCircular F T N C A +
      advGenerator F T N C A + advLock F T N C A + rejection (2 ^ (1.21 : ℝ) * advForgery F T N C A))
    (by linarith) le_rfl (by linarith) x0 s0 (by linarith) (by linarith) ((add_zero xb).symm ▸ ins')
  rw [zero_pow two_ne_zero, add_zero] at low
  generalize hZ : _ + proved.eK + _ = Z at main low
  have Z0 : 0 ≤ Z := by rw [← hZ]; exact add_nonneg (add_nonneg r k0) (sq_nonneg _)
  have p0 : 0 ≤ exp (Flood.lnR N 0) * splitFactor * Z := mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) Z0
  have p' := rpow_le_rpow p0 (mul_le_mul (flood_le most) low Z0 (by norm_num)) (show 0 ≤ (4095 / 4096 : ℝ) by norm_num)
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
end Graupel.LastMessage
