import Graupel.Proof.Top.NumSizes
/-! # Graupel: the closed bound for a classical adversary -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold Real
open Common (Gains)
open Common.Gains (counted)
open Graupel.Proof.Two
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Sign (phi eCell eTau eName eSeed eSmooth eApart)

theorem pairs_nonneg (m : ℕ) : 0 ≤ (m : ℝ) * (m - 1) := by
  rcases m with _ | m
  · simp
  · push_cast; rw [add_sub_cancel_right]; positivity
/-- The number of pairs among a calls, where 2 a ≤ n ≤ 2 ^ 256. -/
theorem pairs_le {a n : ℝ} (a0 : 0 ≤ a) (h : 2 * a ≤ n) (top : n ≤ 2 ^ 256) : a * (a - 1) / 2 ≤ n * 2 ^ 253 := by
  have : a * a ≤ (n / 2) * (2 ^ 256 / 2) := mul_le_mul (by linarith) (by linarith) a0 (by linarith)
  linarith
variable (qH M : ℕ)
theorem calls_nonneg : 0 ≤ calls qH M := by unfold calls; positivity
set_option exponentiation.threshold 6000 in
/-- The terms outside the power. -/
theorem counted_outside (top : calls qH M ≤ 2 ^ 256) :
    let e := ea caps engine.toEngine (atWide (Gains.counted qH) M) (shifted (fun k n => (Gains.counted qH).factor k n (2 ^ 512)) M) (sentWide M)
    0 ≤ e ∧ 1 / 2 ^ 257 + (Gains.counted qH).collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ) + 2 ^ (-194 : ℝ) + e ≤
      calls qH M / 2 ^ 257 + 1 / 2 ^ 193 := by
  obtain ⟨a, b, c, -⟩ := counts' M
  have q0 : (0 : ℝ) ≤ qH := qH.cast_nonneg
  have t0 : (0 : ℝ) ≤ tests (sentWide M) := Nat.cast_nonneg _
  have u := pairs_le (a := qH + nearMu M) (n := calls qH M) (add_nonneg q0 (Nat.cast_nonneg _)) (by unfold calls; linarith) top
  have w := pairs_le (a := qH + nearSeal M) (n := calls qH M) (by linarith) (by unfold calls; linarith) top
  have w0 := pairs_nonneg (qH + nearSeal M)
  have s : qH + nearSeal M ≤ calls qH M := by unfold calls; linarith
  have x := Flood.two_small (k := 1248) 1248 (by norm_num)
  have y := Flood.two_small (k := 194) 194 (by norm_num)
  intro e
  simp only [e, ea_eq, show 2 ^ 14 * (M + 2) = nearMu M from rfl, Gains.counted, Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [max_eq_right (mul_nonneg (by linarith) (by norm_num))]
  push_cast at w0
  constructor <;> linarith
set_option exponentiation.threshold 6000 in
/-- The terms on oracles inside the power. -/
theorem counted_inside : Sign.xb caps (atSign (Gains.counted qH) M) = 0 ∧ 0 ≤ Sign.eb caps (atSign (Gains.counted qH) M) ∧
    Sign.eb caps (atSign (Gains.counted qH) M) + proved.eK ≤ 1.25 * calls qH M / 2 ^ 256 + 1 / 2 ^ 198 := by
  obtain ⟨-, -, -, d⟩ := counts' M
  have q0 : (0 : ℝ) ≤ qH := qH.cast_nonneg
  have t0 : (0 : ℝ) ≤ nearSign M := Nat.cast_nonneg _
  have x := Flood.two_small (k := 1480) 1480 (by norm_num)
  have m0 : (0 : ℝ) ≤ M := M.cast_nonneg
  simp only [xb_eq, eb_eq, Gains.counted, proved, calls, eCell, eTau, eName, eSeed, eSmooth, eApart, Lock.mass, Nat.cast_pow,
    Nat.cast_ofNat]
  refine ⟨by simp, by positivity, by linarith⟩
set_option exponentiation.threshold 600 in
theorem counted_looping (top : calls qH M ≤ 2 ^ 256) : looping (Gains.counted qH) M ≤ 1 / 2 ^ 250 := by
  obtain ⟨-, -, -, d⟩ := counts' M
  rw [looping_eq]
  refine max_le (by positivity) ?_
  simp only [Gains.counted, calls, Nat.cast_ofNat] at top ⊢
  linarith
theorem gate_nonneg {core : ℝ} (c : 0 ≤ core) : 0 ≤ phi ^ caps.tries *
    (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * core) ^ (1 - 1 / 450 : ℝ) + proved.est) := by
  have k : 0 ≤ keyTestRate⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have : 0 ≤ phi := by unfold phi; positivity
  simp only [proved]; positivity

set_option exponentiation.threshold 600 in
theorem joined : Joined := fun ou mu mi th ra E F T N C ε A qH M tn most few pos right b => by
  have gains : (Gains.counted qH).Bounds Move.isOracle A := (Hop.Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1
  have main := forge_le_gained F T N C A ou mu mi th ra tn most few pos right gains ((Proof.Commit.parted _ _ _ _ _).1 A _ gains)
    (fun x => (b x).2) (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    fun k n => ⟨le_rfl, by
      have := pairs_nonneg (k * qH + n); push_cast at this; simp only [Gains.counted]; positivity⟩
  have one := forge_le_one F T N C A .opened
  have o := outer_nonneg F T N C A .opened; have r := rows_nonneg F T N C A; have l := low_nonneg F T N C A
  have c := core_nonneg F T N C A
  have j := rejection_nonneg c
  have n0 := calls_nonneg qH M
  unfold bound
  rcases le_total (2 ^ 256) (calls qH M) with top | top
  · refine one.trans ((one_le_rpow ?_ (by norm_num)).trans (le_add_of_nonneg_left (by linarith)))
    have : 2 ≤ calls qH M / 2 ^ 255 := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  obtain ⟨e0, out⟩ := counted_outside qH M top
  obtain ⟨x0, b0, ins⟩ := counted_inside qH M
  have j' := rejection_le c (looping_nonneg _ M) (counted_looping qH M top)
  have g0 := gate_nonneg (add_nonneg c (looping_nonneg (Gains.counted qH) M))
  have k0 : 0 ≤ proved.eK := rpow_nonneg zero_le_two _
  rw [gained, xa_eq, Up.Held.Z1, Z2_eq, ← mul_assoc _ splitFactor, x0, add_zero, sq_sqrt (by linarith)] at main
  generalize phi ^ caps.tries * _ = g at main g0 j'
  generalize hZ : _ + proved.eK + _ = Z at main
  have Z0 : 0 ≤ Z := by linarith
  have p0 : 0 ≤ exp (Flood.lnR N 0) * splitFactor * Z := mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) Z0
  have p : (exp (Flood.lnR N 0) * splitFactor * Z) ^ (1 - 1 / 4096 : ℝ) ≤ (1.048 * Z) ^ (4095 / 4096 : ℝ) := by
    rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num]
    exact rpow_le_rpow p0 (mul_le_mul_of_nonneg_right (flood_le most) Z0) (by norm_num)
  have p1 := rpow_nonneg p0 (1 - 1 / 4096); have p2 := rpow_nonneg zero_le_two (-194 : ℝ)
  rw [show (Gains.counted qH).hideX _ _ _ = 0 from rfl, add_zero, add_zero,
    sq_sqrt (add_nonneg (add_nonneg (add_nonneg pos p2) p1) e0)] at main
  generalize (exp (Flood.lnR N 0) * splitFactor * Z) ^ (1 - 1 / 4096 : ℝ) = u at main p
  generalize ea _ _ _ _ _ = w at main out
  refine (fold (δ := calls qH M / 2 ^ 257 + 1 / 2 ^ 193) (c := 1.048) (θ := 4095 / 4096) one (add_nonneg o pos) (by linarith) Z0
    (by norm_num) (by norm_num) (by norm_num) ?_).trans (add_le_add_right (rpow_le_rpow (by linarith) ?_ (by norm_num)) _)
  all_goals linarith
end Graupel
