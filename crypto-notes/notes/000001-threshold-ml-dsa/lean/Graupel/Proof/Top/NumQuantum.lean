import Graupel.Proof.MixedAll
import Graupel.Proof.Top.NumJoin
import Graupel.Statement.Quantum
open Graupel.Proof Graupel.Proof.Mixed
/-! # Graupel: the closed bound for a quantum adversary -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold Real
open Graupel.Proof.Two
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Mixed (mixed part)
open Graupel.Proof.Sign (phi eCell eTau eName eSeed eSmooth eApart)

theorem root_le {x y c : ℝ} (c0 : 0 ≤ c) (h : x ≤ c ^ 2 * y) : √x ≤ c * √y :=
  (sqrt_le_sqrt h).trans_eq (by rw [sqrt_mul (sq_nonneg c), sqrt_sq c0])
theorem root_le_self {x y : ℝ} (y0 : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := sqrt_le_iff.2 ⟨y0, h⟩
/-- Terms outside the square move under the root, or beside it. -/
theorem gather {c y b b' x x' : ℝ} (c0 : 0 ≤ c) (y0 : 0 ≤ y) (b0 : 0 ≤ b) (x0 : 0 ≤ x) {s : ℝ} (s0 : 0 ≤ s)
    (hb : b + c ≤ b' + s ^ 2) (b1 : 0 ≤ b') (hx : x + y + s ≤ x') : c + y ^ 2 + (√b + x) ^ 2 ≤ (√b' + x') ^ 2 := by
  have r0 := sqrt_nonneg b; have r1 := sq_sqrt b0
  have t0 := sqrt_nonneg b'; have t1 := sq_sqrt b1
  have u : √(b + c) ≤ √b' + s := root_le_self (by positivity) (by nlinarith)
  have w : √b ≤ √(b + c) := sqrt_le_sqrt (by linarith)
  have z := sq_sqrt (add_nonneg b0 c0)
  have k : (√(b + c) + x + y) ^ 2 ≤ (√b' + x') ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith [mul_nonneg x0 y0, mul_nonneg (sqrt_nonneg (b + c)) y0, mul_le_mul_of_nonneg_right w x0]
variable (q d h M : ℕ)
set_option exponentiation.threshold 6000 in
/-- The terms on oracles in the game with one ideal party. -/
theorem mixed_inside : let D := d * q + calls (q + h) M; let v := atSign (mixed q d h) M
    0 ≤ Sign.xb caps v ∧ 0 ≤ Sign.eb caps v ∧ ∃ s, 0 ≤ s ∧ Sign.eb caps v + proved.eK ≤ s ^ 2 + 1 / 2 ^ 198 ∧
      Sign.xb caps v + s ≤ √(D / 2 ^ 252) := by
  obtain ⟨-, -, -, k⟩ := counts' M
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  have t0 : (0 : ℝ) ≤ nearSign M := Nat.cast_nonneg _
  have x := Flood.two_small (k := 1480) 1480 (by norm_num)
  intro D v
  have n : 2 * q + (nearSign M + 2 * h) + d * q ≤ D := by simp only [D, calls]; push_cast; linarith
  have D0 : 0 ≤ D / 2 ^ 252 := by linarith
  have r := sq_sqrt D0
  simp only [v, xb_eq, eb_eq, mixed, Gains.quantum, proved, eCell, eTau, eName, eSeed, eSmooth, eApart, Lock.mass,
    Nat.cast_pow, Nat.cast_ofNat]
  clear_value D
  refine ⟨by positivity, by positivity, 0.26 * √(D / 2 ^ 252), by positivity, by rw [mul_pow, r]; linarith, ?_⟩
  have small {μ : ℝ} (m : ℕ) (l : 2 ^ m * μ ≤ 1 / 2 ^ 320) :
      √((2 * q + (nearSign M + 2 * h)) * 2 ^ m * μ) ≤ 0.001 * √(D / 2 ^ 252) :=
    root_le (by norm_num) (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left l (by linarith)).trans (by linarith))
  have a1 := small (μ := 1 / 2 ^ 5359) 60 (by norm_num)
  have a2 := small (μ := 16 / 2 ^ 384) 60 (by norm_num)
  have a3 := small (μ := 1 / 2 ^ 512) 64 (by norm_num)
  have a4 := small (μ := 1 / 2 ^ 384) 64 (by norm_num)
  have a5 : √(2 * d * q * (1 / 2 ^ 256)) ≤ 0.36 * √(D / 2 ^ 252) := root_le (by norm_num) (by rw [mul_assoc 2]; linarith)
  linarith [sqrt_nonneg (D / 2 ^ 252)]
set_option exponentiation.threshold 6000 in
/-- The terms on oracles above that game. -/
theorem mixed_outside : let D := d * q + calls (q + h) M; let v := atWide (mixed q d h) M
    let x := xa caps engine.toEngine v (shifted (Mixed.part q d h) M) (sentWide M)
    let e := ea caps engine.toEngine v (shifted (fun _ _ => 0) M) (sentWide M)
    0 ≤ x ∧ 0 ≤ e ∧ ∃ s y, 0 ≤ s ∧ 0 ≤ y ∧ (mixed q d h).collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) = y ^ 2 ∧
      e ≤ s ^ 2 + 1 / 2 ^ 250 ∧ x + y + s ≤ √(D / 2 ^ 316) + D / 2 ^ 250 := by
  obtain ⟨a, b, c, -⟩ := counts' M
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  have t0 : (0 : ℝ) ≤ tests (sentWide M) := Nat.cast_nonneg _
  have m0 : (0 : ℝ) ≤ nearMu M := Nat.cast_nonneg _
  intro D v x e
  have n : 2 * q + 2 * h + 2 * nearSeal M + d * q ≤ D ∧ 2 * q + 2 * h + 2 * nearMu M + d * q ≤ D := by
    simp only [D, calls]; push_cast; constructor <;> linarith
  have D0 : 0 ≤ D / 2 ^ 316 := by linarith [n.2]
  have r := sq_sqrt D0; have r0 := sqrt_nonneg (D / 2 ^ 316)
  have two {u w : ℝ} (u0 : 0 ≤ u) (hu : u ≤ D) (w0 : 0 ≤ w) (hw : w ≤ D) : √(u * w / 2 ^ 512) ≤ D / 2 ^ 256 :=
    root_le_self (by linarith) (by have := mul_le_mul hu hw w0 (u0.trans hu); rw [div_pow]; linarith)
  simp only [x, e, v, xa_eq, ea_eq, show 2 ^ 14 * (M + 2) = nearMu M from rfl, mixed, Gains.quantum, Mixed.part, Mixed.collide,
    Mixed.factor, Nat.cast_one, one_mul, mul_one, show max (2 - 1 : ℝ) 0 = 1 by norm_num, add_zero]
  clear_value D
  rw [max_eq_right (sq_nonneg _)]
  refine ⟨by clear * - q0; positivity, by clear * - q0; positivity, 0.4 * √(D / 2 ^ 316), _, by linarith, ?_, rfl, ?_, ?_⟩
  · clear * - q0; positivity
  · have s1 : √((nearSeal M + h) * (2 ^ 64 / 2 ^ 512)) ≤ 0.01 * √(D / 2 ^ 316) := root_le (by norm_num) (by linarith [n.1])
    have s2 : √(d * q * (2 ^ 64 / 2 ^ 512)) ≤ 0.01 * √(D / 2 ^ 316) := root_le (by norm_num) (by linarith [n.1])
    have s3 := pow_le_pow_left₀ (by clear * - q0; positivity) (show √((nearSeal M + h) * (2 ^ 64 / 2 ^ 512)) +
      2 * √(d * q * (2 ^ 64 / 2 ^ 512)) ≤ 0.03 * √(D / 2 ^ 316) by linarith) 2
    rw [mul_pow, r] at s3 ⊢
    linarith [n.1]
  · have s1 : √(d * q * (2 ^ 64 / 2 ^ 384)) ≤ 0.25 * √(D / 2 ^ 316) := root_le (by norm_num) (by linarith [n.1])
    have s2 : √(2 * d * (2 * q) * (2 * q + (nearSeal M + h)) / 2 ^ 512) ≤ 2 * (D / 2 ^ 256) :=
      (root_le (y := d * q * (2 * q + (nearSeal M + h)) / 2 ^ 512) zero_le_two (le_of_eq (by ring))).trans
        (mul_le_mul_of_nonneg_left (two a0 (by linarith [n.1]) (by linarith) (by linarith [n.1])) zero_le_two)
    have s3 := two (u := nearSeal M + h) (w := 2 * q + (nearSeal M + h)) (by linarith) (by linarith [n.1]) (by linarith)
      (by linarith [n.1])
    have s4 := two (u := d * q) (w := q + (nearMu M + h)) a0 (by linarith [n.1]) (by linarith) (by linarith [n.2])
    have s5 := two (u := nearMu M + h) (w := q + (nearMu M + h)) (by linarith) (by linarith [n.2]) (by linarith)
      (by linarith [n.2])
    rw [mul_one_div, mul_one_div]
    linarith
set_option exponentiation.threshold 600 in
theorem mixed_looping (top : d * q + calls (q + h) M ≤ 2 ^ 250) : looping (mixed q d h) M ≤ 1 / 2 ^ 250 := by
  obtain ⟨-, -, -, k⟩ := counts' M
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  have t0 : (0 : ℝ) ≤ nearSign M := Nat.cast_nonneg _
  rw [looping_eq]
  refine max_le (by positivity) ?_
  simp only [mixed, Gains.quantum, calls, Nat.cast_ofNat, Nat.cast_add] at top ⊢
  have a : √((nearSign M + 2 * h) * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 130 := root_le_self (by positivity) (by linarith)
  have b : √(2 * d * q * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 130 := root_le_self (by positivity) (by rw [mul_assoc 2]; linarith)
  exact (pow_le_pow_left₀ (by positivity) (add_le_add a (mul_le_mul_of_nonneg_left b zero_le_two)) 2).trans (by norm_num)

set_option exponentiation.threshold 600 in
theorem quantum_joined (ou : Outer .opened) (mu : Mus .opened) (mi : Mirrors) (th : Through) (ra : Ranged) : QuantumUnforgeable :=
  fun E F T N C ε B q d h M tn most few pos right caps' sends => by
  intro A
  have main := forge_le_gained F T N C A ou mu mi th ra tn most few pos right (Mixed.meets _ _ _ _ _ B q d h caps').1
    (Mixed.meets _ _ _ _ _ B q d h caps').2 sends
    (fun _ _ _ _ _ => by simp only [mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
  have r := rows_nonneg F T N C A; have l := low_nonneg F T N C A
  have c := core_nonneg F T N C A
  have j := rejection_nonneg c
  rcases le_total (2 ^ 250) (d * q + calls (q + h) M) with top | top
  · refine (forge_le_one F T N C A .opened).trans (le_add_of_nonneg_of_le (outer_nonneg F T N C A .opened) (one_le_pow₀ ?_))
    exact le_add_of_nonneg_of_le (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ((one_le_div (by positivity)).2 top)
  have j' := rejection_le c (looping_nonneg _ M) (mixed_looping q d h M top)
  have g0 := gate_nonneg (add_nonneg c (looping_nonneg (mixed q d h) M))
  have k0 : 0 ≤ proved.eK := rpow_nonneg zero_le_two _
  obtain ⟨x0, b0, s, s0, ins, ins'⟩ := mixed_inside q d h M
  obtain ⟨x1, e0, t, y, t0, y0, col, out, out'⟩ := mixed_outside q d h M
  unfold gained at main
  rw [Up.Held.Z1, Z2_eq, ← mul_assoc _ splitFactor, col] at main
  unfold quantumBound
  generalize phi ^ caps.tries * _ = g at main g0 j'
  generalize Sign.eb _ _ = eb at main b0 ins
  generalize Sign.xb _ _ = xb at main x0 ins'
  generalize ea _ _ _ _ _ = e at main e0 out
  generalize xa _ _ _ _ _ = x at main x1 out'
  have low := gather (c := advOpening F T N C A + advCircular F T N C A + proved.eK) (y := 0)
    (b := eb + (advLock F T N C A + advGenerator F T N C A) + g) (b' := advOpening F T N C A + advCircular F T N C A +
      advGenerator F T N C A + advLock F T N C A + rejection (advForgery F T N C A))
    (by linarith) le_rfl (by linarith) x0 s0 (by linarith) (by linarith) ((add_zero xb).symm ▸ ins')
  rw [zero_pow two_ne_zero, add_zero] at low
  generalize hZ : _ + proved.eK + _ = Z at main low
  have Z0 : 0 ≤ Z := by rw [← hZ]; exact add_nonneg (add_nonneg r k0) (sq_nonneg _)
  have p0 : 0 ≤ exp (Flood.lnR N 0) * splitFactor * Z := mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) Z0
  have p := rpow_le_rpow p0 (mul_le_mul (flood_le most) low Z0 (by norm_num)) (show 0 ≤ (4095 / 4096 : ℝ) by norm_num)
  have p1 := rpow_nonneg p0 (4095 / 4096)
  rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num] at main
  generalize (exp (Flood.lnR N 0) * splitFactor * Z) ^ (4095 / 4096 : ℝ) = u at main p p1
  dsimp only
  generalize (1.048 * _ : ℝ) ^ (4095 / 4096 : ℝ) = u' at p ⊢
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
end Graupel
