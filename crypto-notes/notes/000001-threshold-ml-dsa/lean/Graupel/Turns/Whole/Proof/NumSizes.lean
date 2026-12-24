import Graupel.Proof.LastMessage.NumJoin
import Graupel.Turns.Whole.Proof.TopPlan
/-! # Graupel with tokens: the sizes of the terms on oracles -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Finset Function Common Common.Threshold Real
open Graupel.Proof Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Mixed (mixed part)
open Graupel.Proof.Sign (phi eCell eTau eName eSeed eSmooth eApart)
open Graupel.Proof.Sign.Tokens (eToken eMask flag eb xb)

/-- The gains at Graupel's ideal signer, below the layer toTokens. -/
def atSign (v : Gains) (M : ℕ) : Gains := ((Graupel.atSign v M).under (max · 1) 0).under id (tests (sentWide M) + 6)
def nearSign (M : ℕ) : ℕ := Sign.own caps + 1 * (tests (sentWide M) + 6) + 1 * 0 + 1 * (133 * (tests (sentWide M) + 4)) +
  1 * (3 * (tests (sentWide M) + 2)) + 1 * (3 * tests (sentWide M)) + 2 * (32 * (sentWide M + 2)) + 2 * ownWide M
def looping (v : Gains) (M : ℕ) : ℝ := max 0 ((atSign v M).search 1 (Sign.own caps) (1 / 2 ^ 512))
/-- The small terms beside the key-only forger's advantage. -/
def beside (v : Gains) (M : ℕ) : ℝ := 3 * (atSign v M).freshE 1 (Sign.own caps) caps.tries eCell +
  2 ^ 14 * (atSign v M).freshX 1 (Sign.own caps) caps.tries eCell ^ 2 + (looping v M + 1 / 2 ^ 198)
theorem counts (M : ℕ) : 2 * nearMu M ≤ 2 ^ 22 * M + 2 ^ 66 ∧ 2 * nearSeal M ≤ 2 ^ 22 * M + 2 ^ 66 ∧
    tests (sentWide M) ≤ nearSeal M ∧ nearSign M ≤ 2 ^ 22 * M + 2 ^ 66 := by
  simp only [nearMu, nearSeal, nearSign, tests, Up.own, Sign.own, caps, sentWide, ownWide]; omega
theorem counts' (M : ℕ) : 2 * (nearMu M : ℝ) ≤ 2 ^ 22 * M + 2 ^ 66 ∧ 2 * (nearSeal M : ℝ) ≤ 2 ^ 22 * M + 2 ^ 66 ∧
    (tests (sentWide M) : ℝ) ≤ nearSeal M ∧ (nearSign M : ℝ) ≤ 2 ^ 22 * M + 2 ^ 66 := by exact_mod_cast counts M
section
variable (v : Gains) (M : ℕ)
theorem xb_eq : xb caps (atSign v M) = v.freshX 2 (nearSign M) (2 ^ 60) eCell +
    2 * v.freshX 2 (nearSign M) (2 ^ 60) Lock.mass +
    (2 * v.freshX 2 (nearSign M) (2 ^ 64) eTau + v.freshX 2 (nearSign M) (2 ^ 64) eName) := rfl
theorem eb_eq : eb caps (atSign v M) = v.freshE 2 (nearSign M) (2 ^ 60) eCell +
    2 * v.freshE 2 (nearSign M) (2 ^ 60) Lock.mass + ((2 ^ 60 : ℕ) + (2 ^ 60 : ℕ)) * Sign.eSeed +
    (2 * v.freshE 2 (nearSign M) (2 ^ 64) eTau + v.freshE 2 (nearSign M) (2 ^ 64) eName) + (2 * eSmooth + eApart) := rfl
theorem looping_nonneg : 0 ≤ looping v M := le_max_left ..
theorem looping_eq : looping v M = max 0 (v.search 2 (nearSign M) (1 / 2 ^ 512)) := rfl
theorem beside_eq : beside v M = 3 * v.freshE 2 (nearSign M) (2 ^ 60) eCell +
    2 ^ 14 * v.freshX 2 (nearSign M) (2 ^ 60) eCell ^ 2 + (looping v M + 1 / 2 ^ 198) := rfl
end
set_option exponentiation.threshold 9000 in
/-- The price of tokens at the cap on attempts. -/
theorem tokens_le : 0 ≤ eMask ∧ 0 ≤ (caps.tries : ℝ) * eToken ∧ caps.tries * eToken + eMask ≤ 2 ^ (-131.9 : ℝ) := by
  have two := Flood.le_two (x := -131.9) (-132) 1 10 1.07 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by unfold eMask; positivity, by unfold eToken; positivity, le_trans ?_ two⟩
  norm_num [caps, eToken, eMask]

section
variable (qH M : ℕ)
theorem calls_nonneg : 0 ≤ calls qH M := by unfold calls; positivity
theorem pairs_sq {a n : ℝ} (a0 : 0 ≤ a) (h : 2 * a ≤ n) : a * (a - 1) / 2 ≤ n ^ 2 / 8 := by nlinarith
set_option exponentiation.threshold 6000 in
/-- The terms outside the power. -/
theorem counted_outside :
    let e := ea caps engine.toEngine (atWide (Gains.counted qH) M) (shifted (fun k n => (Gains.counted qH).factor k n (2 ^ 512)) M) (sentWide M)
    0 ≤ e ∧ 1 / 2 ^ 257 + (Gains.counted qH).collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ) + 2 ^ (-194 : ℝ) + e ≤
      calls qH M ^ 2 / 2 ^ 514 + calls qH M / 2 ^ 320 + 1 / 2 ^ 193 := by
  obtain ⟨a, b, c, -⟩ := counts' M
  have q0 : (0 : ℝ) ≤ qH := qH.cast_nonneg
  have t0 : (0 : ℝ) ≤ tests (sentWide M) := Nat.cast_nonneg _
  have u := pairs_sq (a := qH + nearMu M) (n := calls qH M) (add_nonneg q0 (Nat.cast_nonneg _)) (by unfold calls; linarith)
  have w := pairs_sq (a := qH + nearSeal M) (n := calls qH M) (by linarith) (by unfold calls; linarith)
  have w0 := pairs_nonneg (qH + nearSeal M)
  have s : 2 * (qH + nearSeal M) ≤ calls qH M := by unfold calls; linarith
  have x := Flood.two_small (k := 1248) 1248 (by norm_num)
  have y := Flood.two_small (k := 194) 194 (by norm_num)
  intro e
  simp only [e, ea_eq, show 2 ^ 14 * (M + 2) = nearMu M from rfl, Gains.counted, Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [max_eq_right (mul_nonneg (by linarith) (by norm_num))]
  push_cast at w0
  constructor <;> linarith
set_option exponentiation.threshold 6000 in
/-- The terms on oracles inside the power. -/
theorem counted_inside : xb caps (atSign (Gains.counted qH) M) = 0 ∧ 0 ≤ eb caps (atSign (Gains.counted qH) M) ∧
    eb caps (atSign (Gains.counted qH) M) + proved.eK ≤ calls qH M / 2 ^ 318 + 1 / 2 ^ 194 := by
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
end
section
variable (q d h M : ℕ)
set_option exponentiation.threshold 6000 in
/-- The terms on oracles in the game with one ideal party. -/
theorem mixed_inside : let D := d * q + calls (q + h) M; let v := atSign (mixed q d h) M
    0 ≤ xb caps v ∧ 0 ≤ eb caps v ∧ ∃ s, 0 ≤ s ∧ eb caps v + proved.eK ≤ s ^ 2 + 1 / 2 ^ 194 ∧
      xb caps v + s ≤ √(D / 2 ^ 315) := by
  obtain ⟨-, -, -, k⟩ := counts' M
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  have t0 : (0 : ℝ) ≤ nearSign M := Nat.cast_nonneg _
  have x := Flood.two_small (k := 1480) 1480 (by norm_num)
  intro D v
  have n : 2 * q + (nearSign M + 2 * h) ≤ D := by simp only [D, calls]; push_cast; linarith
  have D0 : 0 ≤ D / 2 ^ 315 := by linarith
  have r := sq_sqrt D0
  simp only [v, xb_eq, eb_eq, mixed, Gains.quantum, proved, eCell, eTau, eName, eSeed, eSmooth, eApart, Lock.mass,
    Nat.cast_pow, Nat.cast_ofNat]
  clear_value D
  refine ⟨by positivity, by positivity, 0.31 * √(D / 2 ^ 315), by positivity, by rw [mul_pow, r]; linarith, ?_⟩
  have small {μ : ℝ} (c : ℝ) (m : ℕ) (c0 : 0 ≤ c) (l : 2 ^ m * μ ≤ c ^ 2 / 2 ^ 315) :
      √((2 * q + (nearSign M + 2 * h)) * 2 ^ m * μ) ≤ c * √(D / 2 ^ 315) :=
    root_le c0 (by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left l (by linarith)).trans
        ((mul_le_mul_of_nonneg_right n (by positivity)).trans_eq (by ring)))
  have a1 := small (μ := 1 / 2 ^ 5359) 0.001 60 (by norm_num) (by norm_num)
  have a2 := small (μ := 16 / 2 ^ 384) 0.177 60 (by norm_num) (by norm_num)
  have a3 := small (μ := 1 / 2 ^ 512) 0.001 64 (by norm_num) (by norm_num)
  have a4 := small (μ := 1 / 2 ^ 384) 0.177 64 (by norm_num) (by norm_num)
  linarith [sqrt_nonneg (D / 2 ^ 315)]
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

end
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
end Graupel.Turns.Whole
