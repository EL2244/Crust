import Graupel.Keygen.Quantum.Statement.Late
import Graupel.Keygen.Quantum.Statement.Early
import Graupel.Keygen.Whole.Proof.Figures
import MoulinUnaided.Proof.EngineWire.Real
import Mathlib.Analysis.Real.Pi.Bounds
/-! # The terms in numbers -/
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum
open Common Real

theorem Ideal.figure : Ideal.Figure := by
  have a := Whole.Figure.up 137 (x := 0.74) (by norm_num) (by norm_num)
  have b := Whole.Figure.up 134 (x := 0.12) (by norm_num) (by norm_num)
  have c := Whole.Figure.up 139 (x := 0.1) (by norm_num) (by norm_num)
  have d := Whole.Figure.low 131 (x := 0.5) (by norm_num)
  unfold Ideal.Figure Ideal.checks
  norm_num [Checks.P'] at a b c d ⊢
  linarith
variable {q d k n : ℕ} (q1 : q ≤ 2 ^ 128) (d1 : d ≤ 2 ^ 64) (k1 : k ≤ 2 ^ 90 + 2 ^ 80) (n1 : n ≤ 2 ^ 80)
include q1 d1 in
theorem hide_le : (Gains.quantum q d k).hideX 1 0 (1 / 2 ^ 512) ≤ 1 / 2 ^ 159 := by
  have a : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast q1
  have b : (d : ℝ) ≤ 2 ^ 64 := by exact_mod_cast d1
  have c : √(((1 : ℕ) : ℝ) * d * q * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 160 :=
    sqrt_le_iff.2 ⟨by positivity, le_trans (by push_cast; gcongr) (by norm_num : (1 : ℝ) * 2 ^ 64 * 2 ^ 128 * (1 / 2 ^ 512) ≤ _)⟩
  show 2 * √_ ≤ _
  linarith [show (2 : ℝ) * (1 / 2 ^ 160) = 1 / 2 ^ 159 by norm_num]
include q1 d1 k1 in
theorem range_le : smallRange q d k (2 ^ 512) ≤ 0.98 / 2 ^ 91 := by
  have a : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast q1
  have b : (d : ℝ) ≤ 2 ^ 64 := by exact_mod_cast d1
  have c : (k : ℝ) ≤ 2 ^ 90 + 2 ^ 80 := by exact_mod_cast k1
  have x : √(3 * (2 * q + k) / ((2 ^ 512 : ℕ) : ℝ)) ≤ 2.45 / 2 ^ 192 := sqrt_le_iff.2 ⟨by positivity, le_trans (by rw [Nat.cast_pow, Nat.cast_ofNat]; gcongr)
    (by norm_num : (3 * (2 * 2 ^ 128 + (2 ^ 90 + 2 ^ 80)) / 2 ^ 512 : ℝ) ≤ _)⟩
  have y : √((d : ℝ) * q) ≤ 2 ^ 96 := sqrt_le_iff.2 ⟨by positivity, le_trans (by gcongr) (by norm_num : (2 ^ 64 * 2 ^ 128 : ℝ) ≤ _)⟩
  have p := pi_lt_d2.le
  exact le_trans (by unfold smallRange; gcongr)
    (by norm_num : (2 * 3.15 * (2.45 / 2 ^ 192) * (2 * 2 ^ 96 + (2 ^ 90 + 2 ^ 80)) : ℝ) ≤ _)
include q1 d1 k1 n1 in
theorem collide_le : (Gains.quantum q d k).collide 1 n (1 / 2 ^ 512) ≤ 0.6 / 2 ^ 162 := by
  have a : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast q1
  have b : (d : ℝ) ≤ 2 ^ 64 := by exact_mod_cast d1
  have c : (k : ℝ) ≤ 2 ^ 90 + 2 ^ 80 := by exact_mod_cast k1
  have e : (n : ℝ) ≤ 2 ^ 80 := by exact_mod_cast n1
  have x : √(2 * ((d : ℝ) + k) * (q + k)) ≤ 1.42 * 2 ^ 109 := sqrt_le_iff.2 ⟨by positivity, le_trans (by gcongr)
    (by norm_num : (2 * (2 ^ 64 + (2 ^ 90 + 2 ^ 80)) * (2 ^ 128 + (2 ^ 90 + 2 ^ 80)) : ℝ) ≤ _)⟩
  simp only [Gains.quantum, Nat.cast_one, mul_one, one_mul, show max (2 - 1 : ℝ) 0 = 1 by norm_num]
  exact le_trans (by gcongr) (by norm_num :
    ((2 * (1.42 * 2 ^ 109) + 2 ^ 80) ^ 2 * ((2 ^ 128 + (2 ^ 90 + 2 ^ 80) + 2 ^ 80) * (1 / 2 ^ 512)) : ℝ) ≤ _)
include k1 in
theorem small_le : (Gains.quantum q d k).hideE 1 0 (1 / 2 ^ 512) ≤ 1 / 2 ^ 300 := by
  have c : (k : ℝ) ≤ 2 ^ 90 + 2 ^ 80 := by exact_mod_cast k1
  simp only [Gains.quantum, Nat.cast_one, one_mul, Nat.cast_zero, zero_add]
  exact (mul_le_mul_of_nonneg_right c (by positivity)).trans (by norm_num)
theorem Late.figure : Late.Figure := fun q d h M q1 d1 h1 m1 => by
  have k1 : h + 9216 * M + 4 ≤ 2 ^ 90 + 2 ^ 80 := by omega
  have a := collide_le (n := 256 * M) q1 d1 k1 (by omega)
  have b := small_le (q := q) (d := d) k1
  have c : (128 * M / 2 ^ 256 : ℝ) ≤ 1 / 2 ^ 180 := by
    have : (M : ℝ) ≤ 2 ^ 64 := by exact_mod_cast m1
    exact le_trans (by gcongr) (by norm_num : (128 * 2 ^ 64 / 2 ^ 256 : ℝ) ≤ _)
  exact ⟨(add_le_add (hide_le q1 d1) (range_le q1 d1 k1)).trans (by norm_num), (add_le_add (add_le_add c b) a).trans (by norm_num)⟩
open MoulinUnaided.EngineWire in
theorem Early.figure : Early.Figure := fun G Γ q d h m q1 d1 h1 m1 => by
  have k1 : h + 2 * (4 * m) * (128 + 2) ≤ 2 ^ 90 + 2 ^ 80 := by omega
  have a := collide_le (n := 4 * m * (128 + 2)) q1 d1 k1 (by omega)
  have b := small_le (q := q) (d := d) k1
  have n1 : ((4 * m : ℕ) : ℝ) ≤ 2 ^ 66 := by exact_mod_cast (by omega : 4 * m ≤ 2 ^ 66)
  have e : (Gains.quantum q d (h + 2 * (4 * m) * (128 + 2))).freshE 1 0 (4 * m) (1 / 2 ^ 512) ≤ 1 / 2 ^ 300 := by
    have u : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast q1
    have v : ((h + 2 * (4 * m) * (128 + 2) : ℕ) : ℝ) ≤ 2 ^ 90 + 2 ^ 80 := by exact_mod_cast k1
    simp only [Gains.quantum, Nat.cast_one, one_mul, Nat.cast_zero, zero_add]
    exact le_trans (by gcongr) (by norm_num : ((2 ^ 128 + (2 ^ 90 + 2 ^ 80)) * 2 ^ 66 * (1 / 2 ^ 512) : ℝ) ≤ _)
  have x : (Gains.quantum q d (h + 2 * (4 * m) * (128 + 2))).freshX 1 0 (4 * m) (1 / 2 ^ 512) ≤ 1 / 2 ^ 150 :=
    sqrt_le_iff.2 ⟨by positivity, e.trans (by norm_num)⟩
  have y := hide_le (k := h + 2 * (4 * m) * (128 + 2)) q1 d1
  have r := range_le q1 d1 k1
  have c : ((4 * m : ℕ) : ℝ) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 300 := le_trans (by gcongr) (by norm_num : ((2 ^ 66) ^ 2 / 2 ^ 512 : ℝ) ≤ _)
  simp only [Tosses.Lifted.root, Tosses.Lifted.extra, Tosses.Lifted.gains, card_piece, Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨(add_le_add (add_le_add y r) x).trans (by norm_num), (add_le_add (add_le_add (add_le_add b e) a) c).trans (by norm_num)⟩
end Graupel.Keygen.Quantum
