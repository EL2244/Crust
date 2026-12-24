import Graupel.Adaptive.Quantum.Proof.Numbers
/-! # Across resharing, with calls in superposition: the sizes of the terms on oracles below front -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Num
open Common Graupel.Adaptive Graupel.Proof Real
open Graupel.Proof.Sign (eCell eTau eName eSeed eSmooth eApart)
open Graupel.Falls.Signer.Steady (below beside beyond within)

/-- The gains below front, below imitate and at the ideal signer, if front makes w calls of its own that answer as oracles
and m other calls. -/
def atWide (v : Gains) (w : ℕ) : Gains := v.under (max · 1) w
def atSums (v : Gains) (w m : ℕ) : Gains := (atWide v w).under (max · 2) (300 * m + 3)
def atSign (v : Gains) (w m : ℕ) : Gains := (atSums v w m).under (max · 1) (35 * (3 * m) + 3)
/-- The messages to the ideal signer, and the calls besides the adversary's own at the places where gains are read. -/
def sent (m : ℕ) : ℕ := 129 * (3 * m)
def nearSign (w m n : ℕ) : ℕ := n + 1 * (35 * (3 * m) + 3) + 1 * (300 * m + 3) + 2 * w
def far (w m : ℕ) : ℕ := nearSign w m (Sign.own caps + 1 * (128 * sent m))
section
variable (v : Gains) (w m : ℕ)
theorem beyond_eq : beyond (atSign v w m) (sent m) = v.freshX 2 (far w m) (2 ^ 60) eCell + 2 * v.freshX 2 (far w m) (2 ^ 60) Lock.mass +
    v.hideX 2 (nearSign w m 0) eSeed + (2 * v.freshX 2 (far w m) (2 ^ 64) eTau + v.freshX 2 (far w m) (2 ^ 64) eName) := rfl
theorem within_eq : within (atSign v w m) (sent m) = v.freshE 2 (far w m) (2 ^ 60) eCell + 2 * v.freshE 2 (far w m) (2 ^ 60) Lock.mass +
    v.hideE 2 (nearSign w m 0) eSeed + (2 * v.freshE 2 (far w m) (2 ^ 64) eTau + v.freshE 2 (far w m) (2 ^ 64) eName) +
    (2 * eSmooth + eApart) + sent m / 2 ^ 960 := rfl
theorem beside_eq : beside (below (atSign v w m) (sent m)) = 3 * v.freshE 2 (far w m) (2 ^ 60) eCell +
    2 ^ 14 * v.freshX 2 (far w m) (2 ^ 60) eCell ^ 2 + (max 0 (v.search 2 (far w m) (1 / 2 ^ 512)) + 1 / 2 ^ 198) := rfl
end
/-- The terms on oracles above the ideal signer, beside the root and under it. -/
def outsideX (v : Gains) (x : ℕ → ℕ → ℝ) (m : ℕ) : ℝ := v.hideX 1 (56 * m) eSeed +
  (v.hideX 1 (2 ^ 8 * (m + 2)) (2 ^ 64 / 2 ^ 384) + x 1 (2 ^ 8 * (m + 2))) + v.freshX 2 (4 * m) (2 ^ 64) (1 / 2 ^ 505)
def outsideE (v : Gains) (m : ℕ) : ℝ := v.hideE 1 (56 * m) eSeed +
  (v.hideE 1 (2 ^ 8 * (m + 2)) (2 ^ 64 / 2 ^ 384) + 0 + max 0 (v.search 1 (2 ^ 8 * (m + 2)) (2 ^ 64 / 2 ^ 512)) +
    (2 ^ 8 * (m + 2) : ℕ) / 2 ^ 445 + 1 / 2 ^ 250) + v.freshE 2 (4 * m) (2 ^ 64) (1 / 2 ^ 505)
variable {w m M : ℕ} (q d h : ℕ) (hw : w ≤ 2 ^ 28 * M + 3) (hm : m ≤ 2 ^ 23 * M)
include hw hm
theorem sizes : (far w m : ℝ) ≤ 2 ^ 39 * M + 2 ^ 66 ∧ (nearSign w m 0 : ℝ) ≤ 2 ^ 32 * M + 12 ∧ (sent m : ℝ) ≤ 2 ^ 32 * M := by
  have : far w m ≤ 2 ^ 39 * M + 2 ^ 66 ∧ nearSign w m 0 ≤ 2 ^ 32 * M + 12 ∧ sent m ≤ 2 ^ 32 * M := by
    simp only [far, nearSign, sent, Sign.own, caps]; omega
  exact_mod_cast this
set_option exponentiation.threshold 6000 in
/-- The terms on oracles in the game with one ideal signer. -/
theorem inside : let D := d * q + Adaptive.calls (q + h) M; let v := atSign (Mixed.mixed q d h) w m
    0 ≤ beyond v (sent m) ∧ 0 ≤ within v (sent m) ∧ ∃ s, 0 ≤ s ∧ within v (sent m) + Actual.proved.eK ≤ s ^ 2 ∧
      beyond v (sent m) + s ≤ √(D / 2 ^ 252) := by
  obtain ⟨k1, k2, k3⟩ := sizes hw hm
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have M0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  have t0 : (0 : ℝ) ≤ far w m := Nat.cast_nonneg _
  have t1 : (0 : ℝ) ≤ nearSign w m 0 := Nat.cast_nonneg _
  have x := Two.Flood.two_small (k := 1480) 1480 (by norm_num)
  intro D v
  have n : 2 * q + 2 * h + 2 ^ 32 * M + 2 ^ 68 + d * q ≤ D := by simp only [D, Adaptive.calls]; push_cast; linarith
  have D0 : 0 ≤ D / 2 ^ 252 := by linarith
  have r := sq_sqrt D0
  simp only [v, beyond_eq, within_eq, Mixed.mixed, Gains.quantum, Actual.proved, eCell, eTau, eName, eSeed, eSmooth, eApart, Lock.mass,
    Nat.cast_pow, Nat.cast_ofNat]
  clear_value D
  refine ⟨by positivity, by positivity, 0.26 * √(D / 2 ^ 252), by positivity, by rw [mul_pow, r]; linarith, ?_⟩
  have small {μ : ℝ} (k : ℕ) (l : 2 ^ k * μ ≤ 1 / 2 ^ 320) :
      √((2 * q + (far w m + 2 * h)) * 2 ^ k * μ) ≤ 0.001 * √(D / 2 ^ 252) :=
    root_le (by norm_num) (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left l (by linarith)).trans (by linarith))
  have a1 := small (μ := 1 / 2 ^ 5359) 60 (by norm_num)
  have a2 := small (μ := 16 / 2 ^ 384) 60 (by norm_num)
  have a3 := small (μ := 1 / 2 ^ 512) 64 (by norm_num)
  have a4 := small (μ := 1 / 2 ^ 384) 64 (by norm_num)
  have a5 : √(2 * d * q * (1 / 2 ^ 256)) ≤ 0.36 * √(D / 2 ^ 252) := root_le (by norm_num) (by rw [mul_assoc 2]; linarith)
  linarith [sqrt_nonneg (D / 2 ^ 252)]
set_option exponentiation.threshold 6000 in
theorem small_beside (top : d * q + Adaptive.calls (q + h) M ≤ 2 ^ 250) :
    beside (below (atSign (Mixed.mixed q d h) w m) (sent m)) ≤ 1 / 2 ^ 197 := by
  obtain ⟨k1, -, -⟩ := sizes hw hm
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have M0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  have t0 : (0 : ℝ) ≤ far w m := Nat.cast_nonneg _
  rw [beside_eq]
  simp only [Mixed.mixed, Gains.quantum, Adaptive.calls, eCell, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] at top ⊢
  have a : √((far w m + 2 * h) * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 127 := root_le_self (by positivity) (by linarith)
  have b : √(2 * d * q * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 130 := root_le_self (by positivity) (by rw [mul_assoc 2]; linarith)
  have c := pow_le_pow_left₀ (by positivity) (add_le_add a (mul_le_mul_of_nonneg_left b zero_le_two)) 2
  rw [max_eq_right (sq_nonneg _), sq_sqrt (by positivity)]
  linarith
set_option exponentiation.threshold 6000 in
/-- The terms on oracles above that game. -/
theorem outside : let D := d * q + Adaptive.calls (q + h) M; let v := atWide (Mixed.mixed q d h) w
    let x := outsideX v (fun k n => Mixed.part q d h (max k 1) (n + k * w)) m
    let e := outsideE v m
    0 ≤ x ∧ 0 ≤ e ∧ ∃ s y, 0 ≤ s ∧ 0 ≤ y ∧ (Mixed.mixed q d h).collide 1 (2 ^ 15 * (M + 2)) (1 / 2 ^ 512) = y ^ 2 ∧
      e + 1 / 2 ^ 256 ≤ s ^ 2 ∧ x + y + s ≤ √(D / 2 ^ 251) + D / 2 ^ 250 := by
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have M0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  have m1 : (0 : ℝ) ≤ m := m.cast_nonneg
  have m2 : (m : ℝ) ≤ 2 ^ 23 * M := by exact_mod_cast hm
  have w1 : (0 : ℝ) ≤ w := w.cast_nonneg
  have w2 : (w : ℝ) ≤ 2 ^ 28 * M + 3 := by exact_mod_cast hw
  intro D v x e
  have n : 2 * q + 2 * h + 2 ^ 32 * M + 2 ^ 68 + d * q ≤ D := by simp only [D, Adaptive.calls]; push_cast; linarith
  have D0 : 0 ≤ D / 2 ^ 251 := by linarith
  have r := sq_sqrt D0; have r0 := sqrt_nonneg (D / 2 ^ 251)
  have two {u w : ℝ} (u0 : 0 ≤ u) (hu : u ≤ D) (w0 : 0 ≤ w) (hw : w ≤ D) : √(u * w / 2 ^ 512) ≤ D / 2 ^ 256 :=
    root_le_self (by linarith) (by have := mul_le_mul hu hw w0 (u0.trans hu); rw [div_pow]; linarith)
  simp only [x, e, v, atWide, outsideX, outsideE, Gains.under, max_self, show max 2 1 = 2 from rfl, Mixed.mixed, Gains.quantum, Mixed.part,
    Mixed.collide, Mixed.factor, eSeed, Nat.cast_one, one_mul, mul_one, show max (2 - 1 : ℝ) 0 = 1 by norm_num, add_zero]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (2 ^ 8 * (m + 2) + w : ℕ) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (2 ^ 15 * (M + 2) : ℕ) := ⟨_, rfl⟩
  rw [← ht, ← hu]
  push_cast at ht hu ⊢
  have t0 : 0 ≤ t := by linarith
  have u0 : 0 ≤ u := by linarith
  clear_value D
  rw [max_eq_right (sq_nonneg _)]
  refine ⟨by clear * - q0 t0; positivity, by clear * - q0 t0; positivity, 0.18 * √(D / 2 ^ 251), _, by linarith, ?_, rfl, ?_, ?_⟩
  · clear * - q0 u0; positivity
  · have s1 : √((t + h) * (2 ^ 64 / 2 ^ 512)) ≤ 0.001 * √(D / 2 ^ 251) := root_le (by norm_num) (by linarith)
    have s2 : √(d * q * (2 ^ 64 / 2 ^ 512)) ≤ 0.001 * √(D / 2 ^ 251) := root_le (by norm_num) (by linarith)
    have s3 := pow_le_pow_left₀ (by clear * - q0 t0; positivity) (show √((t + h) * (2 ^ 64 / 2 ^ 512)) +
      2 * √(d * q * (2 ^ 64 / 2 ^ 512)) ≤ 0.003 * √(D / 2 ^ 251) by linarith) 2
    rw [mul_pow, r] at s3 ⊢
    linarith
  · have s0 : √(d * q * (1 / 2 ^ 256)) ≤ 0.177 * √(D / 2 ^ 251) := root_le (by norm_num) (by linarith)
    have s1 : √(d * q * (2 ^ 64 / 2 ^ 384)) ≤ 0.001 * √(D / 2 ^ 251) := root_le (by norm_num) (by linarith)
    have s2 : √(2 * d * (2 * q) * (2 * q + (t + h)) / 2 ^ 512) ≤ 2 * (D / 2 ^ 256) :=
      (root_le (y := d * q * (2 * q + (t + h)) / 2 ^ 512) zero_le_two (le_of_eq (by ring))).trans
        (mul_le_mul_of_nonneg_left (two a0 (by linarith) (by linarith) (by linarith)) zero_le_two)
    have s3 := two (u := t + h) (w := 2 * q + (t + h)) (by linarith) (by linarith) (by linarith) (by linarith)
    have s4 := two (u := d * q) (w := q + (u + h)) a0 (by linarith) (by linarith) (by linarith)
    have s5 := two (u := u + h) (w := q + (u + h)) (by linarith) (by linarith) (by linarith) (by linarith)
    have s6 : √((2 * q + (4 * m + 2 * w + 2 * h)) * 2 ^ 64 * (1 / 2 ^ 505)) ≤ 0.001 * √(D / 2 ^ 251) :=
      root_le (by norm_num) (by linarith)
    rw [div_eq_mul_one_div] at s4 s5
    linarith
omit hw hm
theorem big : 1 / 2 ^ 92 ≤ √((d * q + Adaptive.calls (q + h) M) / 2 ^ 252) := le_sqrt_of_sq_le (by
  have : (0 : ℝ) ≤ d * q + (2 * (q + h : ℕ) + 2 ^ 32 * M) := by positivity
  unfold Adaptive.calls; linarith)
set_option exponentiation.threshold 600 in
/-- The two roots gather their terms. X and U are the terms of the upper part, beside the root and under it. -/
theorem closing {p col c ε S rows low core k b x s r all x' e u y r' r'' X U : ℝ} (e0 : 0 ≤ ε) (S0 : 0 ≤ S) (r1 : 0 ≤ rows) (r2 : 0 ≤ low)
    (j : 0 ≤ core) (k0 : 0 ≤ k) (b0 : 0 ≤ b) (x0 : 0 ≤ x) (s0 : 0 ≤ s) (ins : b + k ≤ s ^ 2) (ins' : x + s ≤ r) (big : 1 / 2 ^ 92 ≤ r)
    (inner : S ≤ splitFactor * (rows + k + (√(b + low + core) + x) ^ 2)) (sum : all = rows + low) (y0 : 0 ≤ x') (f0 : 0 ≤ e)
    (u0 : 0 ≤ u) (z0 : 0 ≤ y) (coll : c = y ^ 2) (out : e + 1 / 2 ^ 256 ≤ u ^ 2) (out' : x' + y + u ≤ r' + r'') (X0 : 0 ≤ X) (U0 : 0 ≤ U)
    (wide : p ≤ (√(ε + 1 / 2 ^ 193 + (1.04 * S + 1 / 2 ^ 250) ^ (4095 / 4096 : ℝ) + (U + e)) + (X + x')) ^ 2) :
    col + 1 / 2 ^ 256 + c + p ≤
      col + (√(ε + 1 / 2 ^ 193 + U + (1.048 * (√(all + core) + r) ^ 2) ^ (4095 / 4096 : ℝ)) + r' + r'' + X) ^ 2 := by
  have low' := gather (c := rows + k) (y := 0) (b := b + low + core) (b' := all + core) (x' := r) (by linarith) le_rfl (by linarith) x0 s0
    (by linarith) (by linarith) (by linarith)
  rw [zero_pow two_ne_zero, add_zero] at low'
  have f : 1.04 * splitFactor ≤ 1.047 := by norm_num [splitFactor]
  have g := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_of_le (sqrt_nonneg (all + core)) big) 2
  have g' := (mul_le_mul_of_nonneg_left (inner.trans (mul_le_mul_of_nonneg_left low' (sq_nonneg _))) (by norm_num : (0 : ℝ) ≤ 1.04)).trans
    ((mul_assoc ..).symm.trans_le (mul_le_mul_of_nonneg_right f (sq_nonneg _)))
  have S1 : 0 ≤ 1.04 * S + 1 / 2 ^ 250 := by positivity
  have le := rpow_le_rpow S1 (show _ ≤ 1.048 * (√(all + core) + r) ^ 2 by norm_num at g ⊢; linarith) (show 0 ≤ (4095 / 4096 : ℝ) by norm_num)
  have p0 := rpow_nonneg S1 (4095 / 4096)
  generalize (1.048 * _ : ℝ) ^ (4095 / 4096 : ℝ) = W at le ⊢
  generalize (1.04 * S + _ : ℝ) ^ (4095 / 4096 : ℝ) = W' at le p0 wide
  have up := gather (c := 1 / 2 ^ 256) (b := ε + 1 / 2 ^ 193 + W' + (U + e)) (b' := ε + 1 / 2 ^ 193 + U + W) (x := X + x') (x' := r' + r'' + X)
    (by positivity) z0 (by positivity) (add_nonneg X0 y0) u0 (by linarith) (add_nonneg (by positivity) (p0.trans le)) (by linarith)
  rw [add_assoc (√_), add_assoc (√_), coll]
  linarith
end Graupel.Reshare.Moves.Steady.Num
