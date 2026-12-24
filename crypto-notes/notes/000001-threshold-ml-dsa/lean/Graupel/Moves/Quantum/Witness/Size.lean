import Graupel.Moves.Quantum.Witness.SizeSpec
import Graupel.Moves.Witness.Size
/-! # Across resharing under adaptive corruption, with calls in superposition: the size of the bound, proved -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Sizes
open Real Finset Graupel.Proof.Two.Flood Graupel.Sizes
open Graupel.Adaptive.Sizes (error_le')
set_option exponentiation.threshold 600

theorem root {x y : ℝ} (y0 : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := sqrt_le_iff.2 ⟨y0, h⟩
/-- The terms of the bound that read the count D alone are at most w and r. -/
def Inner (D w r : ℝ) : Prop := (1.048 * (√(2 ^ (-136.6 : ℝ)) + √(D / 2 ^ 252)) ^ 2) ^ (4095 / 4096 : ℝ) ≤ w ∧ √(D / 2 ^ 251) + D / 2 ^ 250 ≤ r
theorem inner {D s s' x b w r : ℝ} (s0 : 0 ≤ s) (h1 : D / 2 ^ 252 ≤ s ^ 2) (s1 : 0 ≤ s') (h2 : D / 2 ^ 251 ≤ s' ^ 2)
    (h3 : 1.048 * (0.8124 / 2 ^ 68 + s) ^ 2 ≤ 2 ^ x) (h4 : x * (4095 / 4096) ≤ b) (h5 : (2 : ℝ) ^ b ≤ w) (h6 : s' + D / 2 ^ 250 ≤ r) :
    Inner D w r := by
  have a : √(2 ^ (-136.6 : ℝ)) ≤ 0.8124 / 2 ^ 68 := root (by norm_num) (least_le.trans (by norm_num))
  exact ⟨(power_le (θ := 4095 / 4096) (by positivity) ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add a (root s0 h1)) 2) (show (0 : ℝ) ≤ 1.048 by norm_num)).trans h3) (by norm_num) h4).trans h5,
    (add_le_add (root s1 h2) le_rfl).trans h6⟩
theorem deep {D : ℝ} (h : D ≤ 1.0001 * 2 ^ 128) : Inner D (2 ^ (-124 : ℤ) * 1.1041) (1.4144 / 2 ^ 62) :=
  inner (s := 1.0001 / 2 ^ 62) (s' := 1.4143 / 2 ^ 62) (x := -124 + 1 / 9) (b := -124 + 1 / 7) (by norm_num) (by linarith) (by norm_num)
    (by linarith) (le_trans (by norm_num) (le_two (-124) 1 9 1.08 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
    (two_le (-124) 1 7 1.1041 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by linarith)
theorem shallow {D : ℝ} (h : D ≤ 1.004 * 2 ^ 104) : Inner D (2 ^ (-137 : ℤ) * 1.516) (1.4172 / 2 ^ 74) :=
  inner (s := 1.002 / 2 ^ 74) (s' := 1.4171 / 2 ^ 74) (x := -137 + 6 / 11) (b := -137 + 3 / 5) (by norm_num) (by linarith) (by norm_num)
    (by linarith) (le_trans (by norm_num) (le_two (-137) 6 11 1.459 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
    (two_le (-137) 3 5 1.516 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by linarith)
/-- The number a is the root of x, up to a small factor. -/
def Close (a x : ℝ) : Prop := 0 ≤ a ∧ a ^ 2 ≤ x ∧ x ≤ (1.0002 * a) ^ 2
theorem Close.root {a x : ℝ} (h : Close a x) : 0 ≤ a ∧ a ≤ √x ∧ √x ≤ 1.0002 * a :=
  ⟨h.1, le_sqrt_of_sq_le h.2.1, Sizes.root (by linarith [h.1]) h.2.2⟩
theorem five {a₀ a₁ a₂ a₃ a₄ x₀ x₁ x₂ x₃ x₄ : ℝ} (h₀ : Close a₀ x₀) (h₁ : Close a₁ x₁) (h₂ : Close a₂ x₂) (h₃ : Close a₃ x₃) (h₄ : Close a₄ x₄) :
    let a := 4 * (a₀ + a₁ + a₂ + a₃ + a₄); let x := 4 * √x₀ + 4 * √x₁ + 4 * √x₂ + 4 * √x₃ + 4 * √x₄
    0 ≤ a ∧ a ≤ x ∧ x ≤ 1.0002 * a := by
  obtain ⟨_, _, _⟩ := h₀.root; obtain ⟨_, _, _⟩ := h₁.root; obtain ⟨_, _, _⟩ := h₂.root; obtain ⟨_, _, _⟩ := h₃.root; obtain ⟨_, _, _⟩ := h₄.root
  exact ⟨by linarith, by linarith, by linarith⟩
theorem above {D ε o X U m c x : ℝ} (D0 : 0 ≤ D) (o0 : 0 ≤ o) (x0 : 0 ≤ x) (l : x ≤ X) : x ^ 2 ≤ bound D ε o X U m c :=
  le_add_of_nonneg_of_le o0 (pow_le_pow_left₀ x0 (le_add_of_nonneg_of_le (by positivity) l) 2)
theorem under' {D ε X U w r y x : ℝ} (D0 : 0 ≤ D) (i : Inner D w r) (X0 : 0 ≤ X) (l : X ≤ x) (y0 : 0 ≤ y) (h : ε + 1 / 2 ^ 193 + U + w ≤ y ^ 2) :
    bound D ε 0 X U 0 0 ≤ (y + r + x) ^ 2 := by
  simp only [bound, rejection_zero, zero_add]
  exact pow_le_pow_left₀ (by positivity) (add_le_add ((add_assoc ..).trans_le (add_le_add (root y0 (le_trans (add_le_add (add_le_add
    (add_le_add le_rfl (two_small (k := 193) 193 (by norm_num))) le_rfl) i.1) h)) i.2)) l) 2
/-- The size lies between two numbers that close values of its roots give. -/
theorem between {t : ℕ → ℕ} {last k u q d h M : ℕ} (a₀ a₁ a₂ a₃ a₄ y : ℝ) {w r lo hi : ℝ} (i : Inner (d * q + Adaptive.calls (q + h) M) w r)
    (all : let s : ℝ := (last + 1) * 128 * k; let N : ℝ := 256 * ((last + 1) * k); let c : ℝ := h + 2 ^ 24 * (M + 1)
      let f := found s q d (h + 2 ^ 10 * ((last + 1) * k))
      Close a₀ (d * q * (128 * (last + 1) + 1) / 2 ^ 256) ∧ Close a₁ (d * q * (last + 1) / 2 ^ 256) ∧
      Close a₂ (d * q * (4 * u) / 2 ^ 256) ∧ Close a₃ (d * q * (2 * u) / 2 ^ 256) ∧ Close a₄ (d * f) ∧ 0 ≤ y ∧
      2 ^ (-131 : ℤ) * 1.0718 + 1 / 2 ^ 193 + (3 * c * (128 * (last + 1) + 1 + (last + 1) + 4 * u + 2 * u) / 2 ^ 256 + 2 * f +
        3 * (s * (2 ^ (-175 : ℤ) * 1.149) + N ^ 2 * (1 / 2 ^ 256)) + s * N * (1 / 2 ^ 256)) + w ≤ y ^ 2 ∧
      lo ≤ (4 * (a₀ + a₁ + a₂ + a₃ + a₄)) ^ 2 ∧ (y + r + 1.0002 * (4 * (a₀ + a₁ + a₂ + a₃ + a₄))) ^ 2 ≤ hi) :
    let z := size ⟨last, t, fun _ => 128⟩ (fun _ => k) u (2 ^ (-130.91 : ℝ)) (2 ^ (-174.8 : ℝ)) (1 / 2 ^ 256) q d h M
    lo ≤ z ∧ z ≤ hi := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, y0, h₅, h₆, h₇⟩ := all
  have e₁ : slots (L := ⟨last, t, fun _ => 128⟩) (fun _ => k) = (last + 1) * 128 * k := by simp [slots, filter_true_of_mem, mul_assoc]
  have e₂ : ((∑ _r : Fin (last + 1), k : ℕ) : ℝ) = (last + 1) * k := by simp
  have e₃ : (∑ _r : Fin (last + 1), k : ℕ) = (last + 1) * k := by simp
  have g := mul_le_mul_of_nonneg_left Moves.Sizes.failure_le (show (0 : ℝ) ≤ (last + 1) * 128 * k by positivity)
  have D0 : 0 ≤ d * q + Adaptive.calls (q + h) M := by unfold Adaptive.calls; positivity
  obtain ⟨p, l, l'⟩ := five h₀ h₁ h₂ h₃ h₄
  simp only [size, e₁, e₂]
  simp only [e₃, Fin.sum_univ_four, meets, Matrix.cons_val]
  refine ⟨h₆.trans (above D0 le_rfl p l), (under' D0 i (p.trans l) l' y0 (le_trans ?_ h₅)).trans h₇⟩
  exact add_le_add (add_le_add (add_le_add error_le' le_rfl) (by linarith)) le_rfl
theorem once : Once := fun t => by
  have a := between (t := t) (q := 2 ^ 64) (h := 2 ^ 64) (last := 1) (k := 256) (u := 2) (d := 2 ^ 64) (M := 2 ^ 64)
    (1.0019 / 2 ^ 60) (1.4142 / 2 ^ 64) (1.4142 / 2 ^ 63) (1 / 2 ^ 63) (1 / 2 ^ 62) (1.0548 / 2 ^ 62) (lo := 2 ^ (-115 : ℤ) * 1.32) (hi := 2 ^ (-115 : ℤ) * 1.62)
    (deep (by norm_num [Adaptive.calls])) (by norm_num [found, Close])
  have b := between (t := t) (q := 2 ^ 64) (h := 2 ^ 64) (last := 1) (k := 256) (u := 2) (d := 2 ^ 40) (M := 2 ^ 64)
    (1.0019 / 2 ^ 72) (1.4142 / 2 ^ 76) (1.4142 / 2 ^ 75) (1 / 2 ^ 75) (1 / 2 ^ 74) (1.4803 / 2 ^ 66) (lo := 0) (hi := 2 ^ (-131 : ℤ) * 1.319)
    (shallow (by norm_num [Adaptive.calls])) (by norm_num [found, Close])
  exact ⟨⟨(two_le (-115) 2 5 1.32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans a.1,
    a.2.trans (le_two (-115) 7 10 1.62 (by norm_num) (by norm_num) (by norm_num) (by norm_num))⟩,
    b.2.trans (le_two (-131) 2 5 1.319 (by norm_num) (by norm_num) (by norm_num) (by norm_num))⟩
theorem often : Often := fun t => by
  have a := between (t := t) (q := 2 ^ 64) (h := 2 ^ 64) (last := 1) (k := 2 ^ 32) (u := 2 ^ 32) (d := 2 ^ 64) (M := 2 ^ 64)
    (1.0019 / 2 ^ 60) (1.4142 / 2 ^ 64) (1 / 2 ^ 47) (1.4142 / 2 ^ 48) (1.0001 / 2 ^ 56) (1.0577 / 2 ^ 62) (lo := 2 ^ (-89 : ℤ) * 1.4143) (hi := 2 ^ (-89 : ℤ) * 1.515)
    (deep (by norm_num [Adaptive.calls])) (by norm_num [found, Close])
  have b := between (t := t) (q := 2 ^ 64) (h := 2 ^ 64) (last := 1) (k := 2 ^ 32) (u := 2 ^ 32) (d := 2 ^ 40) (M := 2 ^ 64)
    (1.0019 / 2 ^ 72) (1.4142 / 2 ^ 76) (1 / 2 ^ 59) (1.4142 / 2 ^ 60) (1.0001 / 2 ^ 68) (1.9357 / 2 ^ 66) (lo := 2 ^ (-113 : ℤ) * 1.4143) (hi := 2 ^ (-113 : ℤ) * 1.515)
    (shallow (by norm_num [Adaptive.calls])) (by norm_num [found, Close])
  have lo (k : ℤ) {x : ℝ} (h : x = k + (1 : ℕ) / (2 : ℕ)) := two_le k 1 2 1.4143 h (by norm_num) (by norm_num) (by norm_num)
  have hi (k : ℤ) {x : ℝ} (h : x = k + (3 : ℕ) / (5 : ℕ)) := le_two k 3 5 1.515 h (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨(lo _ (by norm_num)).trans a.1, a.2.trans (hi _ (by norm_num))⟩, (lo _ (by norm_num)).trans b.1, b.2.trans (hi _ (by norm_num))⟩
theorem chain : Chain := fun t => by
  have a := between (t := t) (q := 2 ^ 64) (h := 2 ^ 64) (last := 2 ^ 22) (k := 512) (u := 2 ^ 23) (d := 2 ^ 64) (M := 2 ^ 64)
    (1.4142 / 2 ^ 50) (1 / 2 ^ 53) (1.4142 / 2 ^ 52) (1 / 2 ^ 52) (1.0019 / 2 ^ 58) (1.0551 / 2 ^ 62) (lo := 2 ^ (-94 : ℤ) * 1.149) (hi := 2 ^ (-94 : ℤ) * 1.231)
    (deep (by norm_num [Adaptive.calls])) (by norm_num [found, Close])
  have b := between (t := t) (q := 2 ^ 64) (h := 2 ^ 64) (last := 2 ^ 22) (k := 512) (u := 2 ^ 23) (d := 2 ^ 40) (M := 2 ^ 64)
    (1.4142 / 2 ^ 62) (1 / 2 ^ 65) (1.4142 / 2 ^ 64) (1 / 2 ^ 64) (1.0019 / 2 ^ 70) (1.5247 / 2 ^ 66) (lo := 2 ^ (-118 : ℤ) * 1.149) (hi := 2 ^ (-118 : ℤ) * 1.231)
    (shallow (by norm_num [Adaptive.calls])) (by norm_num [found, Close])
  have lo (k : ℤ) {x : ℝ} (h : x = k + (1 : ℕ) / (5 : ℕ)) := two_le k 1 5 1.149 h (by norm_num) (by norm_num) (by norm_num)
  have hi (k : ℤ) {x : ℝ} (h : x = k + (3 : ℕ) / (10 : ℕ)) := le_two k 3 10 1.231 h (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨(lo _ (by norm_num)).trans a.1, a.2.trans (hi _ (by norm_num))⟩, (lo _ (by norm_num)).trans b.1, b.2.trans (hi _ (by norm_num))⟩
theorem reads : Reads := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h' h'' => by
  simp only [limit, size, bound, beside, under, finds, found, h, h', h'', mul_zero, zero_add, sum_const, card_univ, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num]
theorem room : Room := fun q d h M a b c =>
  (Nat.mul_le_mul (show _ ≤ 8 * (2 ^ 188 + 2 ^ 10 * 2 ^ 170) by omega) (Nat.succ_le_succ a)).trans_lt (by norm_num)
theorem empty : Empty := fun _ _ _ _ L _ σ F B _ _ _ _ q d h M n u big => by
  have p : (0 : ℝ) ≤ d * q := by positivity
  have l0 : (0 : ℝ) ≤ L.last := by positivity
  have low {a m k : ℝ} (k0 : 0 ≤ k) (hk : k ≤ d * q) (m0 : 0 ≤ m) {m' : ℝ} (hm : m ≤ m') (h : a ^ 2 ≤ k * m / 2 ^ 256) :
      a ≤ √(d * q * m' / 2 ^ 256) :=
    le_sqrt_of_sq_le (h.trans (div_le_div_of_nonneg_right (mul_le_mul hk hm m0 p) (by positivity)))
  refine (one_pow 2).symm.trans_le (above (by unfold Adaptive.calls; positivity) ENNReal.toReal_nonneg zero_le_one
    (le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => mul_nonneg zero_le_two (sqrt_nonneg _))))
  simp only [Fin.sum_univ_four, meets, Matrix.cons_val]
  rcases big with a | ⟨a, b, c⟩
  · have := low (a := 1 / 4) (m := 129) (m' := 128 * (L.last + 1) + 1) (k := 2 ^ 245) (by positivity) (by exact_mod_cast a) (by norm_num)
      (by linarith) (by norm_num)
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (by linarith) (by positivity)) (by positivity)) (by positivity)
  · have a' : (2 : ℝ) ^ 222 ≤ d * q := by exact_mod_cast a
    have b' : (2 : ℝ) ^ 22 ≤ L.last := by exact_mod_cast b
    have c' : (2 : ℝ) ^ 23 ≤ u := by exact_mod_cast c
    have r₀ := low (a := 0.176) (m := 2 ^ 29) (m' := 128 * (L.last + 1) + 1) (by positivity) a' (by positivity) (by linarith) (by norm_num)
    have r₁ := low (a := 0.015) (m := 2 ^ 22) (m' := L.last + 1) (by positivity) a' (by positivity) (by linarith) (by norm_num)
    have r₂ := low (a := 0.044) (m := 2 ^ 25) (m' := 4 * u) (by positivity) a' (by positivity) (by linarith) (by norm_num)
    have r₃ := low (a := 0.031) (m := 2 ^ 24) (m' := 2 * u) (by positivity) a' (by positivity) (by linarith) (by norm_num)
    linarith
theorem claims : Claims := ⟨once, often, chain, reads, room, empty⟩
end Graupel.Reshare.Moves.Steady.Sizes
