-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.MakeVal0`.
import Moulin.Proof.Signer.Whole.Gadget
import Moulin.Proof.Signer.Whole.GadgetNum
import MoulinHelped.Adaptive.Static.Proof.Programs.MakeLaw
open Moulin MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {y : Vals} {v : Dealt}

def readL (v : Dealt) : Affine →ₗ[Fp] Fp where
  toFun := read v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem read_sum {ι : Type} (s : Finset ι) (f : ι → Affine) : read v (∑ i ∈ s, f i) = ∑ i ∈ s, read v (f i) :=
  map_sum (readL v) f s
theorem read_smul (c : Fp) (x : Affine) : read v (c • x) = c * read v x := (readL v).map_smul c x
def bOf (y : Vals) (i : ℕ) : Affine := bit (signsOf y i)
theorem neg_one_ne_one : (-1 : Fp) ≠ 1 := fun h => Up.two_ne (by linear_combination -h)
theorem makeSign_pm (hR : Rooted y v) {n : ℕ} (hn : n < 30984) : makeSignAt y v n = 1 ∨ makeSignAt y v n = -1 := by
  obtain ⟨hy, ha⟩ := hR n hn
  have hs := (Up.root_spec (v false n)).2
  rw [ha] at hs
  have hne : v false n ≠ 0 := fun h => hy (by rw [← ha, h, zero_mul])
  have hr : sqrtLow (y n).1 ≠ 0 := fun h => hy (by rw [← hs, h, zero_mul])
  have key : (sqrtLow (y n).1 - v false n) * (sqrtLow (y n).1 + v false n) = 0 := by linear_combination hs - ha
  show (sqrtLow (y n).1)⁻¹ * v false n = 1 ∨ (sqrtLow (y n).1)⁻¹ * v false n = -1
  rcases mul_eq_zero.1 key with h | h
  · left; rw [← sub_eq_zero.1 h, inv_mul_cancel₀ hr]
  · right; rw [show v false n = -sqrtLow (y n).1 by linear_combination h, mul_neg, inv_mul_cancel₀ hr]

theorem read_bOf (hR : Rooted y v) {i : ℕ} (hi : i < 30984) : read v (bOf y i) = (bitNat y v i : Fp) := by
  show (2 : Fp)⁻¹ * (1 + makeSignAt y v i) = _
  unfold bitNat
  rcases makeSign_pm hR (n := i) (by omega) with h | h <;> rw [h]
  · rw [if_pos rfl]; push_cast; rw [show (1 : Fp) + 1 = 2 by norm_num, inv_mul_cancel₀ Up.two_ne]
  · rw [if_neg neg_one_ne_one]; push_cast; ring
theorem omega_sum : omega ^ 2 + omega + 1 = 0 := by decide +kernel
theorem omega_cube : omega ^ 3 = 1 := by linear_combination (omega - 1) * omega_sum
theorem omega_diff : omega - omega ^ 2 ≠ 0 := by decide +kernel
theorem omega_back : ∀ p p' : Fin 3, omega ^ (p - p').val * omega ^ (p' - p).val = 1 := by decide +kernel
theorem cube_moves (k : ℕ) (x : Fp) : omega ^ k * x * (omega ^ k * x * (omega ^ k * x)) = x * (x * x) := by
  have : (omega ^ k) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, omega_cube, one_pow]
  linear_combination (x * (x * x)) * this
theorem root_cube {x : Fp} (hx : x ≠ 0) : cubeRoot (x * (x * x)) ^ 3 = x ^ 3 := by
  have h : x ^ (P - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
  have e : 3 * (3661460056747 * 3) = 3 + (P - 1) * 2 := by norm_num
  rw [cubeRoot, show x * (x * x) = x ^ 3 by ring, ← pow_mul, ← pow_mul, e, pow_add, pow_mul, h, one_pow, mul_one]
theorem cube_roots {w : Fp} (h : w ^ 3 = 1) : w = 1 ∨ w = omega ∨ w = omega ^ 2 := by
  have : (w - 1) * ((w - omega) * (w - omega ^ 2)) = 0 := by
    linear_combination h - (w - 1) * w * omega_sum + (w - 1) * omega_cube
  simpa only [mul_eq_zero, sub_eq_zero] using this
theorem trit_moves {x : Fp} (hx : x ≠ 0) :
    ∃ j : Fin 3, ∀ k : Fin 3, tritOf (omega ^ k.val * x) = (((j + k).val : ℕ) : Fp) - 1 := by
  have hr := root_cube hx
  have ht (k : Fin 3) : tritOf (omega ^ k.val * x) = (omega - omega ^ 2)⁻¹ *
      (omega ^ k.val * ((cubeRoot (x * (x * x)))⁻¹ * x) - (omega ^ k.val * ((cubeRoot (x * (x * x)))⁻¹ * x)) ^ 2) := by
    rw [tritOf, cube_moves]
    generalize (cubeRoot (x * (x * x)))⁻¹ = r
    ring
  have hw : ((cubeRoot (x * (x * x)))⁻¹ * x) ^ 3 = 1 := by
    rw [mul_pow, inv_pow, hr, inv_mul_cancel₀ (pow_ne_zero _ hx)]
  simp only [ht]
  generalize (cubeRoot (x * (x * x)))⁻¹ * x = w at hw
  simp only [inv_mul_eq_iff_eq_mul₀ omega_diff]
  rcases cube_roots hw with rfl | rfl | rfl
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨2, by decide +kernel⟩
  · exact ⟨0, by decide +kernel⟩
theorem digit3_of {x : Fp} {d : Fin 3} (h : tritOf x = ((d.val : ℕ) : Fp) - 1) : digit3 x = d := by
  unfold digit3
  rw [h]
  exact (by decide +kernel : ∀ d : Fin 3, (if ((d.val : ℕ) : Fp) - 1 = -1 then 0 else if ((d.val : ℕ) : Fp) - 1 = 0 then 1 else 2) = d) d
theorem digit3_move {x : Fp} (hx : x ≠ 0) (k : Fin 3) : digit3 (omega ^ k.val * x) = digit3 x + k := by
  obtain ⟨j, h⟩ := trit_moves hx
  have h0 := h 0
  rw [Fin.val_zero, pow_zero, one_mul, add_zero] at h0
  rw [digit3_of (h k), digit3_of h0]
theorem trit_val {x : Fp} (hx : x ≠ 0) : tritOf x = (((digit3 x).val : ℕ) : Fp) - 1 := by
  obtain ⟨j, h⟩ := trit_moves hx
  have h0 := h 0
  rw [Fin.val_zero, pow_zero, one_mul, add_zero] at h0
  rw [digit3_of h0, h0]
theorem Cubed.ne {g : ℕ → Fp} (h : Cubed v g) {j : ℕ} (hj : j < 5632) : v true (33 + j) ≠ 0 :=
  left_ne_zero_of_mul ((h j hj).2 ▸ (h j hj).1)
theorem read_key {t : ℕ → Affine} (h : ∀ j < 5632, v true (33 + j) ≠ 0 ∧ read v (t j) = tritOf (v true (33 + j)))
    (h0 : ∀ j ≥ 5632, t j = 0) (i : ℕ) :
    read v ((3 : Fp) • t (2 * i) + t (2 * i + 1)) = ((flat (keyAt y v) i : ℤ) : Fp) := by
  have e (i : ℕ) (hi : i < 2816) : read v ((3 : Fp) • t (2 * i) + t (2 * i + 1)) = ((((digit9 v i).val : ℤ) - 4 : ℤ) : Fp) := by
    show 3 * read v (t (2 * i)) + read v (t (2 * i + 1)) = _
    rw [(h _ (by omega)).2, (h _ (by omega)).2, trit_val (h _ (by omega)).1, trit_val (h _ (by omega)).1]
    simp only [digit9]
    push_cast
    ring
  unfold flat keyAt keyOf digitsAt
  split_ifs with h1
  · rw [e i (by omega), nth, dif_pos (show i < 5 * 256 by omega)]
  · by_cases h2 : i < 2816
    · rw [e i h2, nth, dif_pos (show i - 1280 < 6 * 256 by omega)]
      simp only [show 1280 + (i - 1280) = i by omega]
    · rw [h0 _ (by omega), h0 _ (by omega), nth, dif_neg (show ¬ i - 1280 < 6 * 256 by omega), smul_zero, add_zero]
      rfl
theorem at_most (x c : Fp) (cap : ℕ) (hcap : cap < P) :
    ((if c.val < (x + c).val + 1 then 1 else 0 : Fp) - (if c.val < (x + c - (cap : Fp)).val then 1 else 0) +
      (if (x + c).val < cap then 1 else 0)) = if x.val ≤ cap then 1 else 0 := by
  have h1 := ZMod.val_lt (x + c)
  have h2 := ZMod.val_lt (x + c - (cap : Fp))
  have h3 := ZMod.val_lt c
  have h4 := ZMod.val_lt x
  have h5 := Up.val_add_cases x c
  have h6 := Up.val_add_cases (x + c - (cap : Fp)) cap
  rw [sub_add_cancel, ZMod.val_cast_of_lt hcap] at h6
  split_ifs <;> first | (exfalso; omega) | ring
end MoulinHelped.Adaptive
