import Ogive.Proof.Plan.Grid
import RimeCapped.Proof.Rows.Num
/-! # The constant c of the four grids -/
namespace Ogive.Ints
namespace Height
open Real Finset RimeCapped.Num

/-- An upper bound on exp x, with a relative error of about x²/2^129. -/
def finer (x : ℚ) : ℚ := mkRat (squares 128 (2 ^ 640 / (1 - x / 2 ^ 128)).ceil.toNat) (2 ^ 640)
theorem exp_le_finer {x : ℚ} (h : x < 2 ^ 128) : exp x ≤ finer x := by rw [finer, cast_unit]; exact exp_le_squares 128 h
/-- The terms of the sum with |k| < 10, at y = exp(-a). -/
def head (y : ℚ) : ℚ := fix y fun y => 2 * ∑ k ∈ range 10, y ^ k ^ 2 - 1
theorem cast_head (y : ℚ) : (head y : ℝ) = 2 * ∑ k ∈ range 10, (y : ℝ) ^ k ^ 2 - 1 := by rw [head, fix_eq]; push_cast; rfl

theorem sum_mem {a : ℝ} (ha : 1 ≤ a) : let θ := ∑' k : ℤ, exp (-a * k ^ 2); let s := 2 * ∑ k ∈ range 10, exp (-a) ^ k ^ 2 - 1
    s ≤ θ ∧ θ ≤ s + 1 / 2 ^ 98 := by
  intro θ s
  have e (k : ℕ) : exp (-a * k ^ 2) = exp (-a) ^ k ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have y0 := (exp_pos (-a)).le
  have y1 : exp (-a) ≤ 1 / 2 := (exp_le_exp.2 (neg_le_neg ha)).trans (exp_neg_one_lt_d9.le.trans (by norm_num))
  have tail (k : ℕ) : exp (-a) ^ (k + 10) ^ 2 ≤ 1 / 2 ^ 100 * (1 / 2) ^ k := by
    rw [← one_div_pow, ← pow_add]
    exact (pow_le_pow_left₀ y0 y1 _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith))
  have g := (hasSum_geometric_two).mul_left (1 / 2 ^ 100 : ℝ)
  have st : Summable fun k : ℕ => exp (-a) ^ (k + 10) ^ 2 := .of_nonneg_of_le (fun _ => by positivity) tail g.summable
  have sm : Summable fun k : ℕ => exp (-a) ^ k ^ 2 := (summable_nat_add_iff 10).1 st
  have split := sm.sum_add_tsum_nat_add 10
  have t0 : 0 ≤ ∑' k : ℕ, exp (-a) ^ (k + 10) ^ 2 := tsum_nonneg fun _ => by positivity
  have t1 := hasSum_le tail st.hasSum g
  have all : HasSum (fun k : ℤ => exp (-a * k ^ 2)) (_ + _ - _) :=
    .of_nat_of_neg (by simpa only [Int.cast_natCast, e] using sm.hasSum) (by simpa only [Int.cast_neg, Int.cast_natCast, neg_sq, e] using sm.hasSum)
  have := all.tsum_eq
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, exp_zero] at this
  simp only [θ, s, this, ← split]
  constructor <;> linarith

def Ok (ρ : Row) : Prop := let a : ℚ := ρ.step ^ 2 / (2 * ρ.V)
  1 ≤ a ∧ a < 2 ^ 128 ∧ ρ.c * (head (finer (-a)) + 1 / 2 ^ 98) ≤ (1 - 1 / 2 ^ 20) * 2 ^ 64 ∧
    (1 - 1 / 2 ^ 20) * 2 ^ 64 < (ρ.c + 1) * head (finer a)⁻¹
instance (ρ : Row) : Decidable (Ok ρ) := by unfold Ok; infer_instance
theorem ok : ∀ ρ ∈ rows, ρ.L ≠ 0 → Ok ρ := by decide +kernel

theorem floor_of {a θ : ℝ} {c : ℕ} {u d : ℚ} (up : exp (-a) ≤ u) (down : d ≤ exp (-a)) (d0 : (0 : ℝ) ≤ d)
    (lo : 2 * ∑ k ∈ range 10, exp (-a) ^ k ^ 2 - 1 ≤ θ) (hi : θ ≤ 2 * ∑ k ∈ range 10, exp (-a) ^ k ^ 2 - 1 + 1 / 2 ^ 98)
    (h : c * (head u + 1 / 2 ^ 98) ≤ (1 - 1 / 2 ^ 20) * 2 ^ 64) (h' : (1 - 1 / 2 ^ 20) * 2 ^ 64 < (c + 1) * head d) :
    c = ⌊(1 - 1 / 2 ^ 20) * 2 ^ 64 / θ⌋₊ := by
  have hu : 2 * ∑ k ∈ range 10, exp (-a) ^ k ^ 2 - 1 ≤ head u := by rw [cast_head]; gcongr
  have hd : (head d : ℝ) ≤ 2 * ∑ k ∈ range 10, exp (-a) ^ k ^ 2 - 1 := by rw [cast_head]; gcongr
  have h3 := (Rat.cast_le (K := ℝ)).2 h
  have h4 := (Rat.cast_lt (K := ℝ)).2 h'
  push_cast at h3 h4
  have c0 : (0 : ℝ) ≤ c := by positivity
  have l := mul_le_mul_of_nonneg_left (hd.trans lo) (by positivity : (0 : ℝ) ≤ c + 1)
  have m := mul_le_mul_of_nonneg_left (show θ ≤ head u + 1 / 2 ^ 98 by linarith) c0
  have p : 0 < θ := by by_contra n; nlinarith [not_lt.1 n]
  refine ((Nat.floor_eq_iff (by positivity)).2 ⟨?_, ?_⟩).symm
  · rw [le_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith
theorem height_of {ρ : Row} (h : Ok ρ) : ρ.Height := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Row.Height
  generalize ha : (ρ.step ^ 2 / (2 * ρ.V) : ℚ) = a at *
  have e (k : ℤ) : -((k : ℝ) * ρ.step) ^ 2 / (2 * ρ.V) = -(a : ℝ) * k ^ 2 := by rw [← ha]; push_cast; ring
  simp only [e]
  obtain ⟨lo, hi⟩ := sum_mem (a := a) (by exact_mod_cast h1)
  have up := exp_le_finer (x := -a) (by linarith [show (0 : ℚ) < 2 ^ 128 by positivity])
  have at' := exp_le_finer h2
  rw [Rat.cast_neg] at up
  generalize finer a = y, finer (-a) = z at *
  refine floor_of up ?_ ?_ lo hi h3 h4 <;> rw [Rat.cast_inv]
  · rw [exp_neg]; exact inv_anti₀ (exp_pos _) at'
  · exact inv_nonneg.2 ((exp_pos _).le.trans at')
end Height

theorem heights : Heights := fun ρ h h' => Height.height_of (Height.ok ρ h h')
end Ogive.Ints
