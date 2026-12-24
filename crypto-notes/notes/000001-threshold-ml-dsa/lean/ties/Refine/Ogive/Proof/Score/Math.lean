import Refine.Ogive.Statement.Draws
import Refine.AllLive.Proof.Accept
import Refine.Rime.Proof.Fips
import AllLive.Proof.Facts.Short
/-! # Bounds for the score and the key check -/
namespace Refine.Ogive.Score
open Common Finset Negacyclic
open AllLive (wt shift Filter)
open AllLive.Proof (gram_conj gram_zero)

/-- A share that passes the key check leaves room for the pad, for each challenge that the filter admits. -/
theorem short {ρ : Row} {x : Pair} {c : Rime.Challenge} (hx : ρ.Passes x) (hc : Filter c) (h1 : ∀ k, |c k| ≤ 1)
    (h49 : Rime.Tie.terms c ≤ 49) : 10 ^ 8 * wt (shift c x) (shift c x) ≤ 288 * (ρ.bnd : ℤ) ^ 2 * (ρ.V - 1183 ^ 2) := by
  set g : Fin 256 → ℤ := Negacyclic.mul c (conj c)
  set a₁ : Fin 256 → ℤ := fun k => ∑ j, Negacyclic.mul (elt x.1 j) (conj (elt x.1 j)) k
  set a₂ : Fin 256 → ℤ := fun k => ∑ j, Negacyclic.mul (elt x.2 j) (conj (elt x.2 j)) k
  set D := (univ : Finset (Fin 256)).filter fun d => 1 ≤ d.val ∧ d.val ≤ 127
  have e₁ : ∑ j, scale c x.1 j * scale c x.1 j = g 0 * a₁ 0 + 2 * ∑ d ∈ D, g d * a₁ d := by
    rw [← dot_self_conj (conj_mul_conj c) (gram_conj x.1)]
    simpa only [sq, Int.cast_id] using dot_scale_scale c x.1
  have e₂ : ∑ j, scale c x.2 j * scale c x.2 j = g 0 * a₂ 0 + 2 * ∑ d ∈ D, g d * a₂ d := by
    rw [← dot_self_conj (conj_mul_conj c) (gram_conj x.2)]
    simpa only [sq, Int.cast_id] using dot_scale_scale c x.2
  have e : wt (shift c x) (shift c x) = g 0 * (a₁ 0 + 32 * a₂ 0) + 2 * ∑ d ∈ D, g d * (a₁ d + 32 * a₂ d) := by
    simp only [wt, shift, e₁, e₂, mul_add, sum_add_distrib, mul_left_comm _ (32 : ℤ), ← mul_sum]; ring
  have g0 : g 0 ≤ 49 := by
    have h : g 0 = ∑ k, c k * c k := (dot_eq c c).symm
    have t : ∑ k, c k * c k ≤ ∑ k : Fin 256, (if c k ≠ 0 then (1 : ℤ) else 0) := sum_le_sum fun k _ => by
      have := abs_le.1 (h1 k)
      split_ifs with z
      · nlinarith
      · rw [not_not.1 z]; simp
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at t
    have : ((Rime.Tie.terms c : ℕ) : ℤ) ≤ 49 := by exact_mod_cast h49
    rw [h]; exact t.trans this
  have a0 : 0 ≤ a₁ 0 + 32 * a₂ 0 := add_nonneg (gram_zero x.1) (mul_nonneg (by norm_num) (gram_zero x.2))
  obtain ⟨room, spread⟩ := hx
  change 0 ≤ 288 * (ρ.bnd : ℤ) ^ 2 * (ρ.V - 1183 ^ 2) - 49 * 10 ^ 8 * (a₁ 0 + 32 * a₂ 0) at room
  change 4 * 1250 * 10 ^ 16 * ∑ d ∈ D, (a₁ d + 32 * a₂ d) ^ 2 ≤
    (288 * (ρ.bnd : ℤ) ^ 2 * (ρ.V - 1183 ^ 2) - 49 * 10 ^ 8 * (a₁ 0 + 32 * a₂ 0)) ^ 2 at spread
  change ∑ d ∈ D, g d ^ 2 ≤ 1250 at hc
  have cs := sum_mul_sq_le_sq_mul_sq D g fun d => a₁ d + 32 * a₂ d
  have nn : 0 ≤ ∑ d ∈ D, (a₁ d + 32 * a₂ d) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have key : 2 * 10 ^ 8 * ∑ d ∈ D, g d * (a₁ d + 32 * a₂ d) ≤
      288 * (ρ.bnd : ℤ) ^ 2 * (ρ.V - 1183 ^ 2) - 49 * 10 ^ 8 * (a₁ 0 + 32 * a₂ 0) := by
    refine abs_le_of_sq_le_sq' ?_ room |>.2
    nlinarith [mul_le_mul_of_nonneg_right hc nn]
  rw [e]; nlinarith [mul_le_mul_of_nonneg_right g0 a0]

theorem dot_le {n : ℕ} {y w : Fin n → ℤ} {A B C : ℤ} (hy : ∀ j, |y j| ≤ A) (hw : ∑ j, w j * w j ≤ B) (hC : 0 ≤ C)
    (h : n * (A * A) * B ≤ C ^ 2) : |∑ j, y j * w j| ≤ C := by
  have cs := sum_mul_sq_le_sq_mul_sq univ y w
  have h1 : ∑ j, y j ^ 2 ≤ n * (A * A) := by
    have := abs_le.1 (AllLive.Tie.sum_le hy hy)
    simpa only [sq] using this.2
  have h2 : ∑ j, w j ^ 2 ≤ B := by simpa only [sq] using hw
  have n1 : 0 ≤ ∑ j, y j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have n2 : 0 ≤ ∑ j, w j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine abs_le.2 (abs_le_of_sq_le_sq' (cs.trans ((mul_le_mul h1 h2 n2 (n1.trans h1)).trans h)) hC)
/-- The product of a nonce with a short shift. -/
theorem wt_short {y w : Pair} (hy : (∀ j, |y.1 j| ≤ 2 ^ 21) ∧ ∀ j, |y.2 j| ≤ 2 ^ 21) (hw : wt w w ≤ 2 ^ 29) : |wt y w| ≤ 2 ^ 45 := by
  have n1 : 0 ≤ ∑ j, w.1 j * w.1 j := sum_nonneg fun _ _ => mul_self_nonneg _
  have n2 : 0 ≤ ∑ j, w.2 j * w.2 j := sum_nonneg fun _ _ => mul_self_nonneg _
  unfold wt at hw ⊢
  have a := dot_le (w := w.1) (B := 2 ^ 29) (C := 2 ^ 41) hy.1 (by omega) (by norm_num) (by norm_num)
  have b := dot_le (w := w.2) (B := 2 ^ 24) (C := 2 ^ 39) hy.2 (by omega) (by norm_num) (by norm_num)
  rw [abs_le] at a b ⊢
  omega

/-! ## Fixed point -/
theorem mul_le_right {a b : ℕ} (h : a < 2 ^ 127) : mul a b ≤ b := by
  unfold mul
  simp only [Nat.shiftRight_eq_div_pow]
  have h1 : a / 2 ^ 64 * (b % 2 ^ 64) ≤ 2 ^ 63 * (b % 2 ^ 64) := Nat.mul_le_mul_right _ (by omega)
  have h2 : a % 2 ^ 64 * (b / 2 ^ 64) ≤ 2 ^ 64 * (b / 2 ^ 64) := Nat.mul_le_mul_right _ (by omega)
  have h3 : (a / 2 ^ 64 + 1) * (b / 2 ^ 64) ≤ 2 ^ 63 * (b / 2 ^ 64) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul] at h3
  rw [Nat.mul_assoc]
  omega
theorem mul_le_left {a b : ℕ} (h : b < 2 ^ 127) : mul a b ≤ a := by
  have : mul a b = mul b a := by
    unfold mul; rw [Nat.mul_comm (b / 2 ^ 64) (a % 2 ^ 64), Nat.mul_comm (b % 2 ^ 64) (a / 2 ^ 64), Nat.mul_right_comm 2]; omega
  rw [this]; exact mul_le_right h
/-- The sum of the series after j turns. -/
def series (z j : ℕ) : ℕ := (List.range' (20 - j) j).foldr (fun m p => RL / m - mul p z) (RL / 20)
theorem series_succ (z : ℕ) {j : ℕ} (h : j < 19) : series z (j + 1) = RL / (19 - j) - mul (series z j) z := by
  unfold series
  rw [List.range'_succ, List.foldr_cons, show 20 - (j + 1) + 1 = 20 - j by omega, show 20 - (j + 1) = 19 - j by omega]
theorem series_le (z : ℕ) : ∀ {j : ℕ}, j ≤ 19 → series z j ≤ RL / (20 - j)
  | 0, _ => by rw [series, List.range'_zero, List.foldr_nil]
  | j + 1, h => by rw [series_succ z (by omega), show 20 - (j + 1) = 19 - j by omega]; exact Nat.sub_le _ _

/-! ## One turn of the root -/
/-- With n turns left, a is the root of X / 4^n, x is what a leaves, and r is a * 4^n. -/
def Root (X n x r : ℕ) : Prop := ∃ a, r = a * 4 ^ n ∧ x + a * a * 4 ^ n = X ∧ X < (a + 1) * (a + 1) * 4 ^ n
theorem Root.fits {X m x r : ℕ} (h : Root X (m + 1) x r) (hX : X < 2 ^ 128) (hm : m ≤ 63) : r + 4 ^ m < 2 ^ 128 := by
  obtain ⟨a, rfl, h2, -⟩ := h
  have p : 4 ^ m ≤ 4 ^ 63 := Nat.pow_le_pow_right (by norm_num) hm
  rw [pow_succ] at h2 ⊢
  rcases Nat.lt_or_ge a 2 with c | c
  · interval_cases a
    · omega
    · have : m + 1 < 64 := by
        refine (Nat.pow_lt_pow_iff_right (a := 4) (by norm_num)).1 ?_
        rw [pow_succ]; omega
      have : 4 ^ m ≤ 4 ^ 62 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  · have : (4 * a + 1) * 4 ^ m ≤ (4 * (a * a)) * 4 ^ m := Nat.mul_le_mul_right _ (by nlinarith)
    nlinarith
theorem Root.step {X m x r : ℕ} (h : Root X (m + 1) x r) :
    Root X m (if x < r + 4 ^ m then x else x - (r + 4 ^ m)) (r / 2 + if x < r + 4 ^ m then 0 else 4 ^ m) := by
  obtain ⟨a, rfl, h2, h3⟩ := h
  unfold Root
  rw [pow_succ] at h2 h3
  rw [pow_succ]
  generalize 4 ^ m = B at *
  have e : a * (B * 4) / 2 = 2 * a * B := by rw [show a * (B * 4) = 2 * a * B * 2 by ring]; omega
  split_ifs with c
  · exact ⟨2 * a, by omega, by nlinarith, by nlinarith⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
    exact ⟨2 * a + 1, by rw [e]; ring, by rw [Nat.add_sub_cancel_left]; nlinarith, by nlinarith⟩
theorem Root.done {X x r : ℕ} (h : Root X 0 x r) : r = Nat.sqrt X := by
  obtain ⟨a, rfl, h2, h3⟩ := h
  simp only [pow_zero, mul_one] at *
  exact Nat.eq_sqrt.2 ⟨by omega, h3⟩

/-! ## The rows -/
theorem sizes : ∀ ρ ∈ rows, 1183 ^ 2 < ρ.V ∧ ρ.V < 2 ^ 28 ∧ ρ.bnd < 2 ^ 10 ∧ ρ.level < 2 ^ 11 ∧ ρ.g ≤ 4 ∧ ρ.C0 < 2 ^ 66 ∧ ρ.K1 < 2 ^ 81 ∧
    ρ.M0 < 2 ^ 56 ∧ ρ.M0 * ρ.K2 < 2 ^ 128 ∧ ρ.KAP < 2 ^ 124 ∧
    (ρ.n ≠ 0 → 2 ^ 118 ≤ 288 * ρ.bnd ^ 2 * 1183 ^ 2 * ρ.K2 ∧ ρ.M0 ≤ 10 ^ 8 * 2 ^ 29) := by decide +kernel
end Refine.Ogive.Score
