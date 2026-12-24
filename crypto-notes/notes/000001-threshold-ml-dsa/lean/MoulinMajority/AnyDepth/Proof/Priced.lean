import Moulin.Model.ReductionConcrete
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Chain.TopJoin
import MoulinMajority.AnyDepth.Terms
import MoulinMajority.Model.Reduction
noncomputable section
namespace MoulinMajority.AnyDepth
open Moulin.Proof Common MoulinMajority.Reduction _root_.Real
open Common (Gains)
set_option exponentiation.threshold 6000

theorem root_le {a b : ℝ} (b0 : 0 ≤ b) (h : a ≤ b ^ 2) : √a ≤ b := (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq b0)
theorem mixed_under (q d h s : ℕ) : (Mix.mixed q d h).under id s = Mix.mixed q d (h + s) := by
  simp only [Mix.mixed, Gains.quantum, Gains.under, id]
  congr 1 <;> funext k n <;> push_cast <;> simp only [mul_add, add_assoc, add_comm ((k : ℝ) * s)]
theorem counted_under (q s : ℕ) : (Gains.counted q).under id s = Gains.counted (q + s) := by
  simp only [Gains.counted, Gains.under, id]
  congr 1 <;> funext k n <;> push_cast <;> simp only [mul_add, add_assoc, add_comm ((k : ℝ) * s)]

theorem staged_fresh (v : Gains) (n0 n1 K : ℕ) :
    ((((v.under (2 * ·) n0).under id 0).under (max · 1) 0).under id n1).freshE 1 K = v.freshE 2 (K + n1 + n0) ∧
    ((((v.under (2 * ·) n0).under id 0).under (max · 1) 0).under id n1).freshX 1 K = v.freshX 2 (K + n1 + n0) := by
  constructor <;> funext m μ <;> simp only [Gains.under, id, max_self, one_mul, mul_one, mul_zero, add_zero]

theorem core_mixed (C : Box.Caps) (q d h n0 n1 K : ℕ) (D : Inner) :
    coreBound C Chain.law21 (((((Mix.mixed q d h).under (2 * ·) n0).under id 0).under (max · 1) 0).under id n1) K D =
      coreBound C Chain.law21 (Gains.quantum (2 * q) d (2 * h)) (K + n1 + n0) D := by
  have e1 : (Mix.mixed q d h).freshE 2 (K + n1 + n0) = (Gains.quantum (2 * q) d (2 * h)).freshE 1 (K + n1 + n0) := by
    funext m μ; simp only [Mix.mixed, Gains.quantum]; push_cast; ring_nf
  have e2 : (Mix.mixed q d h).freshX 2 (K + n1 + n0) = (Gains.quantum (2 * q) d (2 * h)).freshX 1 (K + n1 + n0) := by
    funext m μ; simp only [Mix.mixed, Gains.quantum]; push_cast; ring_nf
  unfold coreBound
  rw [(staged_fresh _ n0 n1 K).1, (staged_fresh _ n0 n1 K).2, e1, e2]

theorem core_counted (C : Box.Caps) (q n0 n1 K : ℕ) (D : Inner) :
    coreBound C Chain.law21 (((((Gains.counted q).under (2 * ·) n0).under id 0).under (max · 1) 0).under id n1) K D ≤
      coreBound C Chain.law21 (Gains.quantum (2 * q) 0 0) (K + n1 + n0) D := by
  have e : (Gains.counted q).freshE 2 (K + n1 + n0) = (Gains.quantum (2 * q) 0 0).freshE 1 (K + n1 + n0) := by
    funext m μ; simp only [Gains.counted, Gains.quantum]; push_cast; ring_nf
  have x0 : (Gains.counted q).freshX 2 (K + n1 + n0) C.opens Chain.eCell = 0 := rfl
  have x1 : 0 ≤ (Gains.quantum (2 * q) 0 0).freshX 1 (K + n1 + n0) C.opens Chain.eCell := Real.sqrt_nonneg _
  unfold coreBound
  rw [(staged_fresh _ n0 n1 K).1, (staged_fresh _ n0 n1 K).2, e, x0]
  have := Chain.dithered_nonneg
  dsimp only
  gcongr
  exact Real.rpow_nonneg (by unfold Chain.law21; positivity) _

/-- What the proof needs of the gains, for up to L own calls: X outside the root, g for keys, and P for each value of 64 bytes. -/
structure Priced (v : Gains) (L : ℕ) (X g P : ℝ) : Prop where
  outer : ∀ N ≤ L, max 0 (v.freshX 2 N 1 (1 / 2 ^ 512)) + (max 0 (v.hideX 2 N (2 / 2 ^ 256)) + 3 * max 0 (v.hideX 2 N ((N : ℝ) / 2 ^ 512))) ≤ X
  key : ∀ N ≤ L, max 0 (v.hideE 2 N (2 / 2 ^ 256)) + 3 * (N : ℝ) / 2 ^ 256 + 1 / 2 ^ 256 ≤ g
  long : ∀ N ≤ L, max 0 (v.hideE 2 N ((N : ℝ) / 2 ^ 512)) ≤ P / 6
  collide : ∀ N ≤ L, max 0 (v.collide 2 N (1 / 2 ^ 512)) ≤ P
  fresh : ∀ N ≤ L, max 0 (v.freshE 2 N 1 (1 / 2 ^ 512)) ≤ P
  search : ∀ N ≤ L, max 0 (v.search 3 N (1 / 2 ^ 512)) ≤ P
  square : ∀ N ≤ L, (N : ℝ) ^ 2 / 2 ^ 512 ≤ P / 6
  core : ∃ q d h : ℕ, q + h ≤ 2 ^ 260 ∧ ∀ C n0 n1 K D,
    coreBound C Chain.law21 ((((v.under (2 * ·) n0).under id 0).under (max · 1) 0).under id n1) K D ≤
      coreBound C Chain.law21 (Gains.quantum q d h) (K + n1 + n0) D
  pos : 0 ≤ P

theorem price_ge {Q D c γ : ℝ} (q0 : 0 ≤ Q) (d0 : 0 ≤ D) (c0 : 0 ≤ c) (g0 : 0 ≤ γ) :
    (128 * (D * Q) + 6 * c) * ((Q + c) * γ) ≤ Mix.price Q D c γ := by
  unfold Mix.price
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have a := sq_sqrt (show 0 ≤ 2 * D * Q by positivity); have b := sq_sqrt (show 0 ≤ 6 * c by positivity)
  nlinarith [mul_nonneg (sqrt_nonneg (2 * D * Q)) (sqrt_nonneg (6 * c))]
theorem price_mono {a b x c : ℝ} (a0 : 0 ≤ a) (x0 : 0 ≤ x) (h : x ≤ c) : Mix.price a b x (1 / 2 ^ 512) ≤ Mix.price a b c (1 / 2 ^ 512) := by
  unfold Mix.price; gcongr
theorem split_root {s g x : ℝ} (s0 : 0 ≤ s) (g0 : 0 ≤ g) (x0 : 0 ≤ x) : (s + √(x + g)) ^ 2 ≤ (√x + √((s + √(0 + g)) ^ 2)) ^ 2 := by
  have a : √(x + g) ≤ √x + √g := root_le (by positivity) (by nlinarith [sq_sqrt x0, sq_sqrt g0, mul_nonneg (sqrt_nonneg x) (sqrt_nonneg g)])
  rw [zero_add, sqrt_sq (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2
theorem beside {B b b' x x₀ : ℝ} (h : B ≤ (√x + √b) ^ 2) (hb : b ≤ b') (x1 : x₀ ≤ x) (x0 : 0 ≤ x₀) (u : b' ≤ (1 / 2500) ^ 2 * x₀) : B ≤ 1.001 * x := by
  have p := x0.trans x1
  have a : √b ≤ 1 / 2500 * √x := root_le (by positivity) (by rw [mul_pow, sq_sqrt p]; linarith [mul_le_mul_of_nonneg_left x1 (sq_nonneg (1 / 2500 : ℝ))])
  nlinarith [sq_sqrt p, sqrt_nonneg x, sqrt_nonneg b, pow_le_pow_left₀ (by positivity) (add_le_add (le_refl √x) a) 2]
theorem sum_sq_le {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) : (√a + 2 * √b) ^ 2 ≤ 2 * a + 8 * b := by
  nlinarith [sq_sqrt a0, sq_sqrt b0, sq_nonneg (√a - 2 * √b)]

theorem small {Q D c p x y : ℝ} (q0 : 0 ≤ Q) (d0 : 0 ≤ D) (c1 : 1 ≤ c) (P : (128 * (3 * D * (3 * Q)) + 6 * c) * ((3 * Q + c) * (1 / 2 ^ 512)) ≤ p)
    (x0 : 0 ≤ x) (hx : x ≤ c) (hy : y ≤ 3 * Q + c) :
    x * (y / 2 ^ 512) ≤ p / 6 ∧ y * (1 / 2 ^ 512) ≤ p ∧ 3 * c * (1 / 2 ^ 512) + 8 * (3 * D * Q * (1 / 2 ^ 512)) ≤ p := by
  rw [div_eq_mul_one_div y]
  generalize hγ : (1 / 2 ^ 512 : ℝ) = γ at P ⊢
  have γ0 : 0 ≤ γ := by rw [← hγ]; positivity
  have dq : 0 ≤ D * Q := mul_nonneg d0 q0
  have T1 : γ ≤ (3 * Q + c) * γ := le_mul_of_one_le_left γ0 (by linarith)
  have yT : y * γ ≤ (3 * Q + c) * γ := mul_le_mul_of_nonneg_right hy γ0
  generalize (3 * Q + c) * γ = T at *
  have T0 : 0 ≤ T := γ0.trans T1
  have a := mul_nonneg dq T0
  have b : T ≤ c * T := le_mul_of_one_le_left T0 c1
  refine ⟨?_, by nlinarith, ?_⟩
  · have : x * (y * γ) ≤ c * T := (mul_le_mul_of_nonneg_left yT x0).trans (mul_le_mul_of_nonneg_right hx T0)
    nlinarith
  · have u : c * γ ≤ c * T := mul_le_mul_of_nonneg_left T1 (by linarith)
    have w : D * Q * γ ≤ D * Q * T := mul_le_mul_of_nonneg_left T1 dq
    nlinarith

theorem priced_mixed {q d h s L n : ℕ} (hq : q + h ≤ 2 ^ 258) (hL : L + 3 * s ≤ n) (one : 1 ≤ s) (big : n ≤ 2 ^ 206) :
    Priced (Mix.mixed q d (h + s)) L (searched q d h n) ((4 * h + 5 * n) / 2 ^ 256) (Mix.price (3 * q) (3 * d) (2 * h + n) (1 / 2 ^ 512)) := by
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast one
  have l0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have l1 : (L : ℝ) + 3 * s ≤ n := by exact_mod_cast hL
  have S {x y : ℝ} := small (x := x) (y := y) q0 d0 (c := 2 * h + n) (by linarith)
    (price_ge (Q := 3 * q) (D := 3 * d) (by positivity) (by positivity) (by linarith) (by positivity))
  refine ⟨fun N hN => ?_, fun N hN => ?_, fun N hN => max_le ?_ ?_, fun N hN => max_le ?_ ?_, fun N hN => max_le ?_ ?_,
    fun N hN => max_le ?_ ?_, fun N hN => ?_, ⟨2 * q, d, 2 * (h + s), by omega, fun C n0 n1 K D => (core_mixed C q d _ n0 n1 K D).le⟩, ?_⟩
  all_goals try simp only [Mix.mixed, Gains.quantum, Nat.cast_ofNat, Nat.cast_one, Nat.cast_add, mul_one,
    show max (2 * 2 - 1 : ℝ) 0 = 3 by norm_num]
  any_goals (unfold Mix.price; positivity)
  all_goals have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  all_goals have n1 : (N : ℝ) ≤ L := by exact_mod_cast hN
  · rw [max_eq_right (by positivity), max_eq_right (by positivity), max_eq_right (by positivity)]
    have z : √(2 * d * q * (2 / 2 ^ 256) : ℝ) = 2 * √(d * q / 2 ^ 256) := by
      rw [show (2 * d * q * (2 / 2 ^ 256) : ℝ) = 2 ^ 2 * (d * q / 2 ^ 256) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
    have a : √(2 * d * q * ((N : ℝ) / 2 ^ 512)) ≤ √(2 * d * q * n / 2 ^ 512) := by
      have : (N : ℝ) ≤ n := by linarith
      rw [mul_div_assoc (2 * d * q : ℝ) n]; gcongr
    have b : √((2 * q + (N + 2 * (h + s))) * (1 / 2 ^ 512) : ℝ) ≤ √((2 * q + (2 * h + n)) / 2 ^ 512) := by
      rw [mul_one_div]; exact sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (by positivity))
    unfold searched; linarith
  · rw [max_eq_right (by positivity), show ((N : ℝ) + 2 * (h + s)) * (2 / 2 ^ 256) + 3 * N / 2 ^ 256 + 1 / 2 ^ 256 =
      (2 * (N + 2 * (h + s)) + 3 * N + 1) / 2 ^ 256 by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · exact (S (by positivity) (by linarith) (by linarith)).1
  · exact price_mono (by positivity) (by positivity) (by linarith)
  · exact (S le_rfl (by linarith) (by linarith)).2.1
  · refine (sum_sq_le (by positivity) (by positivity)).trans (le_trans ?_ (S (y := 0) le_rfl (by linarith) (by linarith)).2.2)
    have : 2 * (((N : ℝ) + 3 * (h + s)) * (1 / 2 ^ 512)) ≤ 3 * (2 * h + n) * (1 / 2 ^ 512) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · rw [sq, mul_div_assoc]; exact (S n0 (by linarith) (by linarith)).1
theorem priced_counted {h s L n : ℕ} (hh : h ≤ 2 ^ 258) (hL : L + 3 * s ≤ n) (one : 1 ≤ s) (big : n ≤ 2 ^ 206) :
    Priced (Gains.counted (h + s)) L 0 ((4 * h + 5 * n) / 2 ^ 256) (Mix.price (3 * 0) (3 * 0) (2 * h + n) (1 / 2 ^ 512)) := by
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast one
  have l0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have l1 : (L : ℝ) + 3 * s ≤ n := by exact_mod_cast hL
  have S {x y : ℝ} := small (x := x) (y := y) le_rfl le_rfl (c := 2 * h + n) (by linarith)
    (price_ge (Q := 3 * 0) (D := 3 * 0) (by positivity) (by positivity) (by linarith) (by positivity))
  refine ⟨fun N hN => ?_, fun N hN => ?_, fun N hN => max_le ?_ ?_, fun N hN => max_le ?_ ?_, fun N hN => max_le ?_ ?_,
    fun N hN => max_le ?_ ?_, fun N hN => ?_, ⟨2 * (h + s), 0, 0, by omega, fun C n0 n1 K D => core_counted C _ n0 n1 K D⟩, ?_⟩
  all_goals try simp only [Gains.counted, Nat.cast_ofNat, Nat.cast_one, Nat.cast_add, mul_one, max_self]
  any_goals (unfold Mix.price; positivity)
  all_goals have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  all_goals have n1 : (N : ℝ) ≤ L := by exact_mod_cast hN
  · norm_num
  · rw [max_eq_right (by positivity), show (2 * (h + s) + (N : ℝ)) * (2 / 2 ^ 256) + 3 * N / 2 ^ 256 + 1 / 2 ^ 256 =
      (2 * (N + 2 * (h + s)) + 3 * N + 1) / 2 ^ 256 by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · exact (S (by positivity) (by linarith) (by linarith)).1
  · have a := (S (x := 2 * (h + s) + N) (y := 2 * (h + s) + N - 1) (by positivity) (by linarith) (by linarith)).1
    have p := (S (y := 0) le_rfl (by linarith) (by linarith)).2.1
    rw [show (2 * (h + s) + (N : ℝ)) * (2 * (h + s) + N - 1) / 2 * (1 / 2 ^ 512) = (2 * (h + s) + N) * ((2 * (h + s) + N - 1) / 2 ^ 512) / 2 by ring]
    linarith
  · exact (S le_rfl (by linarith) (by linarith)).2.1
  · have a := (S (y := 0) le_rfl (by linarith) (by linarith)).2.2
    have : (3 * (h + s) + (N : ℝ)) * (1 / 2 ^ 512) ≤ 3 * (2 * h + n) * (1 / 2 ^ 512) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · rw [sq, mul_div_assoc]; exact (S n0 (by linarith) (by linarith)).1
theorem odd_mixed (q d h : ℕ) {N n : ℕ} (hN : N ≤ n) : 2 * max 0 ((Mix.mixed q d h).search 2 N (1 / 2 ^ 310)) ≤
    2 * (√((2 * h + n) / 2 ^ 310) + 2 * √(2 * d * q / 2 ^ 310)) ^ 2 := by
  have n1 : (N : ℝ) ≤ n := by exact_mod_cast hN
  simp only [Mix.mixed, Gains.quantum, Nat.cast_ofNat, mul_one_div]
  rw [max_eq_right (by positivity)]
  have : (N : ℝ) + 2 * h ≤ 2 * h + n := by linarith
  gcongr
theorem odd_counted (h : ℕ) {N n : ℕ} (hN : N ≤ n) : 2 * max 0 ((Gains.counted h).search 2 N (1 / 2 ^ 310)) ≤
    2 * (√((2 * h + n) / 2 ^ 310) + 2 * √(2 * 0 * 0 / 2 ^ 310)) ^ 2 := by
  have n1 : (N : ℝ) ≤ n := by exact_mod_cast hN
  simp only [Gains.counted, Nat.cast_ofNat, mul_one_div, mul_zero, zero_div, sqrt_zero, add_zero]
  rw [max_eq_right (by positivity), sq_sqrt (by positivity)]
  gcongr
end MoulinMajority.AnyDepth
