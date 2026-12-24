import Model.Smooth.Vec
import Model.Smooth.ExpBounds
set_option linter.unusedSectionVars false
namespace Sm.W
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

theorem cast_pow (a n : Nat) : ((a ^ n : Nat) : ℝ) = (a : ℝ) ^ n := Semiring.natCast_pow a n

theorem intCast_le {a b : Int} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) :=
  Real.ofRat_le.2 (Rat.intCast_le_intCast.2 h)

theorem ne_of_pos {c : ℝ} (hc : 0 < c) : c ≠ 0 := by grind
theorem pos_of_one_le {c : ℝ} (hc : 1 ≤ c) : 0 < c := by grind
theorem one_sub_pos {e : ℝ} (h : e < 1) : 0 < 1 - e := by grind
theorem one_add_nonneg {e : ℝ} (h : 0 ≤ e) : 0 ≤ 1 + e := by grind
theorem one_le_one_add {e : ℝ} (h : 0 ≤ e) : 1 ≤ 1 + e := by grind
theorem one_add_le {a b : ℝ} (h : a ≤ b) : 1 + a ≤ 1 + b := by grind
theorem sub_one_le (a : ℝ) : a - 1 ≤ a := by grind

theorem div_mul (a : ℝ) {c : ℝ} (hc : 0 < c) : a / c * c = a := by
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc, CommSemiring.mul_comm c⁻¹, Field.mul_inv_cancel (ne_of_pos hc),
    Semiring.mul_one]

theorem le_div {a b c : ℝ} (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c :=
  le_of_mul_le_mul_pos (by rw [div_mul b hc]; exact h) hc

theorem div_le {a b c : ℝ} (hc : 0 < c) (h : b ≤ a * c) : b / c ≤ a :=
  le_of_mul_le_mul_pos (by rw [div_mul b hc]; exact h) hc

theorem div_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : 0 < a / c := by
  rw [Field.div_eq_mul_inv]; exact Noise.mul_pos' ha (Noise.inv_pos' hc)

theorem div_nonneg {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) : 0 ≤ a / c :=
  le_div hc (by rw [Semiring.zero_mul]; exact ha)

theorem div_le_self {a c : ℝ} (ha : 0 ≤ a) (hc : 1 ≤ c) : a / c ≤ a := by
  apply div_le (pos_of_one_le hc)
  have := Noise.mul_le_left ha hc
  rwa [Semiring.mul_one] at this

theorem div_pow (n S k : Nat) (hS : 0 < S) : ((n : ℝ) / (S : ℝ)) ^ k = ((n ^ k : Nat) : ℝ) / ((S ^ k : Nat) : ℝ) := by
  have S0 : (0 : ℝ) < (S : ℝ) := cast_pos hS
  have i : (S : ℝ)⁻¹ ^ k = ((S : ℝ) ^ k)⁻¹ :=
    Field.eq_inv_of_mul_eq_one (by rw [CommSemiring.mul_comm]; exact Noise.pow_mul_inv_pow (ne_of_pos S0) k)
  rw [cast_pow, cast_pow, Field.div_eq_mul_inv, Field.div_eq_mul_inv, CommSemiring.mul_pow, i]

theorem mul_div (a b c : ℝ) : a * (b / c) = a * b / c := by
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Semiring.mul_assoc]

theorem core_alg {s s' g y e r : ℝ} (h1 : 0 ≤ s') (h2 : 0 < g) (h3 : 0 ≤ y) (h4 : y ≤ e)
    (hr : (1 + e) * (1 + e) * s' ≤ (1 - e) * (s * r)) : s' * g * (1 + y) * (1 + e) ≤ (1 - e) * (r * (s * g)) := by
  have a := Noise.mul_le_left (c := s' * g * (1 + e))
    (Noise.mul_nonneg' (Noise.mul_nonneg' h1 (Std.le_of_lt h2)) (by grind)) h4
  have b := Noise.mul_le_left (Std.le_of_lt h2) hr
  grind

theorem core_fin {Q u u' E F T R Gp : ℝ} (sm : Q * u' * E ≤ T * F) (h2 : T * F ≤ E * (R * Gp))
    (h4 : Q * E * u ≤ Q * E * u') : Q * u * E ≤ R * Gp * E := by grind

theorem R_alg1 {M t : ℝ} (a : 4 * M ≤ 25 * t) : (4 : ℝ) / 25 * M ≤ t := by grind
theorem R_lt : (851 : ℝ) / 10000 < 1 := by grind
theorem R_alg2 {s s' S r : ℝ} (s1 : 0 ≤ s') (S0 : 0 < S) (a : 1287 * s' * S ≤ r * S * (1000 * s)) :
    (1 + (851 : ℝ) / 10000) * (1 + 851 / 10000) * s' ≤ (1 - 851 / 10000) * (s * r) := by
  have c : 1287 * s' ≤ 1000 * (s * r) := by
    apply le_of_mul_le_mul_pos _ S0
    grind
  generalize s * r = w at *
  clear a
  grind

theorem S_lt {e : ℝ} (_h0 : 0 < e) (h : 16384 * e ≤ 1) : e < 1 := by grind
theorem S_alg {s e : ℝ} (s1 : 0 ≤ s) (h0 : 0 < e) (h : 16384 * e ≤ 1) :
    (1 + e) * (1 + e) * s ≤ (1 - e) * (s * (1 + 4 * e)) := by
  have := Noise.mul_nonneg' (Noise.mul_nonneg' s1 (Std.le_of_lt h0)) (show 0 ≤ 1 - 5 * e by grind)
  grind
theorem S_a1 {e : ℝ} (h0 : 0 < e) : 0 ≤ 4 * e := by grind
theorem S_a2 {e : ℝ} (h : 16384 * e ≤ 1) (_h0 : 0 < e) : 2 * (2048 * (4 * e)) ≤ 1 := by grind
theorem S_a3 {e y : ℝ} (h0 : 0 < e) (a : y ≤ 1 + 2 * (2048 * (4 * e))) : y - 1 ≤ 16384 * e := by grind

theorem B_eq1 {t b : ℝ} (x1 : t ≠ 0) (x2 : b ≠ 0) : (1 : ℝ) / (8 * (t / (b * b))) = b * b / (8 * t) := by grind
theorem B_eq2 {t b : ℝ} (x1 : t ≠ 0) (x2 : b ≠ 0) : (1 : ℝ) / (t / (b * b)) = b * b / t := by grind
theorem B_alg1 {x y z S : ℝ} (S0 : 0 < S) (c : 2 * (x * S) * S ≤ z * S * (S - y * S)) : 2 * x ≤ (1 - y) * z := by
  apply le_of_mul_le_mul_pos _ (Noise.mul_pos' S0 S0)
  grind
theorem B_alg2 {y z r s g S S' : ℝ} (S0 : 0 < S) (S1 : 0 < S') (r0 : 0 ≤ r) (s0 : 0 ≤ s) (hy : y ≤ z)
    (hg : (250662827 : ℝ) / 100000000 ≤ g)
    (c : S * (S' + z * S') * 100000000 ≤ r * S * (S' * s * 250662827)) : 1 + y ≤ r * (s * g) := by
  have g1 := Noise.mul_le_left (Noise.mul_nonneg' r0 s0) hg
  have k : (1 + z) * 100000000 ≤ r * s * 250662827 := by
    apply le_of_mul_le_mul_pos _ (Noise.mul_pos' S0 S1)
    clear g1
    grind
  rw [← Semiring.mul_assoc]
  generalize r * s = w at *
  generalize w * g = v at *
  clear c
  grind

theorem T_alg {C P W y z E D wt : ℝ} (hE : 0 < E) (hD : 0 < D) (a : C * P * W * y ≤ C * P * W * z)
    (c : C * (P * E) * (z * D) * W ≤ wt * E * D) : C * (P * y) * W ≤ wt := by
  have b : C * P * W * z ≤ wt := by
    apply le_of_mul_le_mul_pos _ (Noise.mul_pos' hE hD)
    clear a
    grind
  clear c
  grind

theorem pi_alg {Q u N D Gp : ℝ} (hQ : 0 < Q) (hD : 0 < D) (h : Q * u ≤ N / D * Gp) : u ≤ N / (Q * D) * Gp := by
  have e : N / (Q * D) * Q = N / D := by
    have := ne_of_pos hQ; have := ne_of_pos hD; grind
  apply le_of_mul_le_mul_pos _ hQ
  rw [← e] at h
  generalize N / (Q * D) = p at *
  clear e
  grind

theorem fin_alg {av a s η V : ℝ} (h : av ≤ a + s) (ha : a ≤ 1 + 2 * (3840 * η)) (hV : 0 ≤ V)
    (hs : s * (V * 8192) ≤ 7935) (hη : 245760 * V * η ≤ 1) : (av - 1) * V ≤ 1 := by
  have b := Noise.mul_le_right hV (show av - 1 ≤ 7680 * η + s by grind)
  grind
theorem fin_a1 {η : ℝ} (h : 16384 * η ≤ 1) (_h0 : 0 < η) : 2 * (3840 * η) ≤ 1 := by grind
theorem fin_a2 : (255 : ℝ) * 1 + 7680 ≤ 7935 := by grind

theorem inv_two_pow {k : Nat} (hk : 0 < k) :
    (0 : ℝ) < ((2 ^ (27 * k) : Nat) : ℝ)⁻¹ ∧ 16384 * ((2 ^ (27 * k) : Nat) : ℝ)⁻¹ ≤ 1 := by
  have N0 : (0 : ℝ) < ((2 ^ (27 * k) : Nat) : ℝ) := cast_pos (Nat.two_pow_pos _)
  have m := Field.mul_inv_cancel (ne_of_pos N0)
  have i := Noise.inv_pos' N0
  have l : ((16384 : Nat) : ℝ) ≤ ((2 ^ (27 * k) : Nat) : ℝ) :=
    cast_le (Nat.le_trans (by decide : 16384 ≤ 2 ^ 27) (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [cast_ofNat 16384] at l
  have := Noise.mul_le_right (Std.le_of_lt i) l
  exact ⟨i, by rw [← m]; exact this⟩

theorem le_inv {x N : ℝ} (N0 : 0 < N) (h : x * N ≤ 1) : x ≤ N⁻¹ := by
  have c := le_div N0 h
  rwa [Field.div_eq_mul_inv 1, Semiring.one_mul] at c

theorem S_pow {k : Nat} (hk : 0 < k) :
    (1 : ℝ) ≤ (1 + 4 * ((2 ^ (27 * k) : Nat) : ℝ)⁻¹) ^ 256 ∧
    ((1 + 4 * ((2 ^ (27 * k) : Nat) : ℝ)⁻¹) ^ 256) ^ 8 - 1 ≤ ((2 ^ 14 : Nat) : ℝ) / ((2 ^ (27 * k) : Nat) : ℝ) := by
  obtain ⟨i0, i1⟩ := inv_two_pow hk
  rw [Field.div_eq_mul_inv, ← Noise.pow_mul', show 2 ^ 14 = 16384 from rfl, cast_ofNat 16384]
  generalize ((2 ^ (27 * k) : Nat) : ℝ)⁻¹ = e at *
  refine ⟨Noise.one_le_pow' (one_le_one_add (S_a1 i0)) 256, S_a3 i0 ?_⟩
  have a := one_add_pow_le (x := 4 * e) (S_a1 i0) 2048 (by rw [cast_ofNat 2048]; exact S_a2 i1 i0)
  rw [cast_ofNat 2048] at a
  exact a

theorem term_le {C N₁ D₁ N₂ D₂ W wt : Nat} {y : ℝ} (h1 : 0 < D₁) (h2 : 0 < D₂) (hy : y ≤ (N₂ : ℝ) / (D₂ : ℝ))
    (h : C * N₁ ^ 7 * N₂ * W ≤ wt * D₁ ^ 7 * D₂) :
    (C : ℝ) * (((N₁ : ℝ) / (D₁ : ℝ)) ^ 7 * y) * (W : ℝ) ≤ (wt : ℝ) := by
  have d1 : (0 : ℝ) < (D₁ : ℝ) := cast_pos h1
  have d2 : (0 : ℝ) < (D₂ : ℝ) := cast_pos h2
  have c := cast_le (K := ℝ) h
  rw [cast_mul, cast_mul, cast_mul, cast_mul, cast_mul, cast_pow, cast_pow] at c
  have m1 : ((N₁ : ℝ) / (D₁ : ℝ)) ^ 7 * (D₁ : ℝ) ^ 7 = (N₁ : ℝ) ^ 7 := by rw [← CommSemiring.mul_pow, div_mul _ d1]
  have m2 := div_mul (N₂ : ℝ) d2
  have p0 := pow_nonneg' (div_nonneg (cast_nonneg (K := ℝ) N₁) d1) 7
  have a := Noise.mul_le_left (Noise.mul_nonneg' (Noise.mul_nonneg' (cast_nonneg (K := ℝ) C) p0) (cast_nonneg (K := ℝ) W)) hy
  exact T_alg (Noise.pow_pos' d1 7) d2 a (by rw [m1, m2]; exact c)

theorem le_div_succ_mul (x : Nat) {y : Nat} (hy : 0 < y) : x ≤ (x / y + 1) * y := by
  have := Nat.lt_div_mul_add (a := x) hy
  rw [Nat.add_mul]; omega

end Sm.W
