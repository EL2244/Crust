import NistP.Models.Vartime.P521Avx2
import NistP.Models.Vartime.Spaced
/-!
# P-521, AVX2, variable time: the additions, and the relations under which one of them is exceptional

Both routines add without tests.  `Mul2Apart` and `HalfApart` say that the operands of each addition are neither equal nor opposite;
`mul2Rels` and `halfRels` list the relations among the points under which this fails.
-/
set_option exponentiation.threshold 600

namespace NistP.Models.Vartime.P521Avx2

/-- The digit of window `j` of ten signs. -/
def sd (x j : ℕ) : ℤ := 2 * (ten x j : ℤ) - 1023

/-- What the windows of signs have added down to window `j` of `m`. -/
def sp (x m j : ℕ) : ℤ := 2 * (x / 1024 ^ j : ℕ) + 1 - 1024 ^ (m - j)

/-- The same for the digits of `2 y + 1`. -/
def gp (s : Bool) (y j : ℕ) : ℤ := sgn s * (2 * (y / 1024 ^ j : ℕ) + 1)

theorem ten_lt' (x j : ℕ) : ten x j < 1024 := Nat.mod_lt _ (by norm_num)

theorem peel' (x j : ℕ) : ((x / 1024 ^ j : ℕ) : ℤ) = 1024 * (x / 1024 ^ (j + 1) : ℕ) + ten x j := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ten]; omega

theorem sp_step {x m j : ℕ} (h : j < m) : sp x m j = 1024 * sp x m (j + 1) + sd x j := by
  rw [sp, sp, sd, peel' x j, show m - j = m - (j + 1) + 1 by omega, pow_succ]; ring

theorem gp_step {s : Bool} {y m j : ℕ} (h : j + 1 < m) : gp s y j = 1024 * gp s y (j + 1) + digit s y m j := by
  rw [gp, gp, digit, ite_eq_right (by omega), peel' y j]; ring

theorem top' {x m : ℕ} (h : x < 1024 ^ (m + 1)) : x / 1024 ^ m = ten x m :=
  (Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_succ]))).symm

theorem sp_top {x m : ℕ} (h : x < 1024 ^ (m + 1)) : sp x (m + 1) m = sd x m := by
  rw [sp, sd, top' h, Nat.add_sub_cancel_left]; ring

theorem gp_top {s : Bool} {y m : ℕ} (h : y < 1024 ^ (m + 1)) : gp s y m = digit s y (m + 1) m := by
  rw [gp, digit, ite_eq_left rfl, top' h]

theorem sd_odd (x j : ℕ) : sd x j % 2 = 1 ∧ (sd x j).natAbs < 1024 := by
  have := ten_lt' x j
  unfold sd; omega

theorem digit_odd' (s : Bool) (x m j : ℕ) : digit s x m j % 2 = 1 ∧ (digit s x m j).natAbs < 2048 := by
  have := ten_lt' x j
  unfold digit sgn; split <;> split <;> omega

theorem sp_abs {x m j : ℕ} (h : x < 1024 ^ m) (hj : j ≤ m) : (sp x m j).natAbs < 1024 ^ (m - j) := by
  have a : x / 1024 ^ j < 1024 ^ (m - j) := Nat.div_lt_of_lt_mul (by rwa [← pow_add, Nat.add_sub_cancel' hj])
  have e : (1024 : ℤ) ^ (m - j) = ((1024 ^ (m - j) : ℕ) : ℤ) := by push_cast; rfl
  rw [sp, e]
  generalize x / 1024 ^ j = q at a ⊢
  generalize 1024 ^ (m - j) = B at a ⊢
  omega

theorem ten_shift' (y j : ℕ) : ten (1024 * y + 512) (j + 1) = ten y j := by
  unfold ten
  rw [pow_succ' 1024 j, ← Nat.div_div_eq_div_mul, show (1024 * y + 512) / 1024 = y by omega]

theorem sd_shift (y j : ℕ) : sd (1024 * y + 512) (j + 1) = sd y j := by rw [sd, sd, ten_shift']

theorem sd_shift_zero (y : ℕ) : sd (1024 * y + 512) 0 = 1 := by
  unfold sd ten
  rw [pow_zero, Nat.div_one, show (1024 * y + 512) % 1024 = 512 by omega]; rfl

/-! ## `a G + b P` -/

/-- The additions of `[a] G + [b] P`: the window and the digit of `G` in each lane, the ladder, and `P` taken off again. -/
structure Mul2Apart (P : P521.Point) (s : Bool) (x y : ℕ) (even : Bool) : Prop where
  lane : ∀ j < 52, Spaced (sd x j • P) (digit s y 52 j • P521.G)
  step : ∀ j < 51, Spaced ((1024 : ℤ) • (sp x 52 (j + 1) • P + gp s y (j + 1) • P521.G)) (sd x j • P + digit s y 52 j • P521.G)
  last : even = true → Spaced (sp x 52 0 • P + gp s y 0 • P521.G) P

/-- Coefficients of `G` and of the point. -/
def rels2 (s : Bool) (x y : ℕ) (even : Bool) : List (ℤ × ℤ) :=
  (List.range 52).flatMap (fun j => diffSum (0, sd x j) (digit s y 52 j, 0)) ++
  (List.range 51).flatMap (fun j => diffSum (1024 * gp s y (j + 1), 1024 * sp x 52 (j + 1)) (digit s y 52 j, sd x j)) ++
  if even then diffSum (gp s y 0, sp x 52 0) (0, 1) else []

/-- The relations `α G + β P = 0` under which `[a] G + [b] P` may come out with `Z = 0`. -/
def mul2Rels (a b : ℕ) : List (ℤ × ℤ) :=
  let A := makeOdd params521.n a
  let K := makeShort 520 params521.n b
  (rels2 A.2 (K.1 / 2 + 2 ^ 519) (A.1 / 2) (K.1 % 2 == 0)).map fun r => (r.1, r.2 * sgn K.2)

theorem apart_of_both {P : P521.Point} {u v : ℤ × ℤ} (h : ∀ r ∈ diffSum u v, r.1 • P521.G + r.2 • P ≠ 0) {A B : P521.Point}
    (hA : A = u.1 • P521.G + u.2 • P) (hB : B = v.1 • P521.G + v.2 • P) : Spaced A B := by
  subst hA hB
  refine ⟨fun e => h (u - v) (by simp [diffSum]) ?_, fun e => h (u + v) (by simp [diffSum]) ?_⟩ <;> rw [← e] <;>
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> module

theorem Mul2Apart.of_rels {P : P521.Point} {s x y even} (h : ∀ r ∈ rels2 s x y even, r.1 • P521.G + r.2 • P ≠ 0) :
    Mul2Apart P s x y even := by
  simp only [rels2, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range] at h
  refine ⟨fun j hj => apart_of_both (h.1.1 j hj) (by module) (by module),
    fun j hj => apart_of_both (h.1.2 j hj) (by module) (by module), fun e => ?_⟩
  have := h.2
  rw [e, ite_eq_left rfl] at this
  exact apart_of_both this (by module) (by module)

theorem mul2Rels_length (a b : ℕ) : (mul2Rels a b).length ≤ 208 := by
  simp only [mul2Rels, rels2, List.length_map, List.length_append, List.length_flatMap, diffSum, List.length_cons, List.length_nil,
    List.map_const', List.length_range, List.sum_replicate]
  split <;> simp

/-- STATUS: For `0 < b < n` the coefficient of the point does not vanish modulo `n` in any relation of `mul2Rels a b`. -/
theorem mul2Rels_ne (a : ℕ) {b : ℕ} (h0 : b ≠ 0) (hb : b < P521.n) : ∀ r ∈ mul2Rels a b, ¬ (P521.n : ℤ) ∣ r.2 := by
  obtain ⟨lt, z, -⟩ := makeShort_spec (t := 520) (n := params521.n) (by decide +kernel) hb
  have e : 1024 ^ 52 = 2 * 2 ^ 519 ∧ 2 ^ 520 = 2 * 2 ^ 519 ∧ 2 * 2 ^ 519 + 2048 < P521.n := by decide +kernel
  simp only [mul2Rels, List.forall_mem_map]
  generalize makeShort 520 params521.n b = K at *
  have k0 : K.1 ≠ 0 := fun c => h0 (z.1 c)
  have sg : ∀ c : ℤ, c ≠ 0 → c.natAbs < P521.n → ¬ (P521.n : ℤ) ∣ c * sgn K.2 := fun c h1 h2 => by
    refine not_dvd ?_ ?_ <;> unfold sgn <;> split <;> simpa
  have hx : K.1 / 2 + 2 ^ 519 < 1024 ^ 52 := by omega
  simp only [rels2, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range, diffSum, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, Prod.snd_sub, Prod.snd_add]
  refine ⟨⟨fun j _ => ?_, fun j hj => ?_⟩, ?_⟩
  · have := sd_odd (K.1 / 2 + 2 ^ 519) j
    exact ⟨sg _ (by omega) (by omega), sg _ (by omega) (by omega)⟩
  · have := sd_odd (K.1 / 2 + 2 ^ 519) j
    have a := sp_abs hx (j := j + 1) (by omega)
    have p : 1024 * 1024 ^ (52 - (j + 1)) ≤ 1024 ^ 52 := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact ⟨sg _ (by omega) (by omega), sg _ (by omega) (by omega)⟩
  · split
    · rename_i ev
      have v : sp (K.1 / 2 + 2 ^ 519) 52 0 = K.1 + 1 := by
        have : (1024 : ℤ) ^ 52 = 2 * ((2 ^ 519 : ℕ) : ℤ) := by exact_mod_cast e.1
        simp only [beq_iff_eq] at ev
        rw [sp, pow_zero, Nat.div_one, Nat.sub_zero, this]; omega
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Prod.snd_sub, Prod.snd_add, v]
      exact ⟨sg _ (by omega) (by omega), sg _ (by omega) (by omega)⟩
    · exact nofun

/-! ## Four multiples of half the length -/

/-- The signs of an odd number in the 28 lanes; lane 0 is idle, and holds the point itself. -/
def lanes (k : ℕ) : ℕ := 1024 * (k / 2 + 2 ^ 269) + 512

/-- The additions: the window and the digit of the fixed point in each lane, the lanes of the two points, and the ladder.
`2 l + 1` and `2 h + 1` are the numbers for `G` and `H`. -/
structure HalfApart (P Q H : P521.Point) (s : Bool) (k₀ k₁ l h : ℕ) : Prop where
  first : ∀ i < 28, Spaced (sd (lanes k₀) i • P) (digit s l 27 (i - 1) • P521.G)
  second : ∀ i < 28, Spaced (sd (lanes k₁) i • Q) (digit s h 27 (i - 1) • H)
  cross : ∀ i < 28, Spaced (sd (lanes k₀) i • P + digit s l 27 (i - 1) • P521.G) (sd (lanes k₁) i • Q + digit s h 27 (i - 1) • H)
  step : ∀ j < 26, Spaced ((1024 : ℤ) • (sp (k₀ / 2 + 2 ^ 269) 27 (j + 1) • P + gp s l (j + 1) • P521.G +
      (sp (k₁ / 2 + 2 ^ 269) 27 (j + 1) • Q + gp s h (j + 1) • H)))
    (sd (k₀ / 2 + 2 ^ 269) j • P + digit s l 27 j • P521.G + (sd (k₁ / 2 + 2 ^ 269) j • Q + digit s h 27 j • H))

/-- Coefficients of the two points, of `G` and of `H`. -/
def rels4 (s : Bool) (k₀ k₁ l h : ℕ) : List (ℤ × ℤ × ℤ × ℤ) :=
  (List.range 28).flatMap (fun i =>
    diffSum (sd (lanes k₀) i, 0, 0, 0) (0, 0, digit s l 27 (i - 1), 0) ++ diffSum (0, sd (lanes k₁) i, 0, 0) (0, 0, 0, digit s h 27 (i - 1)) ++
    diffSum (sd (lanes k₀) i, 0, digit s l 27 (i - 1), 0) (0, sd (lanes k₁) i, 0, digit s h 27 (i - 1))) ++
  (List.range 26).flatMap fun j =>
    diffSum (1024 * sp (k₀ / 2 + 2 ^ 269) 27 (j + 1), 1024 * sp (k₁ / 2 + 2 ^ 269) 27 (j + 1), 1024 * gp s l (j + 1), 1024 * gp s h (j + 1))
      (sd (k₀ / 2 + 2 ^ 269) j, sd (k₁ / 2 + 2 ^ 269) j, digit s l 27 j, digit s h 27 j)

theorem apart_of_both4 {P Q H : P521.Point} {u v : ℤ × ℤ × ℤ × ℤ}
    (h : ∀ r ∈ diffSum u v, r.1 • P + r.2.1 • Q + r.2.2.1 • P521.G + r.2.2.2 • H ≠ 0) {A B : P521.Point}
    (hA : A = u.1 • P + u.2.1 • Q + u.2.2.1 • P521.G + u.2.2.2 • H) (hB : B = v.1 • P + v.2.1 • Q + v.2.2.1 • P521.G + v.2.2.2 • H) :
    Spaced A B := by
  subst hA hB
  refine ⟨fun e => h (u - v) (by simp [diffSum]) ?_, fun e => h (u + v) (by simp [diffSum]) ?_⟩ <;> rw [← e] <;>
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> module

theorem HalfApart.of_rels {P Q H : P521.Point} {s k₀ k₁ l h}
    (a : ∀ r ∈ rels4 s k₀ k₁ l h, r.1 • P + r.2.1 • Q + r.2.2.1 • P521.G + r.2.2.2 • H ≠ 0) : HalfApart P Q H s k₀ k₁ l h := by
  simp only [rels4, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range] at a
  exact ⟨fun i hi => apart_of_both4 (a.1 i hi).1.1 (by module) (by module),
    fun i hi => apart_of_both4 (a.1 i hi).1.2 (by module) (by module),
    fun i hi => apart_of_both4 (a.1 i hi).2 (by module) (by module), fun j hj => apart_of_both4 (a.2 j hj) (by module) (by module)⟩

/-- In each relation the coefficient of one of the two points is odd and short. -/
theorem rels4_odd (s : Bool) {k₀ k₁ : ℕ} (l h : ℕ) (b₀ : k₀ < 2 ^ 270) : ∀ r ∈ rels4 s k₀ k₁ l h,
    r.1 % 2 = 1 ∧ r.1.natAbs < 2 ^ 271 ∨ r.2.1 % 2 = 1 ∧ r.2.1.natAbs < 2 ^ 271 := by
  have e : 1024 ^ 27 = 2 * 2 ^ 269 ∧ 2 ^ 270 = 2 * 2 ^ 269 ∧ 2 ^ 271 = 4 * 2 ^ 269 ∧ 1024 < 2 ^ 269 := by decide +kernel
  simp only [rels4, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range, diffSum, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, Prod.snd_sub, Prod.snd_add, Prod.fst_sub, Prod.fst_add]
  refine ⟨fun i _ => ?_, fun j hj => ?_⟩
  · have := sd_odd (lanes k₀) i
    have := sd_odd (lanes k₁) i
    omega
  · have := sd_odd (k₀ / 2 + 2 ^ 269) j
    have a := sp_abs (x := k₀ / 2 + 2 ^ 269) (m := 27) (j := j + 1) (by omega) (by omega)
    have p : 1024 * 1024 ^ (27 - (j + 1)) ≤ 1024 ^ 27 := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- The numbers and signs that the routine accepts; `s t` is the sign of number `t`. -/
def HalfFits (k : ℕ → ℕ) (s : ℕ → Bool) : Prop :=
  k 0 % 2 = 1 ∧ k 1 % 2 = 1 ∧ k 0 < 2 ^ 262 ∧ k 1 < 2 ^ 262 ∧ k 2 < 2 ^ 260 ∧ k 3 < 2 ^ 262 ∧ s 2 = s 3 ∧
    k 2 + 2 ^ 260 * k 3 ≤ params521.n ∧ 2 ^ 260 ≤ (makeOdd params521.n (k 2 + 2 ^ 260 * k 3)).1

/-- The halves `l, h` with `A = (2 l + 1) + 2 ^ 260 (2 h + 1)`. -/
def lowHalf (A : ℕ) : ℕ := (A % 2 ^ 260 + 2 ^ 260 * (1 - A / 2 ^ 260 % 2)) / 2
def highHalf (A : ℕ) : ℕ := (A / 2 ^ 260 - (1 - A / 2 ^ 260 % 2)) / 2

/-- The relations `α P + β Q + γ G + δ 2 ^ 260 G = 0` under which the sum of four multiples may come out with `Z = 0`. -/
def halfRels4 (k : ℕ → ℕ) (s : ℕ → Bool) : List (ℤ × ℤ × ℤ × ℤ) :=
  let A := makeOdd params521.n (k 2 + 2 ^ 260 * k 3)
  (rels4 (A.2 ^^ s 2) (k 0) (k 1) (lowHalf A.1) (highHalf A.1)).map fun r => (r.1 * sgn (s 0), r.2.1 * sgn (s 1), r.2.2)

/-- The same as relations `α P + β Q + γ G = 0`; bit `t` of `s` is the sign of number `t`. -/
def halfRels (k : ℕ → ℕ) (s : ℕ) : List (ℤ × ℤ × ℤ) :=
  (halfRels4 k s.testBit).map fun r => (r.1, r.2.1, r.2.2.1 + r.2.2.2 * 2 ^ 260)

end NistP.Models.Vartime.P521Avx2
