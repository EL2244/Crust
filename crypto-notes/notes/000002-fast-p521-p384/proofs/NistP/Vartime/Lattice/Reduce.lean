import NistP.Vartime.Lattice.Round
import Mathlib.Data.Int.ModEq
/-! # The rounds of the lattice reduction on integers -/
namespace NistP.Vartime.Lattice

/-- The state between two rounds. -/
structure Basis (n e : ℤ) (l : ℕ) (A s B t : ℤ) : Prop where
  shape : Shape n A s B t
  B0 : 0 ≤ B
  An : A ≤ n
  Bn : B < n
  low : 3 * 2 ^ l ≤ 4 * A
  cA : s * e ≡ A [ZMOD n]
  cB : t * e ≡ B [ZMOD n]

/-- A vector of the lattice that is long and yet has a small product. -/
def Large (n e : ℤ) (l : ℕ) : Prop := ∃ v r : ℤ, 0 < v ∧ 2 ^ l ≤ r ∧ 2 ^ 27 * (r * v) ≤ n ∧ (v * e ≡ r [ZMOD n] ∨ v * e + r ≡ 0 [ZMOD n])

/-- How far `r` rounds get. -/
def Progress (bits l r : ℕ) (A B : ℤ) : Prop :=
  B < 2 ^ l ∨ (max A B < 2 ^ (l + 31) ∧ B < 2 ^ (l + 1)) ∨
  ∃ m, max A B < 2 ^ m ∧ (m + 29 * r ≤ bits ∨ m = l + 31 ∧ l + 3 + 29 * r ≤ bits)

/-- The order is just below a power of two. -/
structure Order (n : ℤ) (bits l : ℕ) : Prop where
  lt : n < 2 ^ bits
  gt : (2 ^ 63 + 2 ^ 34) * 2 ^ (bits - 64) < n
  ge : 128 ≤ l
  le : l + 59 ≤ bits
  odd : n % 2 = 1

variable {n e A s B t : ℤ} {bits l : ℕ}

theorem Order.room (o : Order n bits l) {j : ℕ} (hj : j + 28 ≤ bits) : 2 ^ 27 * 2 ^ j ≤ n := by
  have : (2 : ℤ) ^ 27 * 2 ^ j ≤ 2 ^ 63 * 2 ^ (bits - 64) := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by have := o.ge; have := o.le; omega)
  have p : (0 : ℤ) < 2 ^ (bits - 64) := by positivity
  linarith [o.gt]

theorem Basis.start (o : Order n bits l) (h0 : 0 ≤ e) (h1 : e < n) : Basis n e l n 0 e 1 ∧ Progress bits l 0 n e := by
  have n0 : 0 < n := by linarith
  have : (2 : ℤ) ^ l ≤ 2 ^ 63 * 2 ^ (bits - 64) := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by have := o.ge; have := o.le; omega)
  have p : (0 : ℤ) < 2 ^ (bits - 64) := by positivity
  have := o.gt
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, h0, le_rfl, h1, by linarith, by simp [Int.ModEq], by simp [Int.ModEq]⟩,
    .inr (.inr ⟨bits, max_lt o.lt (h1.trans o.lt), .inl (by simp)⟩)⟩ <;> simp [abs_of_pos n0, abs_of_nonneg h0] <;> linarith

theorem Basis.A0 (h : Basis n e l A s B t) : 0 < A := by
  have := h.low
  have : (0 : ℤ) < 2 ^ l := by positivity
  linarith

theorem Basis.t_ne (h : Basis n e l A s B t) : t ≠ 0 := by
  rintro rfl
  have n0 : 0 < n := h.B0.trans_lt h.Bn
  have := h.cB
  rw [zero_mul, Int.ModEq, Int.zero_emod, Int.emod_eq_of_lt h.B0 h.Bn] at this
  have d := h.shape.det
  rw [← this] at d
  simp at d
  linarith

theorem Basis.large (h : Basis n e l A s B t) (hB : 2 ^ l ≤ B) (k : 2 ^ 27 * (B * |t|) ≤ n) : Large n e l := by
  refine ⟨|t|, B, abs_pos.2 h.t_ne, hB, k, ?_⟩
  rcases abs_cases t with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a]
  · exact .inl h.cB
  · exact .inr (by simpa using (h.cB.neg.add_right B))

/-- The top bits of the two numbers, if the longer one has `T` places. -/
theorem Basis.top127 (o : Order n bits l) (h : Basis n e l A s B t) (hB : 2 ^ l ≤ B) {T : ℕ} (top : Top (max A B) (T - 1)) :
    (l < T ∧ T ≤ bits) ∧ Top127 A B (A / 2 ^ (T - 127)) (B / 2 ^ (T - 127)) (2 ^ (T - 127)) (2 ^ l) (T - l) ∧
      2 ^ 63 ≤ max (A / 2 ^ (T - 127) / 2 ^ 63) (B / 2 ^ (T - 127) / 2 ^ 63) := by
  have l0 := o.ge
  have a := top.le_of (le_max_of_le_right hB)
  have b := top.lt_of (max_lt (h.An.trans_lt o.lt) (h.Bn.trans o.lt))
  have c0 : (0 : ℤ) < 2 ^ (T - 127) := by positivity
  have e : (2 : ℤ) ^ (T - 1) = 2 ^ 126 * 2 ^ (T - 127) := by rw [← pow_add]; exact congrArg ((2 : ℤ) ^ ·) (by omega)
  obtain ⟨t1, t2⟩ := top
  rw [e] at t1 t2
  refine ⟨⟨by omega, by omega⟩, ⟨c0, h.A0.le, h.B0, Int.ediv_mul_le _ c0.ne', Int.lt_ediv_add_one_mul_self _ c0, Int.ediv_mul_le _ c0.ne',
    Int.lt_ediv_add_one_mul_self _ c0, Int.ediv_lt_of_lt_mul c0 (by linarith [le_max_left A B]),
    Int.ediv_lt_of_lt_mul c0 (by linarith [le_max_right A B]), by rw [← pow_add, ← pow_add]; exact congrArg ((2 : ℤ) ^ ·) (by omega), by omega⟩, ?_⟩
  rcases le_max_iff.1 t1 with k | k <;> have := Int.le_ediv_of_mul_le c0 k
  exacts [le_max_of_le_left (by omega), le_max_of_le_right (by omega)]

theorem Basis.next (o : Order n bits l) (h : Basis n e l A s B t) (hB : 2 ^ l ≤ B) {T : ℕ} (top : Top (max A B) (T - 1)) {P0 Q0 P1 Q1 σ ρ : ℤ}
    (k : Next n A s B t (2 ^ (T - 127)) (2 ^ l) (T - l) P0 Q0 P1 Q1) (hσ : σ = 1 ∨ σ = -1) (hρ : ρ = 1 ∨ ρ = -1)
    (h0 : 0 ≤ σ * (P0 * A + Q0 * B)) (h1 : 0 ≤ ρ * (P1 * A + Q1 * B)) :
    Basis n e l (σ * (P0 * A + Q0 * B)) (σ * (P0 * s + Q0 * t)) (ρ * (P1 * A + Q1 * B)) (ρ * (P1 * s + Q1 * t)) ∧
    ∀ r, Progress bits l r A B → Large n e l ∨ Progress bits l (r + 1) (σ * (P0 * A + Q0 * B)) (ρ * (P1 * A + Q1 * B)) := by
  obtain ⟨⟨t1, t2⟩, -⟩ := h.top127 o hB top
  have l0 := o.ge
  have S0 : (0 : ℤ) < 2 ^ l := by positivity
  have low := k.low
  obtain rfl : σ = 1 := hσ.resolve_right fun c => by rw [c] at h0; linarith
  have eB : |P1 * A + Q1 * B| = ρ * (P1 * A + Q1 * B) := by
    rcases hρ with rfl | rfl
    exacts [by rw [abs_of_nonneg (by linarith), one_mul], by rw [abs_of_nonpos (by linarith), neg_one_mul]]
  have et : |P1 * s + Q1 * t| = |ρ * (P1 * s + Q1 * t)| := by rcases hρ with rfl | rfl <;> simp only [one_mul, neg_one_mul, abs_neg]
  have small : (2 ^ 63 + 2 ^ 34) * (2 ^ 63 * 2 ^ (T - 127)) < n ∧ (2 ^ 63 + 2 ^ 34) * (2 ^ 63 * 2 ^ (T - 127)) < (2 : ℤ) ^ T := by
    have a : (2 : ℤ) ^ 63 * 2 ^ (T - 127) ≤ 2 ^ (bits - 64) := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have b : (2 : ℤ) ^ T = 2 ^ 64 * (2 ^ 63 * 2 ^ (T - 127)) := by rw [← pow_add, ← pow_add]; exact congrArg ((2 : ℤ) ^ ·) (by omega)
    have : (0 : ℤ) < 2 ^ 63 * 2 ^ (T - 127) := by positivity
    exact ⟨by linarith [o.gt], by linarith⟩
  have cong (p q : ℤ) : (p * s + q * t) * e ≡ p * A + q * B [ZMOD n] := by
    simpa only [add_mul, mul_assoc] using (h.cA.mul_left p).add (h.cB.mul_left q)
  have g := k.g
  have near := k.near
  have far := k.far
  rw [eB] at g near far
  rw [et] at far
  have b : Basis n e l (1 * (P0 * A + Q0 * B)) (1 * (P0 * s + Q0 * t)) (ρ * (P1 * A + Q1 * B)) (ρ * (P1 * s + Q1 * t)) :=
    ⟨k.shape.signs (.inl rfl) hρ, h1, by rcases k.a with a | a <;> linarith [max_le h.An h.Bn.le, small.1], by linarith [small.1],
      by linarith, by simpa only [mul_assoc] using (cong P0 Q0).mul_left 1, by simpa only [mul_assoc] using (cong P1 Q1).mul_left ρ⟩
  refine ⟨b, fun r p => ?_⟩
  have mT : max A B < 2 ^ T := top.2.trans_le (two_mul_pow_le (by omega))
  rcases le_or_gt (T - l) 31 with d | d
  · have : (2 : ℤ) ^ T ≤ 2 ^ (l + 31) := pow_le_pow_right₀ (by norm_num) (by omega)
    refine .inr (.inr (.inl ⟨max_lt ?_ (by linarith [small.2]), by rw [pow_succ']; exact near d⟩))
    rcases k.a with a | a <;> linarith [small.2]
  · have hr : T + 29 * r ≤ bits := by
      rcases p with p | ⟨p, -⟩ | ⟨m, p, q⟩
      · exact absurd hB (not_le.2 p)
      · have := top.lt_of p; omega
      · have := top.lt_of p; omega
    rcases far d with a | ⟨a, a'⟩ | ⟨a, a'⟩
    · rcases le_or_gt (2 ^ l) (ρ * (P1 * A + Q1 * B)) with c | c
      exacts [.inl (b.large c a), .inr (.inl c)]
    · exact .inr (.inr (.inr ⟨l + 31, by rw [pow_add]; exact max_lt (by linarith) (by linarith), .inr ⟨rfl, by omega⟩⟩))
    · have : (2 : ℤ) ^ (T - 29) = 2 ^ 98 * 2 ^ (T - 127) := by rw [← pow_add]; exact congrArg ((2 : ℤ) ^ ·) (by omega)
      exact .inr (.inr (.inr ⟨T - 29, by rw [this]; exact max_lt (by linarith) a', .inl (by omega)⟩))

/-- A round leaves the second number 27 bits shorter than the order, whatever the quotients are. -/
theorem Basis.cut (o : Order n bits l) (h : Basis n e l A s B t) (hB : 2 ^ l ≤ B) {T : ℕ} (top : Top (max A B) (T - 1)) {P0 Q0 P1 Q1 ρ A' s' : ℤ}
    (k : Next n A s B t (2 ^ (T - 127)) (2 ^ l) (T - l) P0 Q0 P1 Q1) (hρ : ρ = 1 ∨ ρ = -1)
    (b : Basis n e l A' s' (ρ * (P1 * A + Q1 * B)) (ρ * (P1 * s + Q1 * t))) : 2 ^ 27 * (ρ * (P1 * A + Q1 * B)) ≤ n := by
  obtain ⟨⟨t1, t2⟩, -⟩ := h.top127 o hB top
  have l0 := o.ge
  have l1 := o.le
  have le : ρ * (P1 * A + Q1 * B) ≤ |P1 * A + Q1 * B| := by
    rcases hρ with rfl | rfl
    exacts [by rw [one_mul]; exact le_abs_self _, by rw [neg_one_mul]; exact neg_le_abs _]
  have one := le_mul_of_one_le_right (abs_nonneg (P1 * A + Q1 * B)) (Int.one_le_abs (z := P1 * s + Q1 * t) fun c => b.t_ne (by rw [c, mul_zero]))
  rcases le_or_gt (T - l) 31 with d | d
  · have := o.room (j := 1 + l) (by omega)
    rw [pow_add] at this
    linarith [k.near d]
  · rcases k.far d with a | ⟨-, a⟩ | ⟨-, a⟩
    · linarith
    · have := o.room (j := 31 + l) (by omega)
      rw [pow_add] at this
      linarith
    · have := o.room (j := 98 + (T - 127)) (by omega)
      rw [pow_add] at this
      linarith

theorem Progress.stay {r : ℕ} (h : B < 2 ^ l) : Progress bits l r A B := .inl h

theorem Progress.done {r : ℕ} (h : Progress bits l r A B) (hr : bits ≤ l + 1 + 29 * r) : B < 2 ^ (l + 1) := by
  rcases h with h | h | ⟨m, h, k⟩
  · exact h.trans (pow_lt_pow_right₀ (by norm_num) (by omega))
  · exact h.2
  · exact ((le_max_right ..).trans_lt h).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))

/-- What the shorter vector is worth. -/
theorem Basis.result (o : Order n bits l) (h : Basis n e l A s B t) :
    |t| * 2 ^ l < 8 * n ∧ B * |t| ≤ 10 * n ∧ (B % 2 = 1 ∨ |t| % 2 = 1) := by
  obtain ⟨det, -, tA, gap, -⟩ := h.shape
  rw [abs_of_pos h.A0] at tA gap
  rw [abs_of_nonneg h.B0] at gap
  have n0 : 0 < n := h.B0.trans_lt h.Bn
  have := mul_le_mul_of_nonneg_left h.low (abs_nonneg t)
  refine ⟨by linarith, by linarith, ?_⟩
  by_contra c
  obtain ⟨b, rfl⟩ : ∃ b, B = 2 * b := ⟨B / 2, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, t = 2 * u := ⟨t / 2, by rcases abs_cases t with ⟨a, -⟩ | ⟨a, -⟩ <;> omega⟩
  rw [show 2 * u * A - s * (2 * b) = 2 * (u * A - s * b) by ring, abs_mul, abs_two] at det
  have := o.odd
  omega

end NistP.Vartime.Lattice
