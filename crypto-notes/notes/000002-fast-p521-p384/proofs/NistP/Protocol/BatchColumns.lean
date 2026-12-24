import NistP.Protocol.Columns

/-!
# Batches by column accumulators

One point is kept for each column of `w` bits; the state stands for `Σ_i 2^(w i) C_i`. It starts as the
points of the odd digits of `-s G`. A round adds one point to each column of a run: the digits of one
long number, or those of several short weights side by side. At the end Horner's rule stops before
its last addition, which is replaced by a comparison.

The rounds are modelled by what they leave: each column holds the sum of all points that were added
to it, in whatever order. That a round whose shared inverse exists adds exactly is
`shared_inversion_sums`. Tables and the choice of their entries don't appear. The method takes `w = 1`, where
eight numbers share one addition to a column; its tables are in `NistP.Protocol.SignTables`.
-/
namespace NistP.Vartime
open Finset

variable {A : Type*} [AddCommGroup A]

theorem position_const (w i : ℕ) : position (fun _ => w) i = w * i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [position, ih, Nat.mul_succ]

/-- The value of a state of `N` columns. -/
def columnsValue (w N : ℕ) (col : ℕ → A) : A := ∑ i ∈ range N, (2 : ℤ) ^ (w * i) • col i

/-- The points of the `m + 1` odd digits of `K`, placed at the columns from `o` on. -/
def digitPoints (w o m K : ℕ) (P : A) (i : ℕ) : A :=
  if o ≤ i ∧ i ≤ o + m then columnDigit K (fun _ => w) m (i - o) • P else 0

theorem columnsValue_add (w N : ℕ) (c d : ℕ → A) :
    columnsValue w N (fun i => c i + d i) = columnsValue w N c + columnsValue w N d := by
  simp only [columnsValue, smul_add, sum_add_distrib]

theorem columnsValue_digitPoints {w N o m K : ℕ} (hK : K % 2 = 1) (hN : o + m < N) (P : A) :
    columnsValue w N (digitPoints w o m K P) = ((K : ℤ) * 2 ^ (w * o)) • P := by
  obtain ⟨r, rfl⟩ : ∃ r, N = o + (m + 1) + r := ⟨N - (o + (m + 1)), by omega⟩
  rw [columnsValue, sum_range_add, sum_range_add, sum_eq_zero, sum_eq_zero (s := range r), zero_add,
    add_zero, ← sum_columnDigit hK (fun _ => w) m, sum_mul, sum_smul]
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [digitPoints, ite_eq_left (by omega), Nat.add_sub_cancel_left, smul_smul, position_const,
      Nat.mul_add, pow_add]
    congr 1; ring
  · intro i _; rw [digitPoints, ite_eq_right (by omega), smul_zero]
  · intro i hi
    have := mem_range.1 hi
    rw [digitPoints, ite_eq_right (by omega), smul_zero]

/-- STATUS: A round that adds the points of the odd digits of an odd `K` to the columns
`o, …, o + m` adds `K 2^(w o) P` to the value of the state. -/
theorem columnsValue_round {w N o m K : ℕ} (hK : K % 2 = 1) (hN : o + m < N) (P : A) (col : ℕ → A) :
    columnsValue w N (fun i => col i + digitPoints w o m K P i) =
      columnsValue w N col + ((K : ℤ) * 2 ^ (w * o)) • P := by
  rw [columnsValue_add, columnsValue_digitPoints hK hN]

/-- STATUS: The value of a state of `m + 2` columns is zero exactly if Horner's rule over the columns
above the lowest, doubled `w` times more, gives minus the lowest column. -/
theorem columnsValue_eq_zero_iff (w m : ℕ) (col : ℕ → A) :
    columnsValue w (m + 2) col = 0 ↔
      (2 : ℤ) ^ w • hornerDown (fun _ => w) (fun i => col (i + 1)) m (col (m + 1)) = -col 0 := by
  have := hornerDown_top (fun _ => w) col (m + 1)
  simp only [position_const] at this
  rw [columnsValue, ← this, hornerDown_succ, add_eq_zero_iff_eq_neg]

/-- STATUS: For `K < 2^(w (m + 1))` each of the `m + 1` digits is odd and below `2^w` in size, so that it
names an entry of a table of `2^(w-1)` odd multiples. -/
theorem columnDigit_const_spec {w m K : ℕ} (hw : 1 ≤ w) (hK : K < 2 ^ (w * (m + 1))) {i : ℕ}
    (hi : i ≤ m) :
    columnDigit K (fun _ => w) m i % 2 = 1 ∧ |columnDigit K (fun _ => w) m i| < 2 ^ w := by
  obtain ⟨h1, h2, h3⟩ := columnDigitFrom_spec K 0 (g := fun _ => w) (m := m) (fun _ _ => hw) i
  refine ⟨h1, ?_⟩
  rcases hi.lt_or_eq with h | rfl
  · exact h2 h
  · have := h3 w hw (by rwa [position_const, zero_add, ← Nat.mul_succ])
    rw [columnDigit, abs_of_pos this.1]; exact this.2

/-- The points of the digits, over all `N` columns, of the odd one of `k` and `n - k`, with the sign
turned for the second. -/
def longPoints (n w N k : ℕ) (P : A) : ℕ → A :=
  digitPoints w 0 (N - 1) (makeOdd n k).1 (sgn (makeOdd n k).2 • P)

theorem columnsValue_longPoints {n w N k : ℕ} (h : PrimeExponent n A) (hn : n % 2 = 1) (hk : k < n)
    (hN : 1 ≤ N) (P : A) : columnsValue w N (longPoints n w N k P) = (k : ℤ) • P := by
  rw [longPoints, columnsValue_digitPoints (makeOdd_spec hn hk).1 (by omega), Nat.mul_zero, pow_zero,
    mul_one, makeOdd_smul h hn hk]

theorem columnsValue_sum {ι : Type*} (s : Finset ι) (w N : ℕ) (c : ι → ℕ → A) :
    columnsValue w N (fun i => ∑ j ∈ s, c j i) = ∑ j ∈ s, columnsValue w N (c j) := by
  simp only [columnsValue, smul_sum]
  exact sum_comm

/-- The state after all rounds for `m` signatures: the digits of `-s G`; for signature `j` the `part`
digits of `z_j | 1` on `R_j`, from column `part (j mod q)` on, and the digits of `e_j` on `K_j`. -/
def finalColumns (n w N part q s : ℕ) (G : A) {m : ℕ} (z e : Fin m → ℕ) (R K : Fin m → A) (i : ℕ) : A :=
  longPoints n w N s (-G) i +
    ∑ j : Fin m,
      (digitPoints w (part * (j % q)) (part - 1) (z j ||| 1) (R j) i + longPoints n w N (e j) (K j) i)

/-- STATUS: In a group of odd prime exponent `n`, if `q` runs of `part` columns fit into the `N` columns and
`s`, `e_j` are below `n`, the final
state has the value `-s G + Σ_j ((z_j | 1) 2^(w part (j mod q)) R_j + e_j K_j)`. -/
theorem columnsValue_final {n w N part q s : ℕ} (h : PrimeExponent n A) (hn : n % 2 = 1)
    (hp : 1 ≤ part) (hq : 1 ≤ q) (hN : part * q ≤ N) (hs : s < n) (G : A) {m : ℕ} (z : Fin m → ℕ)
    {e : Fin m → ℕ} (he : ∀ j, e j < n) (R K : Fin m → A) :
    columnsValue w N (finalColumns n w N part q s G z e R K) = -((s : ℤ) • G) +
      ∑ j : Fin m, ((((z j ||| 1) * 2 ^ (w * part * (j % q)) : ℕ) : ℤ) • R j + (e j : ℤ) • K j) := by
  have h1 : 1 ≤ N := (Nat.mul_pos hp hq).trans_le hN
  unfold finalColumns
  rw [columnsValue_add, columnsValue_longPoints h hn hs h1, smul_neg, columnsValue_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have h2 : part * (j % q + 1) ≤ part * q := Nat.mul_le_mul_left _ (Nat.mod_lt _ hq)
  rw [columnsValue_add, columnsValue_longPoints h hn (he j) h1,
    columnsValue_digitPoints (by simp [Nat.or_mod_two_eq_one]) (by rw [Nat.mul_succ] at h2; omega),
    Nat.mul_assoc]
  push_cast; rfl

/-- STATUS: The end of a batch on the curve: with affine columns, run Jacobian doublings and mixed
additions from the top column down, without the last addition. If `Z ≠ 0`, the value of the state is
the point at infinity exactly if `X = x₀ Z^2` and `Y = -y₀ Z^3`. -/
theorem finish_iff (C : Curve) (w m : ℕ) {col : ℕ → C.Point} {xy : ℕ → C.F × C.F}
    (h : ∀ i < m + 2, IsAff (col i) (xy i).1 (xy i).2) {X Y Z : C.F}
    (hr : (jacobianOps (-3) (C.b : C.F)).dbl^[w] ((jacobianOps (-3) (C.b : C.F)).runDown (fun _ => w)
      (fun i => xy (i + 1)) m ((xy (m + 1)).1, (xy (m + 1)).2, 1)) = (X, Y, Z)) (hZ : Z ≠ 0) :
    columnsValue w (m + 2) col = 0 ↔ X = (xy 0).1 * Z ^ 2 ∧ Y = -(xy 0).2 * Z ^ 3 := by
  have := (jacobianOps (-3) (C.b : C.F)).runDown_ending (fun _ => w) (q := xy) (col := col) m
    (fun i hi => h (i + 1) (by omega)) (s := ((xy (m + 1)).1, (xy (m + 1)).2, 1)) (P := col (m + 1))
    (by
      change IsAff _ (_ / 1 ^ 2) (_ / 1 ^ 3)
      rw [one_pow, one_pow, div_one, div_one]
      exact h _ (by omega))
  rw [hr] at this
  rw [columnsValue_eq_zero_iff, jacobian_eq_neg_iff hZ (this hZ) (h 0 (by omega))]

/-- STATUS: Two shapes for weights of 128 bits at shifts of 130 bits fit, with `n < 2^(w N)` for `N` columns of
`w` bits as `columnDigit_const_spec` needs: columns of one bit, 390 for three weights on P-384 and 521 for
four on P-521; and columns of 5 bits, 26 for a weight, 78 and 105 in all, which need tables
of odd multiples. -/
theorem column_shapes :
    (130 * 3 ≤ 390 ∧ params384.n < 2 ^ 390 ∧ 130 * 4 ≤ 521 ∧ params521.n < 2 ^ 521) ∧
    128 ≤ 130 ∧ 5 * 26 = 130 ∧
    26 * 3 ≤ 78 ∧ params384.n < 2 ^ (5 * 78) ∧ 26 * 4 ≤ 105 ∧ params521.n < 2 ^ (5 * 105) := by
  decide +kernel

/-- In `ZMod 101`, with `s = 0` and an even `e`: `5 · 7 + 6 · 11 = 0`. -/
example : columnsValue 2 4 (finalColumns 101 2 4 2 2 0 (1 : ZMod 101) ![4] ![6] ![7] ![11]) = 0 := by
  decide +kernel

example : columnsValue 5 4 (digitPoints 5 1 2 1001 (1 : ℤ)) = 1001 * 32 := by decide

end NistP.Vartime
