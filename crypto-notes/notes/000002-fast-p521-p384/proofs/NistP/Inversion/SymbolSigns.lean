import NistP.Inversion.Symbol

/-!
# The sign terms of the Jacobi symbol from the matrices alone

The exponent of a step contains the term "`f > 0` before and `f < 0` after".  Code that works on
low words does not see these signs.  But under a rule that subtracts on every exchange (a "subtracting
rule": half-delta or the original one, not period three) all steps have positive determinant and
turn the plane in one direction, so the number of such sign changes of `f` is determined, modulo 2, by the sign
changes along any other vector and the signs at the two ends.  The other vector is the reference
`(h, 1)` with infinitesimal `h > 0`, whose image is read off the first row of the matrix.
This is the method of M. Hamburg, *Computing the Jacobi symbol using Bernstein-Yang* (ePrint
2021/1271), whose Theorem 1 corresponds to `riseSum_run`; the proof here is by signs of determinants.
-/
namespace NistP.Inversion

theorem xorSum_congr {t t' : Nat → Bool} {n : Nat} (h : ∀ i < n, t i = t' i) :
    xorSum t n = xorSum t' n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xorSum]; rw [ih fun i hi => h i (by omega), h n (by omega)]

theorem xorSum_xor (t t' : Nat → Bool) (n : Nat) :
    xorSum (fun i => t i ^^ t' i) n = (xorSum t n ^^ xorSum t' n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorSum, ih]
    cases xorSum t n <;> cases xorSum t' n <;> cases t n <;> cases t' n <;> rfl

theorem xorSum_add (t : Nat → Bool) (m n : Nat) :
    xorSum t (m + n) = (xorSum t m ^^ xorSum (fun i => t (m + i)) n) := by
  induction n with
  | zero => simp [xorSum]
  | succ n ih => rw [← Nat.add_assoc]; simp only [xorSum, ih, Bool.xor_assoc]

theorem riseSum_congr {a a' : Nat → Bool} {n : Nat} (h : ∀ i ≤ n, a i = a' i) :
    riseSum a n = riseSum a' n :=
  xorSum_congr fun i hi => by rw [h i (by omega), h (i + 1) (by omega)]

theorem riseSum_add (a : Nat → Bool) (m n : Nat) :
    riseSum a (m + n) = (riseSum a m ^^ riseSum (fun i => a (m + i)) n) := xorSum_add _ m n

/-- First component of `T (x, y)`. -/
def Mat.fst (T : Mat) (x y : Int) : Int := T.u * x + T.v * y
/-- Second component of `T (x, y)`. -/
def Mat.snd (T : Mat) (x y : Int) : Int := T.q * x + T.r * y

theorem Mat.fst_mul (B A : Mat) (x y : Int) :
    (B.mul A).fst x y = B.fst (A.fst x y) (A.snd x y) := by
  simp only [Mat.fst, Mat.snd, Mat.mul]; ring

/-- For a rule that subtracts on an exchange the determinant is `+2^n`. -/
theorem mat_det {r : Rule} (hr : r.Subtracts) (s : State) (n : Nat) : (mat r s n).det = 2 ^ n := by
  induction n with
  | zero => simp [Mat.det, Mat.one]
  | succ n ih =>
    rw [mat_succ, Mat.det_mul, ih, pow_succ']
    rcases stepMat_cases (r n) (run r s n) with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;>
      simp [e, Mat.det, hr n, sign]

/-- The quarter turn: two vectors `(x, y)`, `(x', y')` with no zero component and the sign `A` of
their determinant. -/
private theorem quarter_turn {x y x' y' : Int} (hx : x ≠ 0) (hy : y ≠ 0) (hx' : x' ≠ 0)
    (hy' : y' ≠ 0) (hd : x' * y - x * y' ≠ 0) :
    (rise (isNeg x) (isNeg y) ^^ rise (isNeg x') (isNeg y')) =
      (turn (decide (0 < x' * y - x * y')) (isNeg x) (isNeg x') ^^
        turn (decide (0 < x' * y - x * y')) (isNeg y) (isNeg y')) := by
  unfold isNeg
  generalize hD : x' * y - x * y' = D at hd ⊢
  rcases lt_or_gt_of_ne hx with a | a <;> rcases lt_or_gt_of_ne hy with b | b <;>
    rcases lt_or_gt_of_ne hx' with c | c <;> rcases lt_or_gt_of_ne hy' with d | d <;>
    rcases lt_or_gt_of_ne hd with e | e <;>
    first
    | (simp [rise, turn, a, b, c, d, e, a.not_gt, b.not_gt, c.not_gt, d.not_gt, e.not_gt]; done)
    | (exfalso; nlinarith)

private theorem isNeg_two_mul (x : Int) : isNeg (2 * x) = isNeg x := by
  unfold isNeg; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega

/-- STATUS: Two independent vectors whose first components never vanish go through the same `n` steps of
a subtracting rule; then the parities of their sign changes from `+` to `-` differ by terms that depend
only on the signs at the two ends and on the orientation of the pair. -/
theorem riseSum_two_vectors {r : Rule} (hr : r.Subtracts) (s : State) (n : Nat)
    (x y x' y' : Int) (hd : x' * y - x * y' ≠ 0)
    (h : ∀ i ≤ n, (mat r s i).fst x y ≠ 0) (h' : ∀ i ≤ n, (mat r s i).fst x' y' ≠ 0) :
    (riseSum (fun i => isNeg ((mat r s i).fst x y)) n ^^
      riseSum (fun i => isNeg ((mat r s i).fst x' y')) n) =
    (turn (decide (0 < x' * y - x * y')) (isNeg x) (isNeg x') ^^
      turn (decide (0 < x' * y - x * y'))
        (isNeg ((mat r s n).fst x y)) (isNeg ((mat r s n).fst x' y'))) := by
  induction n with
  | zero => simp [riseSum, xorSum, Mat.fst, Mat.one]
  | succ n ih =>
    have ih := ih (fun i hi => h i (by omega)) (fun i hi => h' i (by omega))
    have key : (rise (isNeg ((mat r s n).fst x y)) (isNeg ((mat r s (n + 1)).fst x y)) ^^
        rise (isNeg ((mat r s n).fst x' y')) (isNeg ((mat r s (n + 1)).fst x' y'))) =
        (turn (decide (0 < x' * y - x * y'))
          (isNeg ((mat r s n).fst x y)) (isNeg ((mat r s n).fst x' y')) ^^
        turn (decide (0 < x' * y - x * y'))
          (isNeg ((mat r s (n + 1)).fst x y)) (isNeg ((mat r s (n + 1)).fst x' y'))) := by
      have a := h (n + 1) le_rfl
      have a' := h' (n + 1) le_rfl
      rw [mat_succ, Mat.fst_mul] at a a' ⊢
      rw [Mat.fst_mul]
      have dd : (mat r s n).fst x' y' * (mat r s n).snd x y -
          (mat r s n).fst x y * (mat r s n).snd x' y' = 2 ^ n * (x' * y - x * y') := by
        rw [← mat_det hr s n]; simp only [Mat.fst, Mat.snd, Mat.det]; ring
      have b := h n (by omega)
      have b' := h' n (by omega)
      generalize (mat r s n).fst x y = X at *
      generalize (mat r s n).snd x y = Y at *
      generalize (mat r s n).fst x' y' = X' at *
      generalize (mat r s n).snd x' y' = Y' at *
      have hp : (0 : Int) < 2 ^ n := by positivity
      rcases stepMat_cases (r n) (run r s n) with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;>
        simp only [e, Mat.fst, zero_mul, add_zero, zero_add, isNeg_two_mul] at a a' ⊢
      · simp [rise]
      · have := quarter_turn b (y := Y) (by omega) b' (y' := Y') (by omega)
          (by rw [dd]; exact mul_ne_zero hp.ne' hd)
        rw [dd] at this
        simpa only [mul_pos_iff_of_pos_left hp] using this
      · simp [rise]
    simp only [riseSum, xorSum] at ih ⊢
    revert ih key
    generalize xorSum _ n = p; generalize xorSum _ n = q
    generalize rise _ _ = p'; generalize rise _ _ = q'
    generalize turn _ (isNeg x) _ = t0
    generalize turn _ (isNeg ((mat r s n).fst x y)) _ = t1
    generalize turn _ _ _ = t2
    revert p q p' q' t0 t1 t2; decide

/-- The first row of a matrix of steps is not zero. -/
theorem mat_row_ne (r : Rule) (s : State) (n : Nat) : ¬((mat r s n).u = 0 ∧ (mat r s n).v = 0) := by
  rintro ⟨a, b⟩
  have := mat_abs_det r s n
  rw [Mat.det, a, b] at this
  simp at this
  exact absurd this (by positivity)

/-- A vector `(X, Z + H)` with `X > 0` and `H` large has the signs of the reference. -/
theorem refNeg_eq (r : Rule) (s : State) (n : Nat) {X Z H B : Int} (hX : 0 < X) (hXB : X ≤ B)
    (hZ : |Z| ≤ B) (hH : 2 ^ n * B < H) :
    (mat r s n).fst X (Z + H) ≠ 0 ∧ isNeg ((mat r s n).fst X (Z + H)) = (mat r s n).refNeg := by
  have h0 := mat_row_ne r s n
  have h1 := (mat_rowsLe r s n).1
  generalize mat r s n = T at *
  obtain ⟨u, v, q, w⟩ := T
  simp only [Mat.fst, Mat.refNeg, isNeg] at *
  have hb : |u * X + v * Z| < H := by
    calc |u * X + v * Z| ≤ |u| * |X| + |v| * |Z| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |u| * B + |v| * B := by
          gcongr; rwa [abs_of_pos hX]
      _ = (|u| + |v|) * B := by ring
      _ ≤ 2 ^ n * B := by gcongr; omega
      _ < H := hH
  rw [abs_lt] at hb
  have e : u * X + v * (Z + H) = (u * X + v * Z) + v * H := by ring
  rcases lt_trichotomy v 0 with c | c | c
  · have : u * X + v * (Z + H) < 0 := by nlinarith
    exact ⟨this.ne, by simp [this, c]⟩
  · subst c
    have hu : u ≠ 0 := by simpa using h0
    simp [hu, hX.ne', mul_neg_iff, hX, hX.not_gt]
  · have : 0 < u * X + v * (Z + H) := by nlinarith
    exact ⟨this.ne', by simp [this.not_gt, c.not_gt, c.ne']⟩

/-- The parity of the reference's sign changes over `n` steps. -/
def refSum (r : Rule) (s : State) (n : Nat) : Bool := riseSum (fun i => (mat r s i).refNeg) n

/-- Any vector whose first component never vanishes, against the reference. -/
theorem riseSum_vector {r : Rule} (hr : r.Subtracts) (s : State) (n : Nat) (x y : Int)
    (h : ∀ i ≤ n, (mat r s i).fst x y ≠ 0) :
    riseSum (fun i => isNeg ((mat r s i).fst x y)) n =
      (refSum r s n ^^ turn (isNeg x) (isNeg ((mat r s n).fst x y)) (mat r s n).refNeg) := by
  have hx : x ≠ 0 := by simpa [Mat.fst, Mat.one] using h 0 (by omega)
  set H : Int := 2 ^ n + |y| + 1 with hH
  have hy := abs_nonneg y
  have ref : ∀ i ≤ n, (mat r s i).fst 1 (0 + H) ≠ 0 ∧
      isNeg ((mat r s i).fst 1 (0 + H)) = (mat r s i).refNeg := fun i hi =>
    refNeg_eq r s i (B := 1) one_pos le_rfl (by simp) (by
      have : (2 : Int) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
      omega)
  have hp : (0 : Int) < 2 ^ n := by positivity
  have y1 := le_abs_self y
  have y2 := neg_abs_le y
  have hd : (1 * y - x * (0 + H) ≠ 0) ∧ decide (0 < 1 * y - x * (0 + H)) = isNeg x := by
    rcases lt_or_gt_of_ne hx with c | c
    · have : 0 < 1 * y - x * (0 + H) := by nlinarith
      exact ⟨this.ne', by simp only [this, isNeg, c]⟩
    · have : 1 * y - x * (0 + H) < 0 := by nlinarith
      exact ⟨this.ne, by simp only [this.not_gt, isNeg, c.not_gt]⟩
  have := riseSum_two_vectors hr s n x y 1 (0 + H) hd.1 h (fun i hi => (ref i hi).1)
  rw [hd.2, riseSum_congr (a' := fun i => (mat r s i).refNeg) (fun i hi => (ref i hi).2),
    (ref n le_rfl).2] at this
  unfold refSum
  revert this
  generalize riseSum (fun i => isNeg ((mat r s i).fst x y)) n = p
  generalize riseSum _ n = q
  generalize turn (isNeg x) (isNeg ((mat r s n).fst x y)) _ = t
  have : turn (isNeg x) (isNeg x) (isNeg 1) = false := by simp [turn]
  rw [this]
  revert p q t; decide

theorem isNeg_fst_run (r : Rule) (s : State) (h : s.f % 2 = 1) (i : Nat) :
    (mat r s i).fst s.f s.g ≠ 0 ∧ isNeg ((mat r s i).fst s.f s.g) = isNeg (run r s i).f := by
  have hp : (0 : Int) < 2 ^ i := by positivity
  have ho := run_odd r s h i
  rw [Mat.fst, ← (mat_spec r s h i).1]
  refine ⟨mul_ne_zero hp.ne' (by omega), ?_⟩
  simp [isNeg, mul_neg_iff, hp, hp.not_gt]

/-- STATUS: For a subtracting rule and odd `f`,
over `n` steps the parity of the sign changes of `f` from `+` to `-` is that of the
reference plus `(b + c)(b + a)`, where `a`, `b` are the signs of `f` before and after and `c` is the
reference's sign after the steps. -/
theorem riseSum_run {r : Rule} (hr : r.Subtracts) (s : State) (h : s.f % 2 = 1) (n : Nat) :
    riseSum (fun i => isNeg (run r s i).f) n =
      (refSum r s n ^^ turn (isNeg s.f) (isNeg (run r s n).f) (mat r s n).refNeg) := by
  rw [← (isNeg_fst_run r s h n).2, ← riseSum_vector hr s n s.f s.g
    (fun i _ => (isNeg_fst_run r s h i).1)]
  exact riseSum_congr fun i _ => (isNeg_fst_run r s h i).2.symm

/-- STATUS: For a subtracting rule,
the reference's sum over two consecutive groups is the sum of the two groups' own sums,
each with the reference started afresh, plus `(c + c_B)(c + c_A)` of the three final signs. -/
theorem refSum_add {r : Rule} (hr : r.Subtracts) (s : State) (m n : Nat) :
    refSum r s (m + n) = (refSum r s m ^^ refSum (r.drop m) (run r s m) n ^^
      turn (mat r s m).refNeg (mat r s (m + n)).refNeg (mat (r.drop m) (run r s m) n).refNeg) := by
  set H : Int := 2 ^ (m + n) + 1 with hH
  have ref : ∀ i ≤ m + n, (mat r s i).fst 1 (0 + H) ≠ 0 ∧
      isNeg ((mat r s i).fst 1 (0 + H)) = (mat r s i).refNeg := fun i hi =>
    refNeg_eq r s i (B := 1) one_pos le_rfl (by simp) (by
      have : (2 : Int) ^ i ≤ 2 ^ (m + n) := pow_le_pow_right₀ (by norm_num) hi
      omega)
  have e : ∀ i, (mat (r.drop m) (run r s m) i).fst ((mat r s m).fst 1 (0 + H))
      ((mat r s m).snd 1 (0 + H)) = (mat r s (m + i)).fst 1 (0 + H) := fun i => by
    rw [mat_add, Mat.fst_mul]
  have := riseSum_vector (hr.drop m) (run r s m) n ((mat r s m).fst 1 (0 + H))
    ((mat r s m).snd 1 (0 + H)) (fun i hi => by rw [e]; exact (ref _ (by omega)).1)
  simp only [e] at this
  rw [(ref m (by omega)).2, (ref (m + n) le_rfl).2,
    riseSum_congr (a' := fun i => (mat r s (m + i)).refNeg)
      (fun i hi => (ref _ (by omega)).2)] at this
  conv_lhs => unfold refSum
  rw [riseSum_add, this, Bool.xor_assoc]; rfl

/-- STATUS: For every rule and odd `f`: if the entry `v` of the matrix of `n` steps is 0 then
`u = 2^n` and `r = 1`. -/
theorem mat_of_v_zero (r : Rule) (s : State) (h : s.f % 2 = 1) (n : Nat)
    (hv : (mat r s n).v = 0) : (mat r s n).u = 2 ^ n ∧ (mat r s n).r = 1 := by
  induction n with
  | zero => simp [Mat.one]
  | succ n ih =>
    rw [mat_succ] at hv ⊢
    rcases stepMat_cases (r n) (run r s n) with ⟨-, e⟩ | ⟨hg, -, e⟩ | ⟨-, -, e⟩ <;>
      simp only [e, Mat.mul, zero_mul, add_zero, zero_add, one_mul] at hv ⊢
    · obtain ⟨a, b⟩ := ih (by omega); rw [a, b, pow_succ']; exact ⟨rfl, rfl⟩
    · -- an exchange would need `r = 0`, so `q f = 2^n g` with `f`, `g` odd, and `|q| < 2^n`
      exfalso
      have r0 : (mat r s n).r = 0 := by omega
      cases n with
      | zero => simp [Mat.one] at r0
      | succ n =>
        have e2 := (mat_spec r s h (n + 1)).2
        have lt := (mat_abs_qr_lt r s n).1
        rw [r0, zero_mul, add_zero] at e2
        have cop : IsCoprime ((2 : Int) ^ (n + 1)) s.f :=
          IsCoprime.pow_left ⟨-(s.f / 2), 1, by omega⟩
        have dv : (2 : Int) ^ (n + 1) ∣ (mat r s (n + 1)).q :=
          cop.dvd_of_dvd_mul_right ⟨_, e2.symm⟩
        have q0 := Int.eq_zero_of_abs_lt_dvd dv lt
        rw [q0, zero_mul] at e2
        have : (run r s (n + 1)).g = 0 := by simpa using e2
        omega
    · have v0 : (mat r s n).v = 0 := by omega
      obtain ⟨a, b⟩ := ih v0; rw [a, b, v0, pow_succ']; simp

/-- The reference's sign is the sign of the entry `v`. -/
theorem refNeg_eq_isNeg_v (r : Rule) (s : State) (h : s.f % 2 = 1) (n : Nat) :
    (mat r s n).refNeg = isNeg (mat r s n).v := by
  unfold Mat.refNeg isNeg
  by_cases c : (mat r s n).v = 0
  · have hp : (0 : Int) < 2 ^ n := by positivity
    simp [c, (mat_of_v_zero r s h n c).1]
  · simp [c]

end NistP.Inversion
