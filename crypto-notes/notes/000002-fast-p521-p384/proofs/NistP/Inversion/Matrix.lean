import Mathlib.Tactic
import NistP.Inversion.DivstepLemmas
import NistP.Inversion.MatrixDefs

/-!
# Transition matrices of divsteps

For every rule: `n` steps are an integer matrix `T` with `2^n (f_n, g_n) = T (f, g)`; each row of
`T` has 1-norm at most `2^n`; `T` and the counter after `n` steps depend only on the low `n` bits
of `f` and `g`; matrices of consecutive inner batches multiply.  These are the facts behind the "jump"
steps of Bernstein and Yang, *Fast constant-time gcd computation and modular inversion*
(TCHES 2019), sections 9 and 10.
-/
namespace NistP.Inversion

theorem run_succ (r : Rule) (s : State) (n : Nat) : run r s (n + 1) = step (r n) (run r s n) := rfl
@[simp] theorem run_zero (r : Rule) (s : State) : run r s 0 = s := rfl
@[simp] theorem mat_zero (r : Rule) (s : State) : mat r s 0 = .one := rfl
theorem mat_succ (r : Rule) (s : State) (n : Nat) :
    mat r s (n + 1) = (stepMat (r n) (run r s n)).mul (mat r s n) := rfl

/-- The three shapes of a step's matrix. -/
theorem stepMat_cases (k : Kind) (s : State) :
    (s.g % 2 = 0 ∧ stepMat k s = ⟨2, 0, 0, 1⟩) ∨
    (s.g % 2 = 1 ∧ 0 ≤ s.y ∧ stepMat k s = ⟨0, 2, sign k.swapAdd, 1⟩) ∨
    (s.g % 2 = 1 ∧ s.y < 0 ∧ stepMat k s = ⟨2, 0, sign k.keepAdd, 1⟩) := by
  unfold stepMat
  rcases Int.emod_two_eq_zero_or_one s.g with h | h <;> by_cases hy : 0 ≤ s.y <;> simp [h, hy]
  omega

/-- The shapes without their conditions. -/
theorem stepMat_shape (k : Kind) (s : State) :
    stepMat k s = ⟨2, 0, 0, 1⟩ ∨ stepMat k s = ⟨0, 2, 1, 1⟩ ∨ stepMat k s = ⟨0, 2, -1, 1⟩ ∨
    stepMat k s = ⟨2, 0, 1, 1⟩ ∨ stepMat k s = ⟨2, 0, -1, 1⟩ := by
  rcases stepMat_cases k s with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
  · simp [h]
  · rcases sign_cases k.swapAdd with e | e <;> simp [h, e]
  · rcases sign_cases k.keepAdd with e | e <;> simp [h, e]

/-- One step is its matrix: the division by two is exact. -/
theorem step_mat (k : Kind) (s : State) (h : s.f % 2 = 1) :
    2 * (step k s).f = (stepMat k s).u * s.f + (stepMat k s).v * s.g ∧
    2 * (step k s).g = (stepMat k s).q * s.f + (stepMat k s).r * s.g := by
  rcases step_cases k s h with ⟨a, -, b, c⟩ | ⟨a, a', -, b, c⟩ | ⟨a, a', -, b, c⟩ <;>
    rcases stepMat_cases k s with ⟨d, e⟩ | ⟨d, d', e⟩ | ⟨d, d', e⟩ <;>
    first | omega | (rw [e, b, c]; constructor <;> ring)

/-- STATUS: For every rule and odd `f`, `n` divsteps are the integer matrix
`T = (u v; q r)`: `2^n f_n = u f + v g` and `2^n g_n = q f + r g`. -/
theorem mat_spec (r : Rule) (s : State) (h : s.f % 2 = 1) (n : Nat) :
    2 ^ n * (run r s n).f = (mat r s n).u * s.f + (mat r s n).v * s.g ∧
    2 ^ n * (run r s n).g = (mat r s n).q * s.f + (mat r s n).r * s.g := by
  induction n with
  | zero => simp [Mat.one]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := step_mat (r n) (run r s n) (run_odd r s h n)
    obtain ⟨i1, i2⟩ := ih
    simp only [run_succ, mat_succ, Mat.mul]
    constructor
    · linear_combination (2 ^ n) * h1 + (stepMat (r n) (run r s n)).u * i1
        + (stepMat (r n) (run r s n)).v * i2
    · linear_combination (2 ^ n) * h2 + (stepMat (r n) (run r s n)).q * i1
        + (stepMat (r n) (run r s n)).r * i2

/-- Both rows have 1-norm at most `B`. -/
def Mat.RowsLe (T : Mat) (B : Int) : Prop := |T.u| + |T.v| ≤ B ∧ |T.q| + |T.r| ≤ B

theorem stepMat_rowsLe_mul (k : Kind) (s : State) {T : Mat} {B : Int} (h : T.RowsLe B) :
    ((stepMat k s).mul T).RowsLe (2 * B) := by
  obtain ⟨h1, h2⟩ := h
  rcases stepMat_shape k s with e | e | e | e | e <;> simp only [e, Mat.RowsLe, Mat.mul] <;>
    constructor <;> simp only [Int.abs_eq_natAbs] at * <;> omega

/-- STATUS: Each row of the matrix of `n` steps has `|u| + |v| ≤ 2^n` and `|q| + |r| ≤ 2^n`. -/
theorem mat_rowsLe (r : Rule) (s : State) (n : Nat) : (mat r s n).RowsLe (2 ^ n) := by
  induction n with
  | zero => simp [Mat.RowsLe, Mat.one]
  | succ n ih => rw [pow_succ']; exact stepMat_rowsLe_mul _ _ ih

theorem Mat.det_mul (B A : Mat) : (B.mul A).det = B.det * A.det := by
  simp only [Mat.det, Mat.mul]; ring

theorem stepMat_abs_det (k : Kind) (s : State) : |(stepMat k s).det| = 2 := by
  rcases stepMat_shape k s with e | e | e | e | e <;> simp [e, Mat.det]

/-- The determinant of the matrix of `n` steps is `±2^n`. -/
theorem mat_abs_det (r : Rule) (s : State) (n : Nat) : |(mat r s n).det| = 2 ^ n := by
  induction n with
  | zero => simp [Mat.det, Mat.one]
  | succ n ih => rw [mat_succ, Mat.det_mul, abs_mul, ih, stepMat_abs_det, pow_succ']

/-- After at least one step the first row is even. -/
theorem mat_row_even (r : Rule) (s : State) (n : Nat) :
    2 ∣ (mat r s (n + 1)).u ∧ 2 ∣ (mat r s (n + 1)).v := by
  rw [mat_succ]
  rcases stepMat_shape (r n) (run r s n) with e | e | e | e | e <;> simp [e, Mat.mul]

/-- After at least one step the entries of the second row are *strictly* below `2^n` in size
(packed words need this: the field that holds `r` has no room for both `2^n` and `-2^n`). -/
theorem mat_abs_qr_lt (r : Rule) (s : State) (n : Nat) :
    |(mat r s (n + 1)).q| < 2 ^ (n + 1) ∧ |(mat r s (n + 1)).r| < 2 ^ (n + 1) := by
  obtain ⟨-, h⟩ := mat_rowsLe r s (n + 1)
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := mat_row_even r s n
  have hd := mat_abs_det r s (n + 1)
  have hp : (0 : Int) < 2 ^ (n + 1) := by positivity
  set T := mat r s (n + 1)
  set P : Int := 2 ^ (n + 1)
  have hq := abs_nonneg T.q; have hr := abs_nonneg T.r
  constructor <;> by_contra hc
  · have h0 : T.r = 0 := abs_eq_zero.1 (by omega)
    have h1 : |T.q| = P := by omega
    rw [Mat.det, h0, hb, mul_zero, zero_sub, abs_neg, abs_mul, abs_mul, h1] at hd
    have : 2 * |b| = 1 := mul_right_cancel₀ hp.ne' (by simpa using hd)
    omega
  · have h0 : T.q = 0 := abs_eq_zero.1 (by omega)
    have h1 : |T.r| = P := by omega
    rw [Mat.det, h0, ha, mul_zero, sub_zero, abs_mul, abs_mul, h1] at hd
    have : 2 * |a| = 1 := mul_right_cancel₀ hp.ne' (by simpa using hd)
    omega

/-- No entry is `-2^n`: all four lie in `(-2^n, 2^n]`, so those of the negated matrix lie in
`[-2^n, 2^n)`, which is the range of a signed number of `n + 1` bits. -/
theorem mat_entries_gt (r : Rule) (s : State) (n : Nat) :
    -2 ^ n < (mat r s n).u ∧ -2 ^ n < (mat r s n).v ∧ -2 ^ n < (mat r s n).q ∧
    -2 ^ n < (mat r s n).r := by
  induction n with
  | zero => simp [Mat.one]
  | succ n ih =>
    have h := mat_abs_qr_lt r s n
    rw [abs_lt, abs_lt] at h
    refine ⟨?_, ?_, h.1.1, h.2.1⟩ <;> rw [mat_succ, pow_succ] <;>
    rcases stepMat_shape (r n) (run r s n) with e | e | e | e | e <;>
      simp only [e, Mat.mul] <;> omega

/-- From `g = 0` every step is a halving. -/
theorem mat_of_g_zero (r : Rule) (s : State) (h : s.g = 0) (n : Nat) :
    mat r s n = ⟨2 ^ n, 0, 0, 1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := (run_of_g_zero r s (Nat.zero_le n) h).1
    rw [mat_succ, ih]; simp [stepMat, this, Mat.mul, pow_succ']

theorem Mat.mul_assoc (A B D : Mat) : (A.mul B).mul D = A.mul (B.mul D) := by
  simp only [Mat.mul, Mat.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

@[simp] theorem Mat.one_mul (A : Mat) : Mat.one.mul A = A := by simp [Mat.mul, Mat.one]
@[simp] theorem Mat.mul_one (A : Mat) : A.mul Mat.one = A := by simp [Mat.mul, Mat.one]

/-- STATUS: The matrix of `m + n` steps is the product of the matrices of the two groups. -/
theorem mat_add (r : Rule) (s : State) (m n : Nat) :
    mat r s (m + n) = (mat (r.drop m) (run r s m) n).mul (mat r s m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, mat_succ, ih, mat_succ, run_add, Mat.mul_assoc]; rfl

/-- The one-pass form computes the state and the matrix. -/
theorem runMat_eq (r : Rule) (s : State) (n : Nat) : runMat r s n = (run r s n, mat r s n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [runMat, ih]; rfl

/-- Two states with the same counter whose numbers agree modulo `2^k`. -/
def State.Cong (k : Nat) (s t : State) : Prop :=
  s.y = t.y ∧ (2 : Int) ^ k ∣ s.f - t.f ∧ (2 : Int) ^ k ∣ s.g - t.g

theorem State.Cong.mono {j k : Nat} {s t : State} (h : State.Cong k s t) (hj : j ≤ k) :
    State.Cong j s t :=
  ⟨h.1, (pow_dvd_pow 2 hj).trans h.2.1, (pow_dvd_pow 2 hj).trans h.2.2⟩

theorem State.Cong.parity {k : Nat} {s t : State} (h : State.Cong (k + 1) s t) :
    s.f % 2 = t.f % 2 ∧ s.g % 2 = t.g % 2 := by
  obtain ⟨-, ⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  rw [pow_succ', mul_assoc] at ha hb; omega

theorem State.Cong.stepMat {k : Nat} {s t : State} (h : State.Cong (k + 1) s t) (c : Kind) :
    stepMat c s = stepMat c t := by
  unfold Inversion.stepMat; rw [h.parity.2, h.1]

theorem State.Cong.step {k : Nat} {s t : State} (h : State.Cong (k + 1) s t) (c : Kind)
    (ho : s.f % 2 = 1) :
    State.Cong k (step c s) (step c t) ∧ (2 : Int) ^ (k + 1) ∣ (step c s).f - (step c t).f := by
  have h2 := h.stepMat c
  obtain ⟨pf, pg⟩ := h.parity
  obtain ⟨hc, hf, hg⟩ := h
  have hf' : (2 : Int) ^ (k + 1) ∣ (Inversion.step c s).f - (Inversion.step c t).f := by
    unfold Inversion.step; rw [← pg, ← hc]; split_ifs <;> assumption
  refine ⟨⟨?_, (pow_dvd_pow 2 (Nat.le_succ k)).trans hf', ?_⟩, hf'⟩
  · unfold Inversion.step; rw [← pg, ← hc]; split_ifs <;> rfl
  have e1 := (step_mat c s ho).2
  have e2 := (step_mat c t (pf ▸ ho)).2
  rw [← h2] at e2
  have : (2 : Int) ^ (k + 1) ∣ 2 * ((Inversion.step c s).g - (Inversion.step c t).g) := by
    have : 2 * ((Inversion.step c s).g - (Inversion.step c t).g) =
        (Inversion.stepMat c s).q * (s.f - t.f) + (Inversion.stepMat c s).r * (s.g - t.g) := by
      linear_combination e1 - e2
    rw [this]; exact dvd_add (hf.mul_left _) (hg.mul_left _)
  rw [pow_succ'] at this
  exact (mul_dvd_mul_iff_left (by norm_num)).1 this

/-- STATUS: If two starting pairs agree modulo `2^(n+k)` (same counter, `f` odd), then after `n`
steps the matrices and counters are equal and the pairs agree modulo `2^k`: the matrix of `n`
steps depends only on the low `n` bits of `f` and `g`. -/
theorem run_cong (r : Rule) (n k : Nat) {s t : State} (h : State.Cong (n + k) s t)
    (ho : s.f % 2 = 1) : State.Cong k (run r s n) (run r t n) ∧ mat r s n = mat r t n := by
  induction n generalizing k with
  | zero => exact ⟨by simpa using h, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (k + 1) (by rwa [show n + (k + 1) = n + 1 + k by ring])
    exact ⟨(h1.step _ (run_odd r s ho n)).1, by rw [mat_succ, mat_succ, h2, h1.stepMat]⟩

/-- After at least one step, `f` is right to one more bit than `g`. -/
theorem run_cong_f (r : Rule) (n k : Nat) {s t : State} (h : State.Cong (n + 1 + k) s t)
    (ho : s.f % 2 = 1) : (2 : Int) ^ (k + 1) ∣ (run r s (n + 1)).f - (run r t (n + 1)).f :=
  (((run_cong r n (k + 1) (by rwa [show n + (k + 1) = n + 1 + k by ring]) ho).1).step _
    (run_odd r s ho n)).2

theorem State.cong_low (n : Nat) (s : State) : State.Cong n s (s.low n) :=
  ⟨rfl, by simp [State.low, Int.dvd_self_sub_emod], by simp [State.low, Int.dvd_self_sub_emod]⟩

/-- The matrix and the counter after `n` steps can be computed from the low `n` bits. -/
theorem mat_low (r : Rule) (s : State) (ho : s.f % 2 = 1) (n : Nat) :
    mat r (s.low n) n = mat r s n ∧ (run r (s.low n) n).y = (run r s n).y := by
  obtain ⟨h1, h2⟩ := run_cong r n 0 (s.cong_low n) ho
  exact ⟨h2.symm, h1.1.symm⟩

/-- Negating both numbers negates the whole run and keeps counters and matrices. -/
theorem run_mat_neg (r : Rule) (s : State) (ho : s.f % 2 = 1) (n : Nat) :
    run r ⟨s.y, -s.f, -s.g⟩ n = ⟨(run r s n).y, -(run r s n).f, -(run r s n).g⟩ ∧
    mat r ⟨s.y, -s.f, -s.g⟩ n = mat r s n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨by rw [run_succ, ih.1, step_neg _ _ _ _ (run_odd r s ho n)]; rfl, ?_⟩
    rw [mat_succ, mat_succ, ih.1, ih.2]
    congr 1
    unfold stepMat
    rw [show -(run r s n).g % 2 = (run r s n).g % 2 by omega]

-- A small instance: six half-delta steps from `(f, g) = (11, 7)`.
example : run halfDelta (start 11 7) 6 = ⟨-1, -1, 0⟩ ∧
    mat halfDelta (start 11 7) 6 = ⟨-2, -6, 7, -11⟩ := by decide

end NistP.Inversion
