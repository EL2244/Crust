import NistP.Models.P384Ifma128.Join
import NistP.Formulas.Shipped.Odd63Scaled
import NistP.Formulas.Shipped.SixStart
import NistP.Formulas.Shipped.SixEnd
import NistP.Formulas.Doubling.DblSix2m6s
import NistP.Formulas.Addition.MaddSixSquares9m3s
import NistP.Scalar.WindowSchemes
import NistP.Spec.ExecThm
import NistP.Spec.P384

/-!
# P-384, IFMA on 128-bit registers: `[k]P` on field elements

The table of odd multiples at one scale, the state of the top digit's entry, 63 windows of six doublings and one
addition, and the scaling at the end.  A state is the list `[m, v, z, A, W]`.
-/
namespace NistP.Models.P384Ifma128
open NistP.Formulas

section Model
variable {F : Type*} [CommRing F]

/-- `[ye₁, xe₁, ye₃, xe₃, .., ye₆₃, xe₆₃, f]`. -/
def table (x y : F) : List F := odd_63_scaled.prog.eval [x, 6 * (x ^ 2 - 1), 2 * y]

/-- The entry `[xe, ±ye]` of digit `w`. -/
def row (T : List F) (K w : ℕ) : List F :=
  let i := digitIndex K w
  [T.getD (2 * i + 1) 0, if digitNeg K w then -T.getD (2 * i) 0 else T.getD (2 * i) 0]

/-- The top digit is positive; its entry is taken as it is. -/
def start (T : List F) (K : ℕ) : List F :=
  let i := digitIndex K 63
  six_start.prog.eval [T.getD (2 * i + 1) 0, T.getD (2 * i) 0, T.getD 64 0]

def double (s : List F) : List F := dbl_six_2m6s.prog.eval s

/-- Six doublings and the addition of an entry. -/
def window (s e : List F) : List F := madd_six_squares_9m3s.prog.eval ((double^[6] s).take 3 ++ e)

/-- `[X, ±Y, Z]`; `third` is `1 / 3`. -/
def finish (third : F) (neg : Bool) (s : List F) (f : F) : List F :=
  let r := six_end.prog.eval (s.take 3 ++ [f, third])
  [r.getD 0 0, if neg then -r.getD 1 0 else r.getD 1 0, r.getD 2 0]

/-- The routine `[k]P`. -/
def coreMul (third : F) (k : ℕ) (x y : F) : List F :=
  let K := (recode k).1
  let T := table x y
  finish third (recode k).2
    ((List.range 63).foldl (fun s j => window s (row T K (62 - j))) (start T K)) (T.getD 64 0)

end Model

theorem table_spec {x y : P384.F} {P : P384.Point} (hP : IsAff P x y) (i : ℕ) (hi : i < 32) :
    Rep.jac ((2 * i + 1 : ℤ) • P) (6 * (table x y).getD (2 * i + 1) 0) (6 * (table x y).getD (2 * i) 0)
      (6 * (table x y).getD 64 0) := by
  have nz : ∀ j : ℤ, 0 < j ∧ j < 64 → j • P ≠ 0 := fun j h e => by
    have := Int.le_of_dvd h.1 ((P384.zsmul_eq_zero_iff hP.ne_zero j).1 e)
    have : (64 : ℤ) < P384.n := by decide +kernel
    omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e⟩ :=
    odd_63_scaled.shape x (6 * (x ^ 2 - 1)) (2 * y)
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ :=
    odd_63_scaled.correct h₂ h₃ ⟨x, y, hP, rfl, rfl⟩ (by ring) e rfl
      (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
      (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
      (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
      (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
      (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
      (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
  rw [table, e]
  interval_cases i
  · simpa using a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a5
  · exact a6
  · exact a7
  · exact a8
  · exact a9
  · exact a10
  · exact a11
  · exact a12
  · exact a13
  · exact a14
  · exact a15
  · exact a16
  · exact a17
  · exact a18
  · exact a19
  · exact a20
  · exact a21
  · exact a22
  · exact a23
  · exact a24
  · exact a25
  · exact a26
  · exact a27
  · exact a28
  · exact a29
  · exact a30
  · exact a31

theorem doubles {R : P384.Point} {m v z c A W : P384.F} (h : Rep.jacSix R m v z c A W) (j : ℕ) :
    ∃ m' v' z' A' W', double^[j] [m, v, z, A, W] = [m', v', z', A', W'] ∧
      Rep.jacSix ((-2 : ℤ) ^ j • R) m' v' z' (2 ^ j * c) A' W' := by
  induction j with
  | zero => exact ⟨_, _, _, _, _, rfl, by simpa using h⟩
  | succ j ih =>
    obtain ⟨m', v', z', A', W', e, r⟩ := ih
    obtain ⟨_, _, _, _, _, e'⟩ := dbl_six_2m6s.shape m' v' z' A' W'
    have n0 : (2 : ℤ) • ((-2 : ℤ) ^ j • R) ≠ 0 := by
      obtain ⟨_, _, r, -⟩ := r
      rw [ne_eq, P384.zsmul_eq_zero_iff r.ne_zero]; decide +kernel
    refine ⟨_, _, _, _, _, by rw [Function.iterate_succ_apply', e, double, e'], ?_⟩
    rw [pow_succ', mul_smul, pow_succ', mul_assoc]
    exact dbl_six_2m6s.correct h₂ h₃ r e' n0

theorem window_spec {A E : P384.Point} {m v z c a W xe ye : P384.F} (h : Rep.jacSix (-A) m v z c a W)
    (hE : Rep.jac E (6 * xe) (6 * ye) (384 * c)) (ok : AddOk (2 ^ 6 • A) E) :
    ∃ m' v' z' a' W', window [m, v, z, a, W] [xe, ye] = [m', v', z', a', W'] ∧
      Rep.jacSix (-(2 ^ 6 • A + E)) m' v' z' c a' W' := by
  obtain ⟨half, hh⟩ := exists_inv' h₂
  obtain ⟨third, ht⟩ := exists_inv' h₃
  obtain ⟨m', v', z', A', W', e, x, y, r, hz, hc, e1, e2, -⟩ := doubles h 6
  have hc := right_ne_zero_of_mul hc
  obtain ⟨x', y', r', -, e3, e4⟩ := hE
  have h6 : (6 : P384.F) ≠ 0 := num_ne h₂ h₃ 1 1 (by norm_num)
  have e3 : xe = x' * c ^ 2 * (2 ^ 13 * 3) := mul_left_cancel₀ h6 (by linear_combination e3)
  have e4 : ye = y' * c ^ 3 * (2 ^ 20 * 3 ^ 2) := mul_left_cancel₀ h6 (by linear_combination e4)
  have r : IsAff (-(2 ^ 6 • A)) x y := r.congr (by module)
  obtain ⟨_, _, _, _, _, e'⟩ := madd_six_squares_9m3s.shape m' v' z' xe ye
  refine ⟨_, _, _, _, _, by rw [window, e]; exact e', ?_⟩
  rw [neg_add]
  refine madd_six_squares_9m3s.correct h₂ h₃ hh ht ⟨x, y, r, ?_, ?_, ?_⟩ ⟨x', -y', r'.neg, hc, ?_, ?_⟩ hc hz e'
    ok.neg_left.neg_right.ne ok.neg_left.neg_right.ne_neg
  · exact mul_ne_zero (mul_ne_zero (num_ne h₂ h₃ 7 0 (by norm_num)) hc) hz
  · linear_combination third * e1 + x * (128 * c * z') ^ 2 * ht
  · linear_combination -e2
  · calc _ = x' * c ^ 2 * (2 * half) ^ 13 * (3 * third) := by rw [e3]; ring
      _ = _ := by rw [hh, ht]; ring
  · calc _ = -y' * c ^ 3 * (2 * half) ^ 20 * (3 * third) ^ 2 := by rw [e4]; ring
      _ = _ := by rw [hh, ht]; ring

theorem digit_eq (K w : ℕ) : digitIndex K w < 32 ∧
    oddDigit (K + 2 ^ 384) (6 * w) 6 = sgn (digitNeg K w) * (2 * digitIndex K w + 1) := by
  have e : bitsAt (K + 2 ^ 384) (6 * w + 1) 6 = digitBits K w := by
    rw [bitsAt, digitBits, Nat.add_comm (6 * w), Nat.shiftRight_add]
    congr 2
    simp only [Nat.shiftRight_eq_div_pow]; omega
  have : digitBits K w < 64 := Nat.mod_lt _ (by decide)
  rw [oddDigit_eq, e, digitIndex, digitNeg]
  by_cases h : 32 ≤ digitBits K w
  · simp [h, not_lt.2 h, sgn]; omega
  · simp [h, not_le.1 h, sgn]; omega

theorem row_spec {x y : P384.F} {P : P384.Point} (hP : IsAff P x y) (K w : ℕ) :
    ∃ xe ye, row (table x y) K w = [xe, ye] ∧
      Rep.jac (oddDigit (K + 2 ^ 384) (6 * w) 6 • P) (6 * xe) (6 * ye) (6 * (table x y).getD 64 0) := by
  obtain ⟨hi, e⟩ := digit_eq K w
  obtain ⟨x', y', r, hf, e1, e2⟩ := table_spec hP _ hi
  refine ⟨_, _, rfl, ?_⟩
  rw [e]
  cases digitNeg K w
  · exact ⟨x', y', r.congr (by simp [sgn]), hf, e1, e2⟩
  · exact ⟨x', -y', r.neg.congr (by simp only [sgn, ite_true]; module), hf, e1, by
      simp only [ite_true]; linear_combination -e2⟩


/-- STATUS: P-384, IFMA on 128 bits, `[k]P`, as a relation: if the states begin with the entry of the top digit and each is
made from the one before by a window, the last one gives Jacobian coordinates of `k P`, for every point `P` and
`1 ≤ k < n`. -/
theorem mul_rel {third x y : P384.F} (h3 : 3 * third = 1) {P : P384.Point} (hP : IsAff P x y) {k : ℕ}
    (h0 : 0 < k) (hk : k < P384.n) (st : ℕ → List P384.F)
    (hs : st 0 = start (table x y) (recode k).1)
    (hw : ∀ j < 63, st (j + 1) = window (st j) (row (table x y) (recode k).1 (62 - j))) :
    ∃ X Y Z, finish third (recode k).2 (st 63) ((table x y).getD 64 0) = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z := by
  have hr : recode k = p384Six.choose k := by
    show _ = avoid _ (badScalar _ 6) _
    rw [badScalar_384.2.2.2.2.1]; rfl
  have hsafe : Safe _ 6 _ _ := p384Six.safe k h0 hk
  have hcong := p384Six.congr k h0 hk
  have hlt : (p384Six.choose k).1 < 2 ^ (378 + 6) := lt_of_le_of_lt hsafe.le p384Six.bound_lt
  rw [← hr] at hsafe hcong hlt
  generalize recode k = r at *
  obtain ⟨K, neg⟩ := r
  dsimp only at *
  have hn := P384.addOrderOf_eq hP.ne_zero
  obtain ⟨i64, h64⟩ := exists_inv' (num_ne h₂ h₃ 6 0 (show (64 : P384.F) = _ by norm_num))
  obtain ⟨c, hc⟩ : ∃ c, (table x y).getD 64 0 = 64 * c := ⟨i64 * (table x y).getD 64 0, by
    rw [← mul_assoc, h64, one_mul]⟩
  have hc' : 6 * (table x y).getD 64 0 = 384 * c := by rw [hc]; ring
  have key := hsafe.loop hn (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (fun _ s A => ∃ m v z a W, s = [m, v, z, a, W] ∧ Rep.jacSix (-A) m v z c a W) (fun i => st (63 - i)) 63
    (fun i hi A ⟨m, v, z, a, W, e, h⟩ _ ok => by
      obtain ⟨xe, ye, e1, h1⟩ := row_spec hP K i
      rw [oddDigit_add_pow (by omega), hc'] at h1
      have := hw (62 - i) (by omega)
      rw [show 62 - i + 1 = 63 - i by omega, show 62 - (62 - i) = i by omega,
        show 62 - i = 63 - (i + 1) by omega, e, e1] at this
      rw [this]
      exact window_spec h h1 ok)
    (by
      obtain ⟨hi, e⟩ := digit_eq K 63
      have e2 := oddDigit_top hlt (by decide)
      have hpos := oddPrefix_pos K 378
      have h1 := table_spec hP _ hi
      have e3 : (oddPrefix K (6 * 63) : ℤ) = 2 * digitIndex K 63 + 1 := by
        have e : (oddPrefix K 378 : ℤ) = _ := e2.symm.trans e
        show (oddPrefix K 378 : ℤ) = _
        revert e; cases digitNeg K 63 <;> simp [sgn]; omega
      obtain ⟨_, _, _, _, _, e'⟩ := six_start.shape ((table x y).getD (2 * digitIndex K 63 + 1) 0)
        ((table x y).getD (2 * digitIndex K 63) 0) ((table x y).getD 64 0)
      rw [hc'] at h1
      refine ⟨_, _, _, _, _, hs.trans e', ?_⟩
      rw [e3]
      obtain ⟨_, _, -, hz, -⟩ := id h1
      exact six_start.correct h₂ h₃ h1 (right_ne_zero_of_mul hz) hc e')
  obtain ⟨m, v, z, a, W, e, h⟩ := key
  obtain ⟨X, Y, Z, e'⟩ := six_end.shape m v z ((table x y).getD 64 0) third
  obtain ⟨x', y', r, hZ, e1, e2⟩ := six_end.correct h₂ h₃ h3 h hc e'
  have e : st 63 = _ := e
  have e' : six_end.prog.eval (List.take 3 [m, v, z, a, W] ++ [(table x y).getD 64 0, third]) = _ := e'
  rw [finish, e, e', ← smul_of_choice hn (x := (K, neg)) hcong]
  refine ⟨_, _, _, rfl, ?_⟩
  cases neg
  · exact ⟨x', y', r.congr (by simp [sgn]), hZ, e1, e2⟩
  · exact ⟨x', -y', r.neg.congr (by simp [sgn]), hZ, e1, by
      show -Y = -y' * Z ^ 3
      linear_combination -e2⟩

/-- STATUS: P-384, IFMA on 128 bits: the model of `[k]P` gives Jacobian coordinates of `k P` with `Z ≠ 0`, for every
point `P = (x, y)` of the curve and `1 ≤ k < n`. -/
theorem coreMul_correct {third x y : P384.F} (h3 : 3 * third = 1) {P : P384.Point} (hP : IsAff P x y) {k : ℕ}
    (h0 : 0 < k) (hk : k < P384.n) :
    ∃ X Y Z, coreMul third k x y = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z :=
  mul_rel h3 hP h0 hk
    (fun i => (List.range i).foldl (fun s j => window s (row (table x y) (recode k).1 (62 - j)))
      (start (table x y) (recode k).1)) rfl
    fun j _ => by rw [List.range_succ, List.foldl_append]; rfl

end NistP.Models.P384Ifma128
