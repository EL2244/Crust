import NistP.Models.Vartime.P384Avx512f
import NistP.Models.Common.Frame
import NistP.Formulas.Shipped.MinusTwelveSums
import NistP.Formulas.Shipped.MinusTwelveSumsSixAffine
import NistP.Formulas.Shipped.MinusSixSumsForeign
import NistP.Formulas.Shipped.SixDifferences
import NistP.Formulas.Doubling.DblLineNeg5m3s
import NistP.Formulas.Addition.MaddLineNeg8m3s

/-!
# P-384, IFMA on four lanes, variable time: columns of six points and Horner's rule

Each of 24 columns has four points over the common denominator (the frame) of a table and two affine points. Each
level of sums negates; the four points pass three levels and the affine points two, after which all columns have one
frame. Lane `l` has the columns `4 v + l`. Nothing tests for exceptional additions: they make `Z = 0`.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.Vartime.P384Ifma256
open NistP.Formulas NistP.Sched NistP.Models.P384Avx512f

/-- The lower teeth and the top tooth of a look-up: bit `m + v` of the signs has the weight `2 ^ (e + v)`. -/
def teethAt (m e : Nat) (low : List Nat) (top : Nat) : List Tooth × Tooth :=
  (low.map fun v => (m + v, e + v), (m + top, e + top))

def partTeeth (j c : Nat) := teethAt (96 * j + 4 * c) (96 * j) [0, 1, 2] 3

def mul2Teeth (h c : Nat) := teethAt (192 * h + 4 * c) (192 * h) [0, 1, 2, 3, 96, 97, 98] 99

def halfTeeth (h c : Nat) := teethAt (8 * c + 4 * h) (4 * h) [0, 1, 2] 3

def byteTeeth (h c : Nat) := teethAt (192 * h + 8 * c) (192 * h) [0, 1, 2, 3, 4, 5, 6] 7

section Model
variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R]

/-- A pair of looked-up points, and a pair of sums. -/
def turned (a b : R × R) : List R := [b.1 - a.1, a.1 + b.1, a.2 - b.2, a.2 + b.2]

def straight (a b : R × R) : List R := [b.1 - a.1, a.1 + b.1, b.2 - a.2, a.2 + b.2]

def pt (l : List R) (k : Nat) : R × R := (nth l (2 * k), nth l (2 * k + 1))

def firstSums (a b : Nat → R × R) : List R :=
  minus_twelve_sums.prog.eval ((List.range 12).flatMap fun k => turned (a k) (b k))

def middleSums (a b : Nat → R × R) (D Z : R) : List R :=
  minus_twelve_sums_six_affine.prog.eval (((List.range 6).flatMap fun k => straight (a k) (b k)) ++
    ((List.range 6).flatMap fun k => turned (a (k + 6)) (b (k + 6))) ++ [D, Z])

def lastSums (a b : Nat → R × R) (o : R) : List R :=
  minus_six_sums_foreign.prog.eval (((List.range 6).flatMap fun k => straight (a k) (b k)) ++ [o])

/-! `e c j` is point `j < 4` of column `c`, at the scale `p q`; `g c h` is its affine point `h < 2`. -/
variable (e g : Nat → Nat → R × R) (p q : R)

def first (l : Nat) : List R :=
  firstSums (fun k => e (4 * (k % 6) + l) (2 * (k / 6))) fun k => e (4 * (k % 6) + l) (2 * (k / 6) + 1)

def middle (l : Nat) : List R :=
  middleSums (fun k => if k < 6 then pt (first e l) k else g (4 * (k - 6) + l) 0)
    (fun k => if k < 6 then pt (first e l) (k + 6) else g (4 * (k - 6) + l) 1) (nth (first e l) 24) (p * q)

/-- What a lane gives to the last frame, from its middle sums. -/
def share (m : List R) : R :=
  nth (six_differences.prog.eval (((List.range 6).map fun k => (pt m (k + 6)).1 - (pt m k).1) ++ [nth m 24])) 0

/-- From the middle sums `M` of the four lanes: column `c` as `(x, 2 y)`, and the scale of all columns. -/
def column (M : Nat → List R) (c : Nat) : R × R :=
  let l := c % 4
  pt (lastSums (pt (M l)) (fun k => pt (M l) (k + 6))
    (share (M (l ^^^ 1)) * (share (M (l ^^^ 2)) * share (M (l ^^^ 3))))) (c / 4)

def frame (M : Nat → List R) : R :=
  ((4 : Int) : R) * (p * (share (M 0) * share (M 1))) * (q * (share (M 2) * share (M 3)))

/-- A doubling of the state `[X, N, Z, f₁, f₂, f₃]`, whose tangent has the numerator `f₁ f₂ + f₃ N`. -/
def double (s : List R) : List R :=
  let r := dbl_line_neg_5m3s.prog.eval s
  [nth r 0, nth r 1, nth r 2, nth r 3, nth r 3, nth r 4]

/-- The state after `i` columns below the top one, with `w` doublings a column. -/
def state (w : Nat) (col : Nat → R × R) (Z : R) : Nat → List R
  | 0 => [(col 23).1, -(col 23).2, ((1 : Int) : R), (col 23).1 - Z * Z, ((3 : Int) : R) * ((col 23).1 + Z * Z),
      ((0 : Int) : R)]
  | i + 1 => madd_line_neg_8m3s.prog.eval ((double^[w] (state w col Z i)).take 3 ++ [(col (22 - i)).1, (col (22 - i)).2])

def result (w : Nat) (col : Nat → R × R) (Z : R) : List R :=
  let s := state w col Z 23
  [((4 : Int) : R) * nth s 0, -(((4 : Int) : R) * nth s 1), ((2 : Int) : R) * (nth s 2 * Z)]

/-- The sum of the columns, Jacobian; `Z = 0` if inconclusive. -/
def sumColumns (w : Nat) : List R := result w (column (middle e g p q)) (frame p q (middle e g p q))

/-- The point that the signs `x` select, negated if exactly one of these holds: `s` is set, the column `c` is odd. -/
def look (tab : Nat → R × R) (x : Nat) (s : Bool) (teeth : List Tooth × Tooth) (c : Nat) : R × R :=
  negIf (s ^^ c % 2 == 1) (pick tab x (.bit teeth.2.1) (sels teeth.1))

/-- `[a] G + [b] P` from the odd multiples `tab j` of `2 ^ (96 j) P` over `p q` and the two tables `gt` of `G`. -/
def coreMul2 (tab gt : Nat → Nat → R × R) (p q : R) (a b : Nat) : List R :=
  sumColumns (fun c j => look (tab j) (mulSigns b) (!(oddScalar b).2) (partTeeth j c) c)
    (fun c h => look (gt h) (mulSigns a) (oddScalar a).2 (mul2Teeth h c) c) p q 4

/-- `±[k₀] P₀ ± [k₁] P₁ + [w] G` from the odd multiples `tab j` of `P₀, 16 P₀, P₁, 16 P₁`. -/
def coreHalf (tab gt : Nat → Nat → R × R) (p q : R) (k : Nat → Nat) (minus : Nat → Bool) (w : Nat) : List R :=
  sumColumns (fun c j => look (tab j) ((k (j / 2) + 2 ^ 192) >>> 1) (!minus (j / 2)) (halfTeeth (j % 2) c) c)
    (fun c h => look (gt h) (mulSigns w) (oddScalar w).2 (byteTeeth h c) c) p q 8

end Model

variable {A B : ℕ → P384.Point} {a b : ℕ → P384.F × P384.F} {F : P384.F}

private theorem first_exact (h : ∀ k < 12, Rep.jac (A k) (a k).1 (a k).2 F ∧ Rep.jac (B k) (b k).1 (b k).2 F)
    (hz : nth (firstSums a b) 24 ≠ 0) (k : ℕ) (hk : k < 12) :
    Rep.jac (-A k - B k) (pt (firstSums a b) k).1 (pt (firstSums a b) k).2 (2 * nth (firstSums a b) 24 * F) := by
  obtain ⟨X0, Y0, X1, Y1, X2, Y2, X3, Y3, X4, Y4, X5, Y5, X6, Y6, X7, Y7, X8, Y8, X9, Y9, X10, Y10, X11, Y11, D, ε⟩ := minus_twelve_sums.shape (𝔽 := P384.F)
    ((b 0).1 - (a 0).1) ((a 0).1 + (b 0).1) ((a 0).2 - (b 0).2) ((a 0).2 + (b 0).2)
    ((b 1).1 - (a 1).1) ((a 1).1 + (b 1).1) ((a 1).2 - (b 1).2) ((a 1).2 + (b 1).2)
    ((b 2).1 - (a 2).1) ((a 2).1 + (b 2).1) ((a 2).2 - (b 2).2) ((a 2).2 + (b 2).2)
    ((b 3).1 - (a 3).1) ((a 3).1 + (b 3).1) ((a 3).2 - (b 3).2) ((a 3).2 + (b 3).2)
    ((b 4).1 - (a 4).1) ((a 4).1 + (b 4).1) ((a 4).2 - (b 4).2) ((a 4).2 + (b 4).2)
    ((b 5).1 - (a 5).1) ((a 5).1 + (b 5).1) ((a 5).2 - (b 5).2) ((a 5).2 + (b 5).2)
    ((b 6).1 - (a 6).1) ((a 6).1 + (b 6).1) ((a 6).2 - (b 6).2) ((a 6).2 + (b 6).2)
    ((b 7).1 - (a 7).1) ((a 7).1 + (b 7).1) ((a 7).2 - (b 7).2) ((a 7).2 + (b 7).2)
    ((b 8).1 - (a 8).1) ((a 8).1 + (b 8).1) ((a 8).2 - (b 8).2) ((a 8).2 + (b 8).2)
    ((b 9).1 - (a 9).1) ((a 9).1 + (b 9).1) ((a 9).2 - (b 9).2) ((a 9).2 + (b 9).2)
    ((b 10).1 - (a 10).1) ((a 10).1 + (b 10).1) ((a 10).2 - (b 10).2) ((a 10).2 + (b 10).2)
    ((b 11).1 - (a 11).1) ((a 11).1 + (b 11).1) ((a 11).2 - (b 11).2) ((a 11).2 + (b 11).2)
  rw [show firstSums a b = _ from ε] at hz ⊢
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := (minus_twelve_sums.core two_ne384 three_ne384
    (h 0 (by omega)).1 (h 0 (by omega)).2 (h 1 (by omega)).1 (h 1 (by omega)).2 (h 2 (by omega)).1 (h 2 (by omega)).2 (h 3 (by omega)).1 (h 3 (by omega)).2 (h 4 (by omega)).1 (h 4 (by omega)).2 (h 5 (by omega)).1 (h 5 (by omega)).2 (h 6 (by omega)).1 (h 6 (by omega)).2 (h 7 (by omega)).1 (h 7 (by omega)).2 (h 8 (by omega)).1 (h 8 (by omega)).2 (h 9 (by omega)).1 (h 9 (by omega)).2 (h 10 (by omega)).1 (h 10 (by omega)).2 (h 11 (by omega)).1 (h 11 (by omega)).2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ε (.inl hz)).2.2
  interval_cases k <;> assumption

private theorem middle_exact {D Z : P384.F} (hz : nth (middleSums a b D Z) 24 ≠ 0) : D ≠ 0 ∧
    ((∀ k < 6, Rep.jac (A k) (a k).1 (a k).2 (2 * D * Z) ∧ Rep.jac (B k) (b k).1 (b k).2 (2 * D * Z)) →
    (∀ k < 6, Rep.aff (A (k + 6)) (a (k + 6)).1 (a (k + 6)).2 ∧ Rep.aff (B (k + 6)) (b (k + 6)).1 (b (k + 6)).2) →
    ∀ k < 12, Rep.jac (-A k - B k) (pt (middleSums a b D Z) k).1 (pt (middleSums a b D Z) k).2
      (2 * nth (middleSums a b D Z) 24 * Z)) := by
  obtain ⟨X0, Y0, X1, Y1, X2, Y2, X3, Y3, X4, Y4, X5, Y5, X6, Y6, X7, Y7, X8, Y8, X9, Y9, X10, Y10, X11, Y11, E, ε⟩ := minus_twelve_sums_six_affine.shape (𝔽 := P384.F)
    ((b 0).1 - (a 0).1) ((a 0).1 + (b 0).1) ((b 0).2 - (a 0).2) ((a 0).2 + (b 0).2)
    ((b 1).1 - (a 1).1) ((a 1).1 + (b 1).1) ((b 1).2 - (a 1).2) ((a 1).2 + (b 1).2)
    ((b 2).1 - (a 2).1) ((a 2).1 + (b 2).1) ((b 2).2 - (a 2).2) ((a 2).2 + (b 2).2)
    ((b 3).1 - (a 3).1) ((a 3).1 + (b 3).1) ((b 3).2 - (a 3).2) ((a 3).2 + (b 3).2)
    ((b 4).1 - (a 4).1) ((a 4).1 + (b 4).1) ((b 4).2 - (a 4).2) ((a 4).2 + (b 4).2)
    ((b 5).1 - (a 5).1) ((a 5).1 + (b 5).1) ((b 5).2 - (a 5).2) ((a 5).2 + (b 5).2)
    ((b 6).1 - (a 6).1) ((a 6).1 + (b 6).1) ((a 6).2 - (b 6).2) ((a 6).2 + (b 6).2)
    ((b 7).1 - (a 7).1) ((a 7).1 + (b 7).1) ((a 7).2 - (b 7).2) ((a 7).2 + (b 7).2)
    ((b 8).1 - (a 8).1) ((a 8).1 + (b 8).1) ((a 8).2 - (b 8).2) ((a 8).2 + (b 8).2)
    ((b 9).1 - (a 9).1) ((a 9).1 + (b 9).1) ((a 9).2 - (b 9).2) ((a 9).2 + (b 9).2)
    ((b 10).1 - (a 10).1) ((a 10).1 + (b 10).1) ((a 10).2 - (b 10).2) ((a 10).2 + (b 10).2)
    ((b 11).1 - (a 11).1) ((a 11).1 + (b 11).1) ((a 11).2 - (b 11).2) ((a 11).2 + (b 11).2) D Z
  rw [show middleSums a b D Z = _ from ε] at hz ⊢
  refine ⟨fun e => hz (minus_twelve_sums_six_affine.lines ε (by intros; change E = 0; simp only [*, mul_zero, zero_mul])), fun h h' k hk => ?_⟩
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := (minus_twelve_sums_six_affine.core two_ne384 three_ne384
    (h 0 (by omega)).1 (h 0 (by omega)).2 (h 1 (by omega)).1 (h 1 (by omega)).2 (h 2 (by omega)).1 (h 2 (by omega)).2 (h 3 (by omega)).1 (h 3 (by omega)).2 (h 4 (by omega)).1 (h 4 (by omega)).2 (h 5 (by omega)).1 (h 5 (by omega)).2
    (h' 0 (by omega)).1 (h' 0 (by omega)).2 (h' 1 (by omega)).1 (h' 1 (by omega)).2 (h' 2 (by omega)).1 (h' 2 (by omega)).2 (h' 3 (by omega)).1 (h' 3 (by omega)).2 (h' 4 (by omega)).1 (h' 4 (by omega)).2 (h' 5 (by omega)).1 (h' 5 (by omega)).2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ε (.inl hz)).2.2
  interval_cases k <;> assumption

private theorem last_exact {o : P384.F} (ho : o ≠ 0)
    (h : ∀ k < 6, Rep.jac (A k) (a k).1 (a k).2 F ∧ Rep.jac (B k) (b k).1 (b k).2 F)
    (hd : ∀ k < 6, (b k).1 - (a k).1 ≠ 0) (k : ℕ) (hk : k < 6) :
    Rep.jacN (-A k - B k) (pt (lastSums a b o) k).1 (pt (lastSums a b o) k).2
      (2 * (o * (((b 0).1 - (a 0).1) * ((b 1).1 - (a 1).1) * ((b 2).1 - (a 2).1) * ((b 3).1 - (a 3).1) * ((b 4).1 - (a 4).1) * ((b 5).1 - (a 5).1))) * F) := by
  have ne : ∀ k < 6, A k ≠ B k ∧ A k ≠ -B k := fun k hk => by
    have := (Over.sub_ne_zero_iff (h k hk).1.over.2 (h k hk).2.over.1 (h k hk).1.over.1).1 (hd k hk)
    exact ⟨(sub_ne_zero.1 this.1).symm, fun e => this.2 (by rw [e, add_neg_cancel])⟩
  obtain ⟨X0, Y0, X1, Y1, X2, Y2, X3, Y3, X4, Y4, X5, Y5, W, ε⟩ := minus_six_sums_foreign.shape (𝔽 := P384.F)
    ((b 0).1 - (a 0).1) ((a 0).1 + (b 0).1) ((b 0).2 - (a 0).2) ((a 0).2 + (b 0).2)
    ((b 1).1 - (a 1).1) ((a 1).1 + (b 1).1) ((b 1).2 - (a 1).2) ((a 1).2 + (b 1).2)
    ((b 2).1 - (a 2).1) ((a 2).1 + (b 2).1) ((b 2).2 - (a 2).2) ((a 2).2 + (b 2).2)
    ((b 3).1 - (a 3).1) ((a 3).1 + (b 3).1) ((b 3).2 - (a 3).2) ((a 3).2 + (b 3).2)
    ((b 4).1 - (a 4).1) ((a 4).1 + (b 4).1) ((b 4).2 - (a 4).2) ((a 4).2 + (b 4).2)
    ((b 5).1 - (a 5).1) ((a 5).1 + (b 5).1) ((b 5).2 - (a 5).2) ((a 5).2 + (b 5).2) o
  rw [show lastSums a b o = _ from ε]
  obtain ⟨r0, r1, r2, r3, r4, r5, rfl⟩ := minus_six_sums_foreign.correct two_ne384 three_ne384
    (h 0 (by omega)).1 (h 0 (by omega)).2 (h 1 (by omega)).1 (h 1 (by omega)).2 (h 2 (by omega)).1 (h 2 (by omega)).2 (h 3 (by omega)).1 (h 3 (by omega)).2 (h 4 (by omega)).1 (h 4 (by omega)).2 (h 5 (by omega)).1 (h 5 (by omega)).2 ho
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ε
    (ne 0 (by omega)).1 (ne 0 (by omega)).2 (ne 1 (by omega)).1 (ne 1 (by omega)).2 (ne 2 (by omega)).1 (ne 2 (by omega)).2 (ne 3 (by omega)).1 (ne 3 (by omega)).2 (ne 4 (by omega)).1 (ne 4 (by omega)).2 (ne 5 (by omega)).1 (ne 5 (by omega)).2
  interval_cases k <;> assumption

private theorem share_eq (m : List P384.F) : share m =
    ((pt m 6).1 - (pt m 0).1) * ((pt m 7).1 - (pt m 1).1) * ((pt m 8).1 - (pt m 2).1) * ((pt m 9).1 - (pt m 3).1) * ((pt m 10).1 - (pt m 4).1) * ((pt m 11).1 - (pt m 5).1) * nth m 24 := by
  obtain ⟨r, ε⟩ := six_differences.shape ((pt m 6).1 - (pt m 0).1) ((pt m 7).1 - (pt m 1).1) ((pt m 8).1 - (pt m 2).1) ((pt m 9).1 - (pt m 3).1) ((pt m 10).1 - (pt m 4).1) ((pt m 11).1 - (pt m 5).1) (nth m 24)
  rw [show share m = r from congrArg (nth · 0) ε]
  exact six_differences.correct (a := 0) (b := 0) two_ne384 three_ne384 ε

variable {E G : ℕ → ℕ → P384.Point} {e g : ℕ → ℕ → P384.F × P384.F} {p q : P384.F}

theorem columns_exact (hE : ∀ c < 24, ∀ j < 4, Rep.jac (E c j) (e c j).1 (e c j).2 (p * q))
    (hG : ∀ c < 24, ∀ h < 2, Rep.aff (G c h) (g c h).1 (g c h).2) (hz : frame p q (middle e g p q) ≠ 0)
    {c : ℕ} (hc : c < 24) : Rep.jacN (G c 0 + G c 1 - (E c 0 + E c 1 + E c 2 + E c 3))
      (column (middle e g p q) c).1 (column (middle e g p q) c).2 (frame p q (middle e g p q)) := by
  have nz : ∀ l < 4, share (middle e g p q l) ≠ 0 := fun l hl e => hz (by
    unfold frame; interval_cases l <;> simp [e])
  have hl : c % 4 < 4 := by omega
  have s := nz _ hl
  rw [share_eq] at s
  obtain ⟨hD, m⟩ := middle_exact
    (A := fun k => if k < 6 then -E (4 * k + c % 4) 0 - E (4 * k + c % 4) 1 else G (4 * (k - 6) + c % 4) 0)
    (B := fun k => if k < 6 then -E (4 * k + c % 4) 2 - E (4 * k + c % 4) 3 else G (4 * (k - 6) + c % 4) 1)
    (right_ne_zero_of_mul s)
  have f := first_exact (A := fun k => E (4 * (k % 6) + c % 4) (2 * (k / 6)))
    (B := fun k => E (4 * (k % 6) + c % 4) (2 * (k / 6) + 1))
    (fun k hk => ⟨hE _ (by omega) _ (by omega), hE _ (by omega) _ (by omega)⟩) hD
  have m' : ∀ k < 12, Rep.jac _ (pt (middle e g p q (c % 4)) k).1 (pt (middle e g p q (c % 4)) k).2
      (2 * nth (middle e g p q (c % 4)) 24 * (p * q)) := m (fun k hk => by
      have f₁ := f k (by omega)
      have f₂ := f (k + 6) (by omega)
      simp only [show k % 6 = k by omega, show k / 6 = 0 by omega, show (k + 6) % 6 = k by omega,
        show (k + 6) / 6 = 1 by omega] at f₁ f₂
      simp only [hk, ite_true]
      exact ⟨f₁, f₂⟩) fun k hk => by
    simp only [show ¬ k + 6 < 6 by omega, ite_false]
    exact ⟨hG _ (by omega) _ (by omega), hG _ (by omega) _ (by omega)⟩
  clear m f hD
  generalize middle e g p q = M at *
  have := last_exact (a := pt (M (c % 4))) (b := fun k => pt (M (c % 4)) (k + 6))
    (o := share (M (c % 4 ^^^ 1)) * (share (M (c % 4 ^^^ 2)) * share (M (c % 4 ^^^ 3))))
    (mul_ne_zero (nz _ (Nat.xor_lt_two_pow (n := 2) hl (by omega)))
      (mul_ne_zero (nz _ (Nat.xor_lt_two_pow (n := 2) hl (by omega))) (nz _ (Nat.xor_lt_two_pow (n := 2) hl (by omega)))))
    (fun k hk => ⟨m' k (by omega), m' (k + 6) (by omega)⟩)
    (fun k hk h0 => s (by interval_cases k <;> simp [show _ = (0 : P384.F) from h0])) (c / 4) (by omega)
  simp only [show c / 4 < 6 by omega, show ¬ c / 4 + 6 < 6 by omega, ite_true, ite_false, Nat.add_sub_cancel,
    Nat.div_add_mod] at this
  have ef : frame p q M = 4 * (p * q) * share (M (c % 4)) *
      (share (M (c % 4 ^^^ 1)) * (share (M (c % 4 ^^^ 2)) * share (M (c % 4 ^^^ 3)))) := by
    rw [frame, Int.cast_ofNat]
    generalize c % 4 = l at hl
    interval_cases l <;> simp only [Nat.reduceXor] <;> ring
  rw [ef, share_eq (M (c % 4)), show G c 0 + G c 1 - (E c 0 + E c 1 + E c 2 + E c 3) =
    -(-(-E c 0 - E c 1) - (-E c 2 - E c 3)) - (-G c 0 - G c 1) by abel]
  refine cast (congrArg _ ?_) this
  simp only [Nat.reduceAdd]
  ring

section Horner
variable {a b : P384.F}

/-- The list is a state for `A`, if its `Z` is not zero. -/
private def St (A : Pt a b) (s : List P384.F) : Prop :=
  ∃ X N Z f₁ f₂ f₃, s = [X, N, Z, f₁, f₂, f₃] ∧ (Z ≠ 0 → Rep.jacLineP A X N Z f₁ f₂ f₃)

private theorem St.double {A : Pt a b} {s : List P384.F} (h : St A s) (h2 : A ≠ 0 → (2 : ℤ) • A ≠ 0) :
    St ((-2 : ℤ) • A) (double s) := by
  obtain ⟨X, N, Z, f₁, f₂, f₃, rfl, h⟩ := h
  obtain ⟨X', N', Z', D, l, ε⟩ := dbl_line_neg_5m3s.shape X N Z f₁ f₂ f₃
  refine ⟨X', N', Z', D, D, l, by rw [P384Ifma256.double, ε]; rfl, fun hz => ?_⟩
  have z : Z ≠ 0 := fun e => hz (dbl_line_neg_5m3s.lines ε (by intros; simp [*]))
  exact dbl_line_neg_5m3s.correct two_ne384 three_ne384 (h z) ε (h2 (h z).choose_spec.choose_spec.1.ne_zero)

private theorem St.add {A T : Pt a b} {s : List P384.F} {x n : P384.F} (h : St A s) (hT : Rep.affN T x n) :
    St (-(A + T)) (madd_line_neg_8m3s.prog.eval (s.take 3 ++ [x, n])) := by
  obtain ⟨X, N, Z, f₁, f₂, f₃, rfl, h⟩ := h
  obtain ⟨X', N', Z', E, D, r, ε⟩ := madd_line_neg_8m3s.shape X N Z x n
  refine ⟨X', N', Z', E, D, r, ε, fun hz => ?_⟩
  have z : Z' = 2 * ((x * Z ^ 2 - X) * Z) := madd_line_neg_8m3s.lines ε (by intros; subst_vars; rfl)
  obtain ⟨x₁, y₁, p₁, hZ, hX, hN, -⟩ := h fun e => hz (by rw [z, e]; ring)
  have ne : ¬ (A = T ∨ A = -T) := fun k => hz (by
    obtain ⟨_, _, p₂, ex, -⟩ := hT
    rw [z, hX, ex, (p₁.x_eq_iff p₂).2 k]; ring)
  obtain ⟨x', y', p', hZ', hX', hN', hL⟩ := madd_line_neg_8m3s.correct two_ne384 three_ne384 ⟨x₁, y₁, p₁, hZ, hX, hN⟩ hT ε
    (fun k => ne (.inl k)) fun k => ne (.inr k)
  exact ⟨x', y', by rwa [neg_add'], hZ', hX', hN', by linear_combination hL⟩

end Horner

/-- Horner's rule without tests; the columns at odd places are negated. -/
theorem result_exact {w : ℕ} (hw : w % 2 = 0) {col : ℕ → P384.F × P384.F} {Z : P384.F} {C S : ℕ → P384.Point}
    (hc : Z ≠ 0 → ∀ c < 24, Rep.jacN (sgn (c % 2 == 1) • C c) (col c).1 (col c).2 Z) (h0 : S 0 = C 23)
    (hS : ∀ i, S (i + 1) = (2 : ℤ) ^ w • S i + C (22 - i)) :
    ∃ X Y Z', result w col Z = [X, Y, Z'] ∧ (Z' ≠ 0 → Rep.jac (S 23) X Y Z') := by
  refine ⟨_, _, _, rfl, fun hz => ?_⟩
  have hZ : Z ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hz)
  have two : ∀ A : P384.Point, frameHom hZ A ≠ 0 → (2 : ℤ) • frameHom hZ A ≠ 0 := fun A h => by
    rw [← map_zsmul, Ne, frameHom_eq_zero]
    exact P384.small_smul_ne (fun e => h (by rw [e, map_zero])) (by norm_num) (by norm_num)
  have dbl : ∀ (j : ℕ) (A : P384.Point) s, St (frameHom hZ A) s → St (frameHom hZ ((-2 : ℤ) ^ j • A)) (double^[j] s) := by
    intro j
    induction j with
    | zero => intro A s h; simpa using h
    | succ j ih =>
      intro A s h
      rw [Function.iterate_succ_apply, pow_succ (-2 : ℤ), mul_smul]
      exact ih _ _ (by rw [map_zsmul]; exact h.double (two A))
  have all : ∀ i ≤ 23, St (frameHom hZ (sgn (i % 2 == 1) • S i)) (state w col Z i) := by
    intro i
    induction i with
    | zero =>
      obtain ⟨x, y, p, hx, hn⟩ := affN_frameHom (hc hZ 23 (by omega))
      refine fun _ => ⟨_, _, _, _, _, _, rfl, fun _ => ⟨x, -y, ?_, by simp, by simp [hx], by simp [hn], ?_⟩⟩
      · simpa [sgn, h0] using p.neg
      · push_cast; ring
    | succ i ih =>
      intro hi
      have := (dbl w _ _ (ih (by omega))).add (affN_frameHom (hc hZ (22 - i) (by omega)))
      rw [← map_add, ← map_neg, (Nat.even_iff.2 hw).neg_pow] at this
      refine (congrArg (frameHom hZ) ?_ : _ = _) ▸ this
      rw [hS]
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · rw [show (i + 1) % 2 = 1 by omega, show (22 - i) % 2 = 0 by omega, h]; simp only [sgn]; simp
      · rw [show (i + 1) % 2 = 0 by omega, show (22 - i) % 2 = 1 by omega, h]; simp only [sgn]; simp; abel
  obtain ⟨X, N, Z₁, f₁, f₂, f₃, es, h⟩ := all 23 le_rfl
  simp only [es, nth, List.getD_cons_zero, List.getD_cons_succ, Int.cast_ofNat] at hz ⊢
  obtain ⟨x, y, p, hZ₁, hX, hN, -⟩ := h (left_ne_zero_of_mul (right_ne_zero_of_mul hz))
  obtain ⟨x', y', p', -, hX', hN'⟩ := (jacN_frameHom_iff hZ).1 ⟨x, y, p, hZ₁, hX, hN⟩
  exact ⟨x', -y', by simpa [sgn] using p'.neg, hz, by rw [hX']; ring, by rw [hN']; ring⟩

def all (t : List Tooth × Tooth) : List Tooth := t.1 ++ [t.2]

/-- Table `tab` holds the combinations of the teeth `t`, times `H`, over `f`. -/
def Holds (t : List Tooth × Tooth) (H : P384.Point) (tab : ℕ → P384.F × P384.F) (f : P384.F) : Prop :=
  ∀ i < 2 ^ t.1.length, Rep.jac ((tableOf t.1 t.2).entry i • H) (tab i).1 (tab i).2 f

private theorem look_jac {t : List Tooth × Tooth} {H : P384.Point} {tab : ℕ → P384.F × P384.F} {f : P384.F}
    (h : Holds t H tab f) (x : ℕ) (s : Bool) (c : ℕ) :
    Rep.jac (sgn (s ^^ c % 2 == 1) • val x (all t) • H) (look tab x s t c).1 (look tab x s t c).2 f :=
  negIf_jac (pick_val x h) _

variable {tab gt : ℕ → ℕ → P384.F × P384.F}

private def teethPMul2 (c : ℕ) : List Tooth :=
  all (partTeeth 0 c) ++ all (partTeeth 1 c) ++ all (partTeeth 2 c) ++ all (partTeeth 3 c)

private def teethGMul2 (c : ℕ) : List Tooth := all (mul2Teeth 0 c) ++ all (mul2Teeth 1 c)

private theorem permPMul2 : (gathered 4 24 teethPMul2 23).Perm (places 384) := by decide +kernel

private theorem permGMul2 : (gathered 4 24 teethGMul2 23).Perm (places 384) := by decide +kernel

/-- STATUS: P-384, IFMA on four lanes, variable time: if the tables of `P` and of `G` are right, the model gives `Z = 0`
or Jacobian coordinates of `[a] G + [b] P`, for all `a, b < n`. -/
theorem coreMul2_correct {P : P384.Point} (hP : P ≠ 0) (hT : ∀ j < 4, Holds (partTeeth j 0) P (tab j) (p * q))
    (hG : ∀ h < 2, Holds (mul2Teeth h 0) P384.G (gt h) 1) {a b : ℕ} (ha : a < P384.n) (hb : b < P384.n) :
    ∃ X Y Z, coreMul2 tab gt p q a b = [X, Y, Z] ∧ (Z ≠ 0 → Rep.jac (a • P384.G + b • P) X Y Z) := by
  obtain ⟨X, Y, Z, e, h⟩ := result_exact (w := 4) rfl
    (C := fun c => (sgn (oddScalar a).2 * val (mulSigns a) (teethGMul2 c)) • P384.G +
      (sgn (oddScalar b).2 * val (mulSigns b) (teethPMul2 c)) • P)
    (S := fun i => (sgn (oddScalar a).2 * val (mulSigns a) (gathered 4 24 teethGMul2 i)) • P384.G +
      (sgn (oddScalar b).2 * val (mulSigns b) (gathered 4 24 teethPMul2 i)) • P)
    (fun hz c hc => by
      have := columns_exact
        (fun c _ j hj => look_jac (t := partTeeth j c) (hT j hj) (mulSigns b) (!(oddScalar b).2) c)
        (fun c _ h hh => jac_one_aff.1 (look_jac (t := mul2Teeth h c) (hG h hh) (mulSigns a) (oddScalar a).2 c)) hz hc
      convert this using 1
      simp only [teethPMul2, teethGMul2, val_append, sgn_xor, sgn_not]
      module) rfl fun i => by simp only [val_gathered, Nat.reduceSub]; module
  refine ⟨X, Y, Z, e, fun hz => ?_⟩
  have := h hz
  simp only [val_perm _ permPMul2,
    val_perm _ permGMul2] at this
  rwa [show (sgn (oddScalar b).2 * val (mulSigns b) (places 384)) • P = b • P from
      odd_signs ((P384.zsmul_eq_zero_iff hP _).2 dvd_rfl) hb.le,
    show (sgn (oddScalar a).2 * val (mulSigns a) (places 384)) • P384.G = a • P384.G from
      odd_signs ((P384.zsmul_eq_zero_iff P384.G_ne_zero _).2 dvd_rfl) ha.le] at this

private def teethPHalf (c : ℕ) : List Tooth := all (halfTeeth 0 c) ++ all (halfTeeth 1 c)

private def teethGHalf (c : ℕ) : List Tooth := all (byteTeeth 0 c) ++ all (byteTeeth 1 c)

private theorem permPHalf : (gathered 8 24 teethPHalf 23).Perm (places 192) := by decide +kernel

private theorem permGHalf : (gathered 8 24 teethGHalf 23).Perm (places 384) := by decide +kernel

/-- STATUS: P-384, IFMA on four lanes, scalars of half the length: if the tables of `P₀, 16 P₀, P₁, 16 P₁` and of `G`
are right, the model gives `Z = 0` or Jacobian coordinates of `±[k₀] P₀ ± [k₁] P₁ + [w] G`, for odd `k₀, k₁ < 2 ^ 192`
and `w ≤ n`. -/
theorem coreHalf_correct {P : ℕ → P384.Point} (hT : ∀ j < 4, Holds (halfTeeth (j % 2) 0) (P (j / 2)) (tab j) (p * q))
    (hG : ∀ h < 2, Holds (byteTeeth h 0) P384.G (gt h) 1) {k : ℕ → ℕ} (hk : ∀ t < 2, k t % 2 = 1 ∧ k t < 2 ^ 192)
    (minus : ℕ → Bool) {w : ℕ} (hw : w ≤ P384.n) :
    ∃ X Y Z, coreHalf tab gt p q k minus w = [X, Y, Z] ∧
      (Z ≠ 0 → Rep.jac (sgn (minus 0) • k 0 • P 0 + sgn (minus 1) • k 1 • P 1 + w • P384.G) X Y Z) := by
  obtain ⟨X, Y, Z, e, h⟩ := result_exact (w := 8) rfl
    (C := fun c => sgn (minus 0) • val ((k 0 + 2 ^ 192) >>> 1) (teethPHalf c) • P 0 +
      sgn (minus 1) • val ((k 1 + 2 ^ 192) >>> 1) (teethPHalf c) • P 1 +
      (sgn (oddScalar w).2 * val (mulSigns w) (teethGHalf c)) • P384.G)
    (S := fun i => sgn (minus 0) • val ((k 0 + 2 ^ 192) >>> 1) (gathered 8 24 teethPHalf i) • P 0 +
      sgn (minus 1) • val ((k 1 + 2 ^ 192) >>> 1) (gathered 8 24 teethPHalf i) • P 1 +
      (sgn (oddScalar w).2 * val (mulSigns w) (gathered 8 24 teethGHalf i)) • P384.G)
    (fun hz c hc => by
      have := columns_exact (fun c _ j hj => look_jac (t := halfTeeth (j % 2) c) (hT j hj)
          ((k (j / 2) + 2 ^ 192) >>> 1) (!minus (j / 2)) c)
        (fun c _ h hh => jac_one_aff.1 (look_jac (t := byteTeeth h c) (hG h hh) (mulSigns w) (oddScalar w).2 c)) hz hc
      convert this using 1
      simp only [teethPHalf, teethGHalf, val_append, sgn_xor, sgn_not, Nat.reduceDiv, Nat.reduceMod]
      module) rfl fun i => by simp only [val_gathered, Nat.reduceSub]; module
  refine ⟨X, Y, Z, e, fun hz => ?_⟩
  have := h hz
  simp only [val_perm _ permPHalf,
    val_perm _ permGHalf] at this
  rwa [short_signs (hk 0 (by omega)), short_signs (hk 1 (by omega)), natCast_zsmul, natCast_zsmul,
    show (sgn (oddScalar w).2 * val (mulSigns w) (places 384)) • P384.G = w • P384.G from
      odd_signs ((P384.zsmul_eq_zero_iff P384.G_ne_zero _).2 dvd_rfl) hw] at this

end NistP.Models.Vartime.P384Ifma256
