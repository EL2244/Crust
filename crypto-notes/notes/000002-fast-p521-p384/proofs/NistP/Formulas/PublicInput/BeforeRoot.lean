import NistP.Formulas.PublicInput.Small
import NistP.Formulas.Over

/-!
# `3P`, `5P`, `7P` before the square root

Over the denominator `Z = 2 y` the points `P` and `2P` have numerators that are polynomials in `x`:
`P = (4 x f, 8 f^2)`. Three co-Z additions give `3P`, `5P` and `7P` over `2 y D`, with `D` the product of
three differences. The operand of the square root is then `f (2 D)^2`, and the one power gives both
`y` and `1 / (2 y D)`: no inversion is left. Further numbers that are known from `x` alone can be put into
the operand as well.

Co-Z addition: Meloni, "New point addition formulae for ECC applications" (WAIFI 2007); tables of odd
multiples by it: Longa and Miri (ePrint 2008/051); sum and difference together (conjugate addition): Longa
and Gebotys (ePrint 2008/526), Goundar, Joye and Miyaji (ePrint 2010/309). Root and inverse from one power:
Hamburg (ePrint 2012/309).
-/
namespace NistP.PublicInput

variable {F : Type*} [Field F] {a b : F}

/-- What is computed before the root. -/
structure BeforeRoot (F : Type*) where
  (D₁ D₂ D₃ X₃ Y₃ X₅ Y₅ X₇ Y₇ : F)

/-- The product of the three differences. -/
def BeforeRoot.D (o : BeforeRoot F) : F := o.D₁ * o.D₂ * o.D₃

/-- From `x`, `f = x^3 + a x + b` and `m = 3 x^2 + a`. -/
def beforeRoot (x f m : F) : BeforeRoot F :=
  -- P and 2P over 2 y
  let X₁ := 4 * (x * f); let Y₁ := 8 * f ^ 2
  let X₂ := m ^ 2 - 2 * X₁; let Y₂ := m * (X₁ - X₂) - Y₁
  -- 3P = P + 2P, and 2P over the new denominator
  let D₁ := X₁ - X₂; let s := Y₁ - Y₂; let c := D₁ ^ 2
  let e := X₁ * c; let U := X₂ * c; let V := Y₂ * (e - U)
  let X₃ := s ^ 2 - e - U; let Y₃ := s * (U - X₃) - V
  -- 5P = 3P + 2P, and 2P over the new denominator
  let D₂ := X₃ - U; let s' := Y₃ - V; let c' := D₂ ^ 2
  let e' := X₃ * c'; let U' := U * c'; let V' := V * (e' - U')
  let X₅ := s' ^ 2 - e' - U'; let Y₅ := s' * (U' - X₅) - V'
  -- 7P = 5P + 2P, 3P = 5P - 2P, and 5P over the new denominator
  let D₃ := X₅ - U'; let s'' := Y₅ - V'; let t := Y₅ + V'; let c'' := D₃ ^ 2
  let e'' := X₅ * c''; let U'' := U' * c''; let W := Y₅ * (e'' - U'')
  let X₇ := s'' ^ 2 - e'' - U''
  let X₃' := t ^ 2 - e'' - U''
  { D₁, D₂, D₃
    X₃ := X₃', Y₃ := t * (e'' - X₃') - W
    X₅ := e'', Y₅ := W
    X₇, Y₇ := s'' * (e'' - X₇) - W }

variable [DecidableEq F]

/-- A co-Z addition with its difference and both operands over the new denominator. -/
theorem coz (h2 : (2 : F) ≠ 0) {P Q : Pt a b} {Z X₁ Y₁ X₂ Y₂ : F} (h₁ : Over P Z X₁ (2 * Y₁))
    (h₂ : Over Q Z X₂ (2 * Y₂)) (hZ : Z * (X₁ - X₂) ≠ 0) :
    let e := X₁ * (X₁ - X₂) ^ 2; let U := X₂ * (X₁ - X₂) ^ 2
    let X := (Y₁ - Y₂) ^ 2 - e - U; let X' := (Y₁ + Y₂) ^ 2 - e - U
    Over P (Z * (X₁ - X₂)) e (2 * (Y₁ * (e - U))) ∧
    Over Q (Z * (X₁ - X₂)) U (2 * (Y₂ * (e - U))) ∧
    Over (P + Q) (Z * (X₁ - X₂)) X (2 * ((Y₁ - Y₂) * (U - X) - Y₂ * (e - U))) ∧
    Over (P + Q) (Z * (X₁ - X₂)) X (2 * ((Y₁ - Y₂) * (e - X) - Y₁ * (e - U))) ∧
    Over (P - Q) (Z * (X₁ - X₂)) X' (2 * ((Y₁ + Y₂) * (e - X') - Y₁ * (e - U))) := by
  intro e U X X'
  refine ⟨h₁.lift _ rfl rfl (by simp only [e, U]; ring), h₂.lift _ rfl rfl (by simp only [e, U]; ring),
    (h₁.chord h2 h₂ 1 (X₁ - X₂) (2 * (Y₁ - Y₂)) hZ rfl (by ring) (by ring)
      (by simp only [X, e, U]; ring) (by simp only [e, U]; ring)).1,
    (h₁.chord h2 h₂ 1 (X₁ - X₂) (2 * (Y₁ - Y₂)) hZ rfl (by ring) (by ring)
      (by simp only [X, e, U]; ring) (by simp only [e, U]; ring)).1, ?_⟩
  rw [sub_eq_add_neg P]
  exact (h₁.chord h2 h₂.neg 1 (X₁ - X₂) (2 * (Y₁ + Y₂)) hZ rfl (by ring) (by ring)
      (by simp only [X', e, U]; ring) (by simp only [e, U]; ring)).1

/-- `P` and `2P` over `2 y`. -/
theorem over_two_y (h2 : (2 : F) ≠ 0) {P : Pt a b} {x y : F} (h : IsAff P x y) (hy : 2 * y ≠ 0) :
    let f := rhs a b x; let m := tanNum a x
    let X₁ := 4 * (x * f); let Y₁ := 8 * f ^ 2; let X₂ := m ^ 2 - 2 * X₁
    Over P (2 * y) X₁ (2 * Y₁) ∧ Over (P + P) (2 * y) X₂ (2 * (m * (X₁ - X₂) - Y₁)) := by
  intro f m X₁ Y₁ X₂
  have hf : f = y ^ 2 := h.sq_eq_rhs.symm
  have h1 : Over P 1 x (2 * y) := .of_isAff h (by ring) (by ring)
  refine ⟨h1.lift (2 * y) (by ring) (by simp only [X₁, hf]; ring) (by simp only [Y₁, hf]; ring), ?_⟩
  exact (h1.tangent h2 (L₂ := 2 * m) (by simp only [m, tanNum]; ring) 1 (2 * y) (2 * m) hy (by ring)
    (by ring) (by ring) (by simp only [X₂, X₁, hf]; ring) (by simp only [X₁, Y₁, hf]; ring)).1

/-- STATUS: For `P = (x, y)` with `2 y ≠ 0`: `D ≠ 0` exactly if none of `3P`, `5P`, `7P` is `O`, and then
the numbers made from `x` alone are `3P`, `5P` and `7P` over the denominator `2 y D`. -/
theorem beforeRoot_over (h2 : (2 : F) ≠ 0) {P : Pt a b} {x y : F} (h : IsAff P x y) (hy : 2 * y ≠ 0) :
    let o := beforeRoot x (rhs a b x) (tanNum a x)
    (o.D ≠ 0 ↔ 3 • P ≠ 0 ∧ 5 • P ≠ 0 ∧ 7 • P ≠ 0) ∧
    (o.D ≠ 0 → Over (3 • P) (2 * y * o.D) o.X₃ (2 * o.Y₃) ∧ Over (5 • P) (2 * y * o.D) o.X₅ (2 * o.Y₅) ∧
      Over (7 • P) (2 * y * o.D) o.X₇ (2 * o.Y₇)) := by
  intro o
  have hP := h.ne_zero
  obtain ⟨p1, p2⟩ := over_two_y h2 h hy
  have n1 : o.D₁ ≠ 0 ↔ 3 • P ≠ 0 := by
    refine (Over.sub_ne_zero_iff hy p1 p2).trans ?_
    rw [show P - (P + P) = -P by abel, show P + (P + P) = 3 • P by module]
    simp [hP]
  by_cases d1 : o.D₁ = 0
  · have : 3 • P = 0 := by by_contra h; exact n1.2 h d1
    simp [BeforeRoot.D, d1, this]
  have z1 := mul_ne_zero hy d1
  obtain ⟨-, q2, q3, -, -⟩ := coz h2 p1 p2 z1
  have n2 : o.D₂ ≠ 0 ↔ 5 • P ≠ 0 := by
    refine (Over.sub_ne_zero_iff z1 q3 q2).trans ?_
    rw [show P + (P + P) - (P + P) = P by abel, show P + (P + P) + (P + P) = 5 • P by module]
    simp [hP]
  by_cases d2 : o.D₂ = 0
  · have : 5 • P = 0 := by by_contra h; exact n2.2 h d2
    simp [BeforeRoot.D, d2, this]
  have z2 := mul_ne_zero z1 d2
  obtain ⟨-, r2, r5, -, -⟩ := coz h2 q3 q2 z2
  have n3 : o.D₃ ≠ 0 ↔ 3 • P ≠ 0 ∧ 7 • P ≠ 0 := by
    refine (Over.sub_ne_zero_iff z2 r5 r2).trans ?_
    rw [show P + (P + P) + (P + P) - (P + P) = 3 • P by module,
      show P + (P + P) + (P + P) + (P + P) = 7 • P by module]
  refine ⟨?_, fun hD => ?_⟩
  · rw [BeforeRoot.D, mul_ne_zero_iff, mul_ne_zero_iff, n1, n2, n3]; tauto
  have d3 : o.D₃ ≠ 0 := right_ne_zero_of_mul hD
  obtain ⟨s5, -, -, s7, s3⟩ := coz h2 r5 r2 (mul_ne_zero z2 d3)
  have ez : 2 * y * o.D = 2 * y * o.D₁ * o.D₂ * o.D₃ := by rw [BeforeRoot.D]; ring
  exact ⟨s3.congr (by module) ez rfl rfl, s5.congr (by module) ez rfl rfl,
    s7.congr (by module) ez rfl rfl⟩

omit [DecidableEq F] in
theorem isAff_of_over (h2 : (2 : F) ≠ 0) {P : Pt a b} {Z X Y z : F} (h : Over P Z X (2 * Y))
    (hz : z * Z = 1) : IsAff P (X * z ^ 2) (Y * z ^ 3) := by
  obtain ⟨x, y, h, rfl, e⟩ := h
  have hY : Y = y * Z ^ 3 := mul_left_cancel₀ h2 (by linear_combination e)
  rwa [show x * Z ^ 2 * z ^ 2 = x by linear_combination x * (z * Z + 1) * hz,
    show Y * z ^ 3 = y by rw [hY]; linear_combination y * ((z * Z) ^ 2 + z * Z + 1) * hz]

/-- STATUS: Let `f = x^3 + a x + b ≠ 0`, `k = 2 f D`, `r` any number and `y = k r`. If `y^2 = f`, then
`P = (x, y)` is a point, and `3P`, `5P`, `7P` are the numbers made before the root times `r^2` and `r^3`. -/
theorem beforeRoot_sound (h2 : (2 : F) ≠ 0) {x r : F} (hf : rhs a b x ≠ 0) :
    let o := beforeRoot x (rhs a b x) (tanNum a x)
    let y := rhs a b x * (2 * o.D) * r
    y ^ 2 = rhs a b x → ∃ P : Pt a b, IsAff P x y ∧ IsAff (3 • P) (o.X₃ * r ^ 2) (o.Y₃ * r ^ 3) ∧
      IsAff (5 • P) (o.X₅ * r ^ 2) (o.Y₅ * r ^ 3) ∧ IsAff (7 • P) (o.X₇ * r ^ 2) (o.Y₇ * r ^ 3) := by
  intro o y ht
  have k := inv_of_root_test (y := y) rfl hf ht
  have hD : o.D ≠ 0 := right_ne_zero_of_mul (ne_zero_of_root_test (y := y) rfl hf ht)
  have hy : 2 * y ≠ 0 := mul_ne_zero h2 fun h0 => hf (by rw [← ht, h0]; simp)
  obtain ⟨P, hP⟩ := exists_point (a := a) (b := b) ht hy
  obtain ⟨h3, h5, h7⟩ := (beforeRoot_over h2 hP hy).2 hD
  have hz : r * (2 * y * o.D) = 1 := by linear_combination k
  exact ⟨P, hP, isAff_of_over h2 h3 hz, isAff_of_over h2 h5 hz, isAff_of_over h2 h7 hz⟩

/-- STATUS: On a curve of large prime order over `F_p`, `p ≡ 3 (mod 4)`, with
`r = (f (2D)^2)^((p-3)/4)` the test `y^2 = f` passes exactly if `x` belongs to a point. -/
theorem beforeRoot_complete (C : Curve) (x : C.F) :
    let f := rhs (-3 : C.F) C.b x
    let o := beforeRoot x f (tanNum (-3) x)
    let r := (f * (2 * o.D) ^ 2) ^ ((C.p - 3) / 4)
    (f * (2 * o.D) * r) ^ 2 = f ↔ ∃ (P : C.Point) (y : C.F), IsAff P x y := by
  intro f o r
  have h2 := two_ne_zero C
  have hf := rhs_ne_zero C x
  simp only [r]
  rw [← invRootPow_zmod, root_with_inverse_iff (card_mod_four C.p_mod_four) hf,
    ← exists_point_iff_isSquare h2 hf, and_iff_left_iff_imp]
  rintro ⟨P, y, hP⟩
  have hy : 2 * y ≠ 0 := mul_ne_zero h2 fun h0 => hf (by rw [← hP.sq_eq_rhs, h0]; simp)
  have small (k : ℕ) (h0 : k ≠ 0) (hk : k ≤ 2 ^ 255) : k • P ≠ 0 := by
    have := zsmul_ne_zero_of_small C hP.ne_zero (k := k) (by exact_mod_cast h0) (by simpa using hk)
    rwa [natCast_zsmul] at this
  exact mul_ne_zero h2 ((beforeRoot_over h2 hP hy).1.2
    ⟨small 3 (by norm_num) (by norm_num), small 5 (by norm_num) (by norm_num),
      small 7 (by norm_num) (by norm_num)⟩)

omit [DecidableEq F] in
/-- STATUS: A further product `E` in the root's operand. With `d = 2 D E`, `y = f d r`, `z = r E` and
`w = c (2 D y) r`: if `y^2 = f ≠ 0`, then `z = 1 / (2 y D)` and `w = c / E`; and if a factor of
`E = e E'` is `e = c δ` with `c ≠ 0`, then `w E' = 1 / δ`. -/
theorem root_with_differences {f D E c r d y z w : F} (hd : d = 2 * (D * E)) (hy : y = f * d * r)
    (hz : z = r * E) (hw : w = c * (2 * (D * y) * r)) (hf : f ≠ 0) (ht : y ^ 2 = f) :
    z * (2 * y * D) = 1 ∧ w * E = c ∧
      ∀ e E' δ : F, E = e * E' → e = c * δ → c ≠ 0 → w * E' * δ = 1 := by
  have k := inv_of_root_test hy hf ht
  rw [hd] at k
  have k2 : w * E = c := by rw [hw]; linear_combination c * k
  refine ⟨by rw [hz]; linear_combination k, k2, fun e E' δ hE he hc => ?_⟩
  apply mul_left_cancel₀ hc
  rw [hE, he] at k2
  linear_combination k2

omit [DecidableEq F] in
/-- The differences of `x` of points over two denominators need only the squares of the denominators,
and `(2 y D)^2 = 4 f D^2` is known before the root. -/
theorem cross_difference {P Q : Pt a b} {Z W X N U M x y u v : F} (hP : Over P Z X N)
    (hQ : Over Q W U M) (h₁ : IsAff P x y) (h₂ : IsAff Q u v) :
    X * W ^ 2 - U * Z ^ 2 = (Z * W) ^ 2 * (x - u) := by
  obtain ⟨x', y', h, rfl, -⟩ := hP
  obtain ⟨u', v', h', rfl, -⟩ := hQ
  rw [(h₁.unique h).1, (h₂.unique h').1]; ring

/-! Sanity, on `y^2 = x^3 - 3 x + 1` over `F_23`: `x = 9`, `f = 13`, `m = 10`; `3P`, `5P`, `7P` have the
x-coordinates 16, 18, 20. -/
section
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
example : let o := beforeRoot (9 : ZMod 23) 13 10; let r := (13 * (2 * o.D) ^ 2) ^ ((23 - 3) / 4)
    (13 * (2 * o.D) * r) ^ 2 = 13 ∧ o.X₃ * r ^ 2 = 16 ∧ o.X₅ * r ^ 2 = 18 ∧ o.X₇ * r ^ 2 = 20 := by
  decide +kernel
end

end NistP.PublicInput
