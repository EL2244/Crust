import NistP.Field.Products

/-!
# Splitting by the limb index modulo 3

With `x^9 = c`, the limbs `r, r + 3, r + 6` form an element `A r` of `ℤ[s]/(s^3 - c)`, `s = x^3`, and
`a = A 0 + x A 1 + x^2 A 2`. In a vector unit `A r` is one register, and a carry goes from register to
register. Three-term Karatsuba: Weimerskirch and Paar,
ePrint 2006/224. This tower for `2^521 - 1`, with a product in 54 and a square in 36 word products, is in
Hamburg's code of 2014 (libdecaf, `p521/arch_x86_64_r12`). The square here is a variant of Chung and Hasan, "Asymmetric squaring formulae" (ARITH 2007),
formula SQR2.
-/
namespace NistP.Limbs

section Defs
variable {V P : Type} [Add V] [Sub V] [HMul ℤ V V] [HMul V V P] [Add P] [Sub P] [OfNat P 0] [HMul ℤ P P]

/-- Multiplication by `s` in `ℤ[s]/(s^3 - c)`. -/
def timesS (c : ℤ) (A : ℕ → V) (l : ℕ) : V := if l = 0 then c * A 2 else A (l - 1)

/-- Column `3 l + r` of a product of nine limbs from six products of three limbs by three. -/
def mod3Mul (c : ℤ) (a b : ℕ → V) (r l : ℕ) : P :=
  let M := fun i => wrapMul c 3 (fun t => a (3 * t + i)) (fun t => b (3 * t + i))
  let Q := fun i j => wrapMul c 3 (fun t => a (3 * t + i) + a (3 * t + j))
    (fun t => b (3 * t + i) + b (3 * t + j))
  match r with
  | 0 => M 0 l + timesS c (fun t => Q 1 2 t - M 1 t - M 2 t) l
  | 1 => Q 0 1 l - M 0 l - M 1 l + timesS c (M 2) l
  | _ => Q 0 2 l - M 0 l - M 2 l + M 1 l

/-- Column `3 l + r` of a square of nine limbs from two products and three squares of three limbs. -/
def mod3Sqr (c : ℤ) (a : ℕ → V) (r l : ℕ) : P :=
  let A := fun i t => a (3 * t + i)
  let U := wrapMul c 3 (A 2) fun t => A 2 t + (2 : ℤ) * A 1 t
  let W := wrapMul c 3 (A 0) fun t => A 0 t + (2 : ℤ) * A 1 t
  let S := fun t => A 0 t + A 1 t + A 2 t
  let D := fun t => wrapSqr c 3 (A 0) t - timesS c (wrapSqr c 3 (A 2)) t
  match r with
  | 0 => D l + timesS c U l
  | 1 => W l - D l
  | _ => wrapSqr c 3 S l - U l - W l

/-- The middle step of the tower: a product in `ℤ[w, z]/(w^3 - c, z^2 - w)` by three products of three limbs
by three. `x i l` is the coefficient of `z^i w^l`. -/
def towerMid (c : ℤ) (x y : ℕ → ℕ → V) (i l : ℕ) : P :=
  wrapMul c 3 (y 0) (fun t => x 0 t + x 1 t) l
    + if i = 0 then wrapMul c 3 (fun t => timesS c (y 1) t - y 0 t) (x 1) l
      else wrapMul c 3 (fun t => y 1 t - y 0 t) (x 0) l

/-- Column `r + 3 i + 6 l` of a product of eighteen limbs by the tower `t^3 = z`, `z^2 = w`, `w^3 = c`. -/
def tower18 (c : ℤ) (a b : ℕ → V) (r i l : ℕ) : P :=
  let A := fun r i l => a (r + 3 * i + 6 * l)
  let B := fun r i l => b (r + 3 * i + 6 * l)
  let M := fun r => towerMid c (A r) (B r)
  let D := fun r s => towerMid c (fun i l => A r i l - A s i l) (fun i l => B s i l - B r i l)
  let timesZ := fun (X : ℕ → ℕ → P) => if i = 0 then timesS c (X 1) l else X 0 l
  match r with
  | 0 => M 0 i l + timesZ fun i l => M 1 i l + M 2 i l + D 1 2 i l
  | 1 => M 0 i l + M 1 i l + D 0 1 i l + timesZ (M 2)
  | _ => M 0 i l + M 1 i l + M 2 i l + D 0 2 i l

end Defs

/-- STATUS: Nine limbs split by the index modulo 3: Karatsuba's six block products (54 word products)
give the columns of the product. -/
theorem mod3Mul_eq (c : ℤ) (a b : ℕ → ℤ) {r l : ℕ} (hr : r < 3) (hl : l < 3) :
    mod3Mul c a b r l = wrapMul c 9 a b (3 * l + r) := by
  interval_cases r <;> interval_cases l <;> simp [mod3Mul, timesS, wrapMul, sumTo] <;> ring

/-- STATUS: The columns of the square in 9 + 9 + 6 + 6 + 6 = 36 word products. -/
theorem mod3Sqr_eq (c : ℤ) (a : ℕ → ℤ) {r l : ℕ} (hr : r < 3) (hl : l < 3) :
    mod3Sqr c a r l = wrapMul c 9 a a (3 * l + r) := by
  interval_cases r <;> interval_cases l <;> simp [mod3Sqr, timesS, wrapSqr, wrapMul, sumTo] <;> ring

/-- STATUS: A product in `R[t]/(t^3 - z)` by six products in `R`. -/
theorem karatsuba3_wrap {R : Type*} [CommRing R] {t z : R} (h : t ^ 3 = z) (a₀ a₁ a₂ b₀ b₁ b₂ : R) :
    (a₀ + a₁ * t + a₂ * t ^ 2) * (b₀ + b₁ * t + b₂ * t ^ 2)
      = a₀ * b₀ + z * (a₁ * b₁ + a₂ * b₂ + (a₁ - a₂) * (b₂ - b₁))
        + (a₀ * b₀ + a₁ * b₁ + (a₀ - a₁) * (b₁ - b₀) + z * (a₂ * b₂)) * t
        + (a₀ * b₀ + a₁ * b₁ + a₂ * b₂ + (a₀ - a₂) * (b₂ - b₀)) * t ^ 2 := by
  subst h; ring

/-- STATUS: Eighteen limbs by a tower of a six-product, a three-product and a schoolbook step
(6 · 3 · 9 = 162 products) give the columns of the product in `ℤ[t]/(t^18 - c)`. -/
theorem tower18_eq (c : ℤ) (a b : ℕ → ℤ) {r i l : ℕ} (hr : r < 3) (hi : i < 2) (hl : l < 3) :
    tower18 c a b r i l = wrapMul c 18 a b (r + 3 * i + 6 * l) := by
  interval_cases r <;> interval_cases i <;> interval_cases l <;>
    simp [tower18, towerMid, timesS, wrapMul, sumTo] <;> ring

end NistP.Limbs
