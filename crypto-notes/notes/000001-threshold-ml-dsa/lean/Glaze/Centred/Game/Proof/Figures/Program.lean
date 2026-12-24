import Glaze.Proof.CombTableArith
import Pingo.Scores.Proof.Ends
import Glaze.Centred.Game.Statement.Row
-- A copy of `Glaze.Game.Proof.Figures.Program` for lists of rows, files and three widths.
/-! # The program that computes the bounds on the lack and on a wrap -/
namespace Glaze.Game.Qty
open Glaze.Proof.Table Pingo.Scores.Proof

/-- Evaluates a rational and passes it on. -/
def forceQ {α : Type} (q : ℚ) (k : ℚ → α) : α := match q with
  | ⟨n, d, a, b⟩ => forceI n fun _ => forceN d fun _ => k ⟨n, d, a, b⟩
/-- Evaluates a list of numbers and passes it on. -/
def forceL {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | n :: l, k => forceN n fun n => forceL l fun l => k (n :: l)
@[simp] theorem forceQ_eq {α : Type} (q : ℚ) (k : ℚ → α) : forceQ q k = k q := by cases q; simp [forceQ]
@[simp] theorem forceL_eq {α : Type} (l : List ℕ) (k : List ℕ → α) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons n l ih => simp [forceL, ih]
/-- Rounds up on the scale `3³³⁰`. Scales are odd, since the kernel's tables tell large numbers apart by their low bits. -/
def ru (q : ℚ) : ℚ := mkRat ⌈q * 3 ^ 330⌉ (3 ^ 330)
/-- An upper bound on `e^x`, for `x ≤ 4096`. -/
def expUp (x : ℚ) : ℚ := ru (if 0 ≤ x then expHi x else (expLo (-x))⁻¹)

/-- Horner's rule at `a + i b`, on the positive and negative parts of real and imaginary part. -/
def horner (a b : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | [], x, x', y, y' => (x, x', y, y')
  | c :: l, x, x', y, y' => forceN (x * a + y' * b + c) fun u => forceN (x' * a + y * b) fun u' => forceN (x * b + y * a) fun v =>
      forceN (x' * b + y' * a) fun v' => horner a b l u u' v v'
/-- A root that is rounded up. -/
def newton (n : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | f + 1, g => forceN ((g + n / g) / 2) fun g' => newton n f g'
def rootUp (n : ℕ) : ℕ := forceN (newton n 12 (2 ^ (n.log2 / 2 + 1)) + 1) fun r => if n ≤ r * r then r else n
/-- An upper bound on the size of the transform at `(a + i b)/243`, on the scale `3⁴⁰`. -/
def sizeUp (l : List ℕ) (a b : ℕ) : ℕ := match horner a b l 0 0 0 0 with
  | (x, x', y, y') => forceN ((x - x' + (x' - x)) / 3 ^ 2110 + 1) fun x => forceN ((y - y' + (y' - y)) / 3 ^ 2110 + 1) fun y =>
      rootUp (x * x + y * y) + 1
def realUp (l : List ℕ) (a : ℕ) : ℚ := mkRat (sizeUp l a 0) (3 ^ 40)
def realDown (l : List ℕ) (a : ℕ) : ℚ := mkRat (((horner a 0 l 0 0 0 0).1 / 3 ^ 2110 : ℕ) - 1) (3 ^ 40)

/-- The sum over cells of width `4/243`, short of the factor `2/729`: `A` and `step` hold `w^(j²)` and `w^(2j)`. -/
def cellSum (w : ℚ) : List ℚ → ℚ → ℚ → ℚ → ℚ
  | p :: p' :: l, A, step, acc => forceQ (ru (A * step)) fun A' => forceQ (ru (acc + (2 * A * p + A * p' + A' * p + 2 * A' * p'))) fun acc =>
      forceQ (ru (A' * w)) fun A => forceQ (ru (step * w * w)) fun step => cellSum w (p' :: l) A step acc
  | _, _, _, acc => acc

/-- Rational bounds on `ln 2`. -/
def lnLo : ℚ := 0.6931471805599453094
def lnHi : ℚ := 0.69314718055994530943
/-- `b` and `B`, with a rational `l` in the place of `ln 2`. -/
def bAt (ρ : Row) (l : ℚ) : ℤ := ⌊9 ^ 6 * 6 / (ρ.m₀ * l) * ρ.bt / 10000⌋
def lenAt (ρ : Row) (l : ℚ) : ℚ := bAt ρ lnHi * ρ.m₀ / (9 ^ 6 * 6) * l
def topB (ρ : Row) : ℚ := lenAt ρ lnHi
def lowB (ρ : Row) : ℚ := lenAt ρ lnLo
def scaleB (ρ : Row) : ℚ := 4101 / 4096 * topB ρ
def topV (ρ : Row) (h : ℕ) : ℚ := h * (topB ρ ^ 2 + 2⁻¹ ^ 28 + 2⁻¹ ^ 70)
def marginQ (b : ℚ) : ℚ := 0.0036003 + 23.6 * 2.1 / 10 ^ 5 * b
/-- The factor of the blur at `z = t b`. -/
def blurUp (z : ℚ) : ℚ := let a := 23.6 * 1.2534 * z / 2 ^ 14; ru (expUp (a ^ 2 / 2) * (1 + 5.35 * 1.2534 * z / 2 ^ 14 * (0.399 + a)))
/-- The two constants in the size of the transform of the covering measure. -/
def factorUp (b z : ℚ) : ℚ := ru ((1 + 3.38 / 10 ^ 7) * expUp (z / b * marginQ b) * blurUp z)
def rareUp (b z : ℚ) : ℚ := ru (2⁻¹ ^ 169 * expUp (z / b * marginQ b + 23.6 * (1 + 2⁻¹ ^ 16) * z) * blurUp z)
/-- The transform of the covering measure at `t ≤ a/(243 b)`. -/
def coverUp (l : List ℕ) (b : ℚ) (a : ℕ) : ℚ := ru (factorUp b (a / 243) * realUp l a + rareUp b (a / 243))
def lowUp (t : ℚ) : ℚ :=
  forceQ (expUp ((1 - t) * lnLo)) fun r =>
  ru ((combIntegers.map fun n : ℕ => expUp (t * (n * lnHi / (3 * 2 ^ 37)))).sum / 128 * (r / (2 * (1 - r))))
/-- The figure for the lack that the check reaches, on plain and on centred rows. -/
def room (ρ : Row) : ℚ := if ρ.dev₀ = 0 then 0.2735 else 0.24
/-- The check of one row for the numbers `hs` of honest signers, at `z = a/243` and with `E` for the centre of the tilted distribution. -/
def rowWith (ρ : Row) (a : ℕ) (E : ℚ) (l sizes hs : List ℕ) : Bool := forceL l fun l =>
  forceQ (scaleB ρ) fun b => forceQ ((a : ℚ) / 243 / b) fun t =>
  forceQ (ru ((realUp l (a + 60) / E + E * realUp l (a - 60) - 2 * realDown l a) / 1800)) fun bend =>
  forceQ (factorUp b (a / 243)) fun α => forceQ (rareUp b (a / 243)) fun e =>
  forceQ (lowUp t) fun low => forceQ (coverUp l b a) fun m => forceN ⌈243 * b⌉.toNat fun a₁ => forceQ (coverUp l b a₁) fun one => forceQ (coverUp l b 810) fun far =>
  decide (60 ≤ a ∧ a ≤ 870 ∧ 0 < E ∧ 2 < t ∧ t ≤ 100 ∧ a₁ ≤ 870 ∧ 1 ≤ realUp l a₁ ∧ 10 / 3 / b ≤ 100) && hs.all fun h =>
    let n := ρ.T' - h; let η := h * lowB ρ ^ 2 / b ^ 2; let s := 10 / 3 / b; let Λ : ℚ := ρ.level / 1000
    forceQ (cellSum (ru (1 - η * (8 / 59049) + (η * (8 / 59049)) ^ 2 / 2)) (sizes.map fun r => ru ((α * (mkRat r (3 ^ 40) + bend) + e) ^ n)) 1 1 0) fun sum =>
    decide ((1 + 2⁻¹ ^ 150) * (expUp (topV ρ h * (t ^ 2 - t) / 2 + t * (1 / 10 ^ 10 - n * (lowB ρ ^ 2 / 2) - Λ)) * low / t / 3.141592 *
          ((sum * (2 / 729) + m ^ n * expUp (-8 * η) / (4 * η)) / b) +
        2.03 * 2⁻¹ ^ 78 * h * expUp (-Λ - n * (lowB ρ ^ 2 / 2)) * one ^ n +
        2⁻¹ ^ ρ.chain * expUp (t * (Λ + 3.5 - ρ.chain * lnLo + 1 / 10 ^ 10) + topV ρ h * (t ^ 2 + t) / 2 + n * (t * (topB ρ ^ 2 / 2))) *
          m ^ n) ≤ room ρ / 2 ^ 72 ∧
      1.001 * (expUp (-(s * 11.4) + topV ρ h * (s ^ 2 - s) / 2 - n * (s * (lowB ρ ^ 2 / 2))) +
        expUp (-(s * 12) + topV ρ h * (s ^ 2 + s) / 2 + n * (s * (topB ρ ^ 2 / 2)))) * far ^ n ≤ 2⁻¹ ^ 212)

end Glaze.Game.Qty
