import Ml87.Glaze.Game.Statement.Fixed
import Glaze.Game.Statement.SeriesTables
-- A copy of `Glaze.Game.Statement.Series` at the constants of ML-DSA-87.
/-! # Glaze: the series and the Newton steps of the reference code

`Statement/Fixed` takes five parts of the samplers by their precision. Here they are the integer programs of the reference code (normal.rs and
key.rs) on its tables, copied by hand, and they have this precision (`SeriesSharp`). For the three private draws of a signer one premise is left. The
code finds the starting values of its Newton steps in fixed point, and `Starts` asks 21 bits of them, as the proof does. No claim of this folder shows that
the code meets it, or that the code's key check in integers gives the one in real numbers (`Row.Passes`). `CodePrinted` keeps the premises of `Setting.Specified` and all that `Statement/Whole` and `Statement/Fixed` keep ideal;
`Statement/Closed` makes the remaining choices for each routine that meets the table (`CodeMeets`). The claims hold on the twelve rows of `rows`, and
they say nothing on time. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Finset Classical JointTest
namespace Spec

/-- A series at `t` by Clenshaw's rule, with each product rounded down. -/
def chebyshev (c : List ℤ) (t : ℤ) : ℤ :=
  let b := c.tail.foldr (fun x (b : ℤ × ℤ) => (x + 2 * t * b.1 / 2 ^ 112 - b.2, b.1)) (0, 0)
  c.headD 0 + t * b.1 / 2 ^ 112 - b.2
/-- The series of a table of seven rows at the chance `p/2¹⁹²`: `l = -log₂(p/2¹⁹²)` from the leading zeros and a series, then the row and the place in it. -/
def invert (rows : List (List ℤ)) (p : ℕ) : ℤ :=
  let k := 191 - Nat.log 2 p
  let l := k * 2 ^ 112 + chebyshev logTable ((p * 2 ^ k / 2 ^ 78 : ℕ) - 3 * 2 ^ 112)
  let i := Nat.log 2 k
  chebyshev (rows.getD i []) (2 * l / 2 ^ i - 3 * 2 ^ 112)
/-- A normal value at 80 bits. -/
def normal (x : Word 192) : ℤ := (if x.val < 2 ^ 191 then 1 else -1) * nearestUp (invert normalTail (x.val % 2 ^ 191 + 1)) 32
/-- The level of an end at 192 bits. -/
def level (s : ℕ) : ℕ :=
  if s = 0 then 2 ^ 114 else if s ≤ 31 then s * 2 ^ 187 else if s < 63 then 31 * 2 ^ 187 + (s - 31) * 2 ^ 182 else 2 ^ 192 - 2 ^ 114
/-- The radius at 64 bits, from the lesser tail of its level. -/
def radius (s : ℕ) (u : Word 128) : ℤ :=
  let p := level s + (u.val * (level (s + 1) - level s) + (2 ^ 128 - 1)) / 2 ^ 128
  nearestUp (if s < 16 then invert lowTail p else invert highTail (2 ^ 192 - p)) 48
/-- The threshold below which a word of 64 bits keeps the value `v` at the centre `c`. -/
def keep (c v : ℤ) : ℤ :=
  let f := c - nearestUp c 64 * 2 ^ 64
  chebyshev keepTable ((2 * v * f - nearest (f * f) 64) * 2 ^ 40) / 2 ^ 48

/-- `n - a` for an integer `n`, at 96 bits. -/
def less (n : ℤ) (a : Fin 256 → ℤ) (t : Fin 256) : ℤ := (if t = 0 then n * 2 ^ 96 else 0) - a t
/-- Two of Newton's steps toward `a⁻¹`, and two toward `b^(-1/2)`. -/
def inverted (a start : Fin 256 → ℤ) : Fin 256 → ℤ := (fun x => wide x (less 2 (wide a x)))^[2] start
def rooted (b start : Fin 256 → ℤ) : Fin 256 → ℤ := (fun r t => wide r (less 3 (wide b (wide r r))) t / 2)^[2] start
/-- `κ⁻¹/D` and `φ/D` at 96 bits, where `reciprocal` and `root` give the starting values. The long constant is `2¹²⁶ ln 2`, `load` is `Γ`, `b` is
`1 - Γ κ⁻²` and `s` is `1 + √b`. -/
def shape (ρ : Row) (reciprocal root : (Fin 256 → ℤ) → Fin 256 → ℤ) (x : Pair) (κ : Fin 128 → ℤ) : (Fin 256 → ℤ) × (Fin 256 → ℤ) :=
  let load (t : Fin 256) := ∑ b : Bool, ((∑ p ∈ univ.filter fun p : Fin 15 => decide (7 ≤ p.val) = b,
    polyMul (conjugate (poly (flat x) p)) (poly (flat x) p) t) * ((variance ρ b).2 * 2 ^ 96)).tdiv ((variance ρ b).1 * ρ.D ^ 2)
  let k (t : Fin 256) := nearest (selfAdjoint κ t * 2 ^ 40 * (58966440806378323534486035691038621100 * ρ.m₀ / (9 ^ 6 * 6))) 70
  let inverse := inverted k (reciprocal k); let square := wide inverse inverse
  let b := less 1 (wide load square); let s := less 1 (-wide b (rooted b (root b)))
  let scaled (a : Fin 256 → ℤ) (t : Fin 256) := if ρ.D = 1 then a t else nearest (a t * (2 ^ 96 / ρ.D)) 96
  (scaled inverse, scaled (wide square (inverted s (reciprocal s))))
end Spec

/-- On an element whose values at the roots lie near `[2⁻¹¹, 2.5]`, the starting values have 21 bits. -/
def Starts (reciprocal root : (Fin 256 → ℤ) → Fin 256 → ℤ) : Prop := ∀ a : Fin 256 → ℤ,
  let v (a : Fin 256 → ℤ) := value fun t => a t / 2 ^ 96
  (∀ j, 2⁻¹ ^ 11 ≤ (v a j).re ∧ (v a j).re ≤ 2.5 ∧ |(v a j).im| ≤ 2⁻¹ ^ 60) →
    ∀ j, ‖(v a j).re * v (reciprocal a) j - 1‖ ≤ 2⁻¹ ^ 21 ∧ ‖√(v a j).re * v (root a) j - 1‖ ≤ 2⁻¹ ^ 21
/-- The series of the reference code. -/
def Series.printed (ρ : Row) (reciprocal root : (Fin 256 → ℤ) → Fin 256 → ℤ) : Series :=
  ⟨Spec.normal, Spec.radius, Spec.keep, fun x κ => (Spec.shape ρ reciprocal root x κ).1, fun x κ => (Spec.shape ρ reciprocal root x κ).2⟩
/-- The programs of the code at the row of each size. -/
def Dealer.code {ρ : Row} (Δ : Dealer ρ) (reciprocal root : (Fin 256 → ℤ) → Fin 256 → ℤ) : Routine Δ .spec :=
  Δ.programs fun t => .printed (Δ.row t) reciprocal root
/-- **The parts**: normal values, radii, the threshold that keeps a value, and the elements of the key. -/
def NormalSeries : Prop := ∀ x : Word 192, x.Kept → |Spec.normal x / 2 ^ 80 - normalAt x| ≤ 2⁻¹ ^ 78
def RadiusSeries : Prop := ∀ s < 63, ∀ u, |Spec.radius s u / 2 ^ 64 - radiusAt s u| ≤ 2⁻¹ ^ 64
def KeepSeries : Prop := ∀ c : ℤ, JointTest.Keeps (c / 2 ^ 64) fun v => Spec.keep c v / 2 ^ 64
def NewtonSteps : Prop := ∀ ρ ∈ rows, ∀ reciprocal root, Starts reciprocal root → ∀ x κ, ρ.Passes x κ → ∀ j,
  let K := ρ.checked x κ; let k := (value K.kappa j).re; let y := Spec.shape ρ reciprocal root x κ
  ‖k * value (fun t => ρ.D * y.1 t / 2 ^ 96) j - 1‖ ≤ 2⁻¹ ^ 77 ∧
  ‖(k ^ 2 * (1 + √(1 - K.load j / k ^ 2)) : ℝ) * value (fun t => ρ.D * y.2 t / 2 ^ 96) j - 1‖ ≤ 2⁻¹ ^ 65
/-- **The series and the Newton steps of the code are sharp.** -/
def SeriesSharp : Prop := ∀ ρ ∈ rows, ∀ reciprocal root, Starts reciprocal root → (Series.printed ρ reciprocal root).Sharp ρ
/-- **The programs with these series meet the table.** -/
def CodeMeets : Prop := ∀ ρ ∈ rows, ∀ reciprocal root, Starts reciprocal root →
  (programs ρ (.printed ρ reciprocal root)).Meets (2 ^ (-44.4 : ℝ))
/-- **The bound in print for the programs of the code**, with the rotation of the specification. -/
def CodePrinted : Prop := ∀ ρ (Δ : Dealer ρ) rules heavy reciprocal root C, Starts reciprocal root →
  let Γ : Setting := ⟨ρ, .spec, Δ, rules, heavy⟩; let P := Δ.code reciprocal root
  P.InPrint (Γ := Γ) C 204 1.072 0.53 ∧ (honest (Γ := Γ) C ≤ 9 → P.InPrint (Γ := Γ) C 205 1.022 0.46)
/-- **Some starting values serve**: the roundings of the exact ones. -/
def StartsExist : Prop := ∃ reciprocal root, Starts reciprocal root
/-- **The table of the rounding is the one that the nonce reads.** -/
def MassesPrinted : Prop := ∀ v : ℤ, |v| ≤ 224 → tableMass v = Spec.massTable.getD v.natAbs 0

end Glaze.Game
