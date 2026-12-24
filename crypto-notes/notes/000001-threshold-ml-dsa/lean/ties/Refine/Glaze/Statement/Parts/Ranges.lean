import Refine.Glaze.Statement.Calls
/-! # Rounding, and the ranges in which the samplers pass values on -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives read intProduct par)

/-- x / 2^s, rounded to the nearest, with halves away from zero. -/
def rounded (x : ℤ) (s : ℕ) : ℤ := x.sign * ((|x| + 2 ^ (s - 1)) / 2 ^ s)
/-- x / 2^s, rounded to the nearest, with halves up. -/
def roundedUp (x : ℤ) (s : ℕ) : ℤ := (x + 2 ^ (s - 1)) / 2 ^ s
/-- Long division of hi 2^128 + lo by d in words of 128 bits, one bit of lo at a time from the top. It is the quotient if
hi < d. -/
def longDiv (hi lo d : ℕ) : ℕ :=
  ((List.range 128).reverse.foldl (fun (r, x) i => let r := 2 * r + lo / 2 ^ i % 2
    if d ≤ r then ((r - d) % 2 ^ 128, (2 * x + 1) % 2 ^ 128) else (r, 2 * x % 2 ^ 128)) (hi, 0)).2
/-- The squared length. -/
def sq (x : List ℤ) : ℤ := (x.map (· ^ 2)).sum

/-- The ranges hold on every stream, also where a draw of chance under 2^-200 leaves its precision. -/
def ranges : Ranges where
  fixed x := x.direction.length = 257 ∧ sq x.direction ≤ 2 ^ 168 ∧ x.a.length = 257 ∧ (∀ v ∈ x.a, |v| < 2 ^ 31) ∧ x.j < 32 ∧ x.j' < 32
  rotation r := r.vectors.length = 257 ∧ r.squares = r.vectors.map sq ∧ r.signs.length = 257 ∧ (∀ s ∈ r.signs, s = 1 ∨ s = -1) ∧
    r.tag.length < 2 ^ 10 ∧ ∀ t : ℕ, t < 257 → (r.vectors[t]!).length = 257 - t ∧ (257 - t : ℤ) * 2 ^ 54 ≤ sq r.vectors[t]! ∧
      sq r.vectors[t]! < 2 ^ 74
  latent x := x.g.length = 257 ∧ 0 ≤ x.rho ∧ x.rho < 2 ^ 70 ∧ sq x.g ≤ 2 ^ 182
  theta θ := |θ| < 2 ^ 100

end Refine.Glaze
