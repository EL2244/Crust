import Refine.Glaze.Statement.Parts.Nonce
import Refine.Glaze.Statement.Parts.Steer
import Glaze.Statement.CombTable
import Refine.Glaze.Statement.Parts.Rows
/-! # The key check (section 5 of specs/glaze.md)

The tests K1 and K3, and of_key. Parts/Listed has the program of the check, Statement/Taken has from_dealer, and
Statement/GameShape says what key::shape does. -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical Finset
open Common (Bytes Fq q)
open Fips204 (R Rq real modq ntt intt matrixVectorNTT power2Round pkEncode pkDecode)
open Mldsa (intProduct par used matrixOf vi)
open _root_.Glaze (Checked SelfAdjoint Admissible avg sd)
open Nonce (adjoint wideOf)
namespace KeyCheck

/-- What the check reads of a row: l and k, tau, the bound on the spread in hundredths, b, B^2/2 with 64 bits after the point,
and the variances of the two parts of the draw, as fractions. -/
structure Row where
  (l k : ℕ)
  (tau spread b half : ℤ)
  (v₁ v₂ : ℤ × ℤ)
def rowOf (d : params.Derived) : Row :=
  let less (v : I64 × I64) : ℤ × ℤ := (v.1.val - 16 ^ 2 * v.2.val, v.2.val)
  ⟨(par (setOf d.format)).l, (par (setOf d.format)).k, (par (setOf d.format)).tau, Steering.spreadOf d.format, d.b.val,
    d.half_b2.val, less d.var1, less d.var2⟩

/-! ## The program -/
variable (ρ : Row)

/-- The element with kappa_t = h_t below 128, kappa_128 = 0 and kappa_(256 - t) = -h_t. -/
def selfAdjoint (h : List ℤ) : R := .ofFn fun t => if t.val < 128 then h[t.val]! else if t.val = 128 then 0 else -h[256 - t.val]!
/-- The sum of x_j* x_j over the polynomials from a to b. -/
def part (x : List R) (a b : ℕ) (i : Fin 256) : ℤ := ∑ j ∈ Ico a b, (intProduct (adjoint x[j]!) x[j]!)[i]
def K1 (κ : R) : Prop := |κ[0]| ≤ 29524 ∧ ∀ t : Fin 256, t ≠ 0 → |κ[t]| ≤ 364
def K3 (κ : R) : Prop :=
  let room := ρ.b ^ 2 - ρ.tau * sq κ.toList
  0 ≤ room ∧ ρ.spread ^ 2 * (sq (intProduct κ κ).toList - sq κ.toList ^ 2) ≤ (100 * room) ^ 2
/-- The rest has the l + k polynomials of the row's format, and a scale of at least 1. -/
def Sized (row : params.Row) (d : params.Derived) (rest : key.Rest) : Prop :=
  rest.x.length = (par (setOf row.format)).l + (par (setOf row.format)).k ∧ row.format = d.format ∧ 1 ≤ rest.scale.val

/-! ## Premises -/

/-- The numbers of the row lie in ranges that hold all rows. Each variance of the draw is at least 2^12. -/
def RowIn (d : params.Derived) : Prop := 0 ≤ d.b.val ∧ d.b.val < 2 ^ 16 ∧ |d.half_b2.val| < 2 ^ 100 ∧
  ∀ v ∈ pairs [d.var1, d.var2], 0 < v.2 ∧ (16 ^ 2 + 2 ^ 12) * v.2 ≤ v.1 ∧ v.1 < 2 ^ 50

/-! ## Claims on the code -/

/-- The rest is sized, the row has no number, and the variances and the bound are the row's. -/
def Named (row : params.Row) (d : params.Derived) (rest : key.Rest) (v : Std.Array (I64 × I64) 2#usize) (b : I64 × I64) : Prop :=
  Sized row d rest ∧ row.number.val = 0 ∧ pairs v.val = [(rowOf d).v₁, (rowOf d).v₂] ∧ b = (d.m0, d.b)
/-- **of_key** makes the public part of the key s = (s1, s2): t1 and t0 are Power2Round of t = A s1 + s2, for the matrix of
ExpandA where that ends. -/
def OfKey : Prop := Words64 → ∀ f rho (s : Slice Ints), let P := par (setOf f)
  P.l + P.k ≤ s.length → (∀ x ∈ s.val, Small 49 (ip x)) →
  let A := matrixOf P real used (bytes rho.val)
  let s₁ : Vector R P.l := .ofFn fun j => ip s.val[j.val]!
  let s₂ : Vector R P.k := .ofFn fun r => ip s.val[P.l + r.val]!
  let t := Fips204.add ((matrixVectorNTT A ((modq s₁).map ntt)).map intt) (modq s₂)
  fips.Public.of_key f rho s ⦃ p => p.format = f ∧
    text p.pk = pkEncode P (bytes rho.val) (t.map (·.map fun x => (power2Round x).1)) ∧
    p.t0.val.map ip = (t.map (·.map fun x => (power2Round x).2)).toList ∧ (∀ x ∈ p.t0.val, Small 13 (ip x)) ∧
    ((pkDecode P (text p.pk)).1 = bytes rho.val ∧ p.rho = rho) ∧ ∀ g : session.Group, g.public = p → g.row.format = f →
      (∀ u ∈ g.centre, (setting g).l ≤ u.length ∧ ∀ x ∈ u.val, Small 40 (ip x)) →
      PublicIs g (matrixOf _ real used (bytes rho.val)) ⦄

/-! ## Links to the model -/

/-- The model's reading of a rest x / D and of kappa / S, with B = b / S and the reserve ω. -/
def model (x : List R) (D : ℤ) (κ : R) (S ω : ℝ) : Checked (ρ.l + ρ.k) where
  poly j := Nonce.real x[j.val]! D
  kappa := Nonce.real κ S
  dev j := if j.val < ρ.l then √(ρ.v₁.1 / ρ.v₁.2) else √(ρ.v₂.1 / ρ.v₂.2)
  round := 16
  reserve := ω
  len := ρ.b / S
/-- tau and the spread are at most those of the formats, and the variances are positive. -/
def Row.Plain : Prop := 0 ≤ ρ.tau ∧ ρ.tau ≤ 60 ∧ 0 < ρ.spread ∧ ρ.spread ≤ 5490 ∧ 0 < ρ.v₁.1 ∧ 0 < ρ.v₁.2 ∧ 0 < ρ.v₂.1 ∧ 0 < ρ.v₂.2

/-- **K3 is the model's fourth clause**, exactly, and the element is self-adjoint. -/
def Pads : Prop := ∀ ρ x D h (S ω : ℝ), ρ.Plain → 0 < S → let M := model ρ x D (selfAdjoint h) S ω
  SelfAdjoint M.kappa ∧ (K3 ρ (selfAdjoint h) ↔ ρ.tau * avg M.kappaSq + ρ.spread / 100 * sd M.kappaSq ≤ M.len ^ 2)
/-- **At D0 = 0.0159925, below the 0.016 of the check, the ripple of the comb keeps the model's bound.** -/
def Ripples : Prop := Glaze.ripple Glaze.combTable 0.0159925 ≤ (2 : ℝ) ^ (-40.5 : ℝ)
/-- **The pad exists.** A self-adjoint kappa that passes K1 and K3, as each kappa of the check does, meets the bound of Key.Ok, and for
each admissible challenge u the length of kappa u is at most b. So score::pad gives a value on challenges in {-1, 0, 1}. -/
def Fits : Prop := ∀ ρ h, ρ.Plain → let κ := selfAdjoint h; K1 κ → K3 ρ κ → Small 31 κ ∧
  ∀ u : R, Admissible ρ.tau (ρ.spread / 100) (fun i => (u[i] : ℤ)) → sq (intProduct κ u).toList ≤ ρ.b ^ 2 ∧
    ∀ (a y : Ints) (b : I64), ip a = κ → ip y = u → Small 1 u → b.val = ρ.b → |ρ.b| < 2 ^ 31 →
      score.pad a y b ⦃ r => r.isSome ⦄
/-- The reserve of the specification, omega^2: the larger of 1200^2 and 32 c^2 over the variances, for the c of the format. -/
def reserve (d : params.Derived) : ℝ :=
  let c : ℝ := match d.format with | .MlDsa65 => 1183 | .MlDsa87 => 941
  max (1200 ^ 2 / ((rowOf d).v₂.1 / (rowOf d).v₂.2)) (32 * c ^ 2 / ((rowOf d).v₁.1 / (rowOf d).v₁.2))
/-- **The rows meet these premises**: the ranges, the bound on B^2 at the real scale, and a reserve from 0.128^2 to below 1. -/
def AtRows : Prop := (∀ d, RowIn d → (rowOf d).Plain) ∧ ∀ r d, IsRow r → Derives r d →
  RowIn d ∧ |2 * (d.half_b2.val : ℝ) / 2 ^ 64 - (d.b.val / realScale d) ^ 2| ≤ 1 / 2 ^ 30 ∧ 0 ≤ reserve d ∧ reserve d < 1 ∧
    0.128 ^ 2 ≤ reserve d

def Claim : Prop := OfKey ∧ Pads ∧ Ripples ∧ Fits ∧ AtRows

end KeyCheck
end Refine.Glaze
