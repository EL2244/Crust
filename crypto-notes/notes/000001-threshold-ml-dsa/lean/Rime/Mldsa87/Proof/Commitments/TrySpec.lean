import Rime.Mldsa87.Proof.Commitments.RowSpec
import Rime.Mldsa87.Proof.Lemmas.TrySpec
/-! # The opening sampler: exact tries at a row

For a gadget whose columns are vectors of constant polynomials, the eight coefficients at one place read the digits at
that place alone. This module writes the rejection sampler on exact tables for such a gadget, cut after k tries, as a
law and not as a program. ServedRow bounds the distance of a sampler that lies within δ of this law. No claim bounds δ
for a program. -/
open Rime.Mldsa87
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Rime.Mldsa87 Rime.Lemmas.OneRound.Lat
open scoped ENNReal
open Common (Vec Fq modq gauss)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF cellLaw)
open Rime.Lemmas.GaussianHints (Flat)
variable {ρ : Mldsa87.Row} {Ω E : Type}

/-- Column a holds the constant g a i in polynomial i. -/
def constant (g : Fin ρ.m → Fin 8 → Fq) (a : Fin ρ.m) : Vec 8 Fq := fun c => if c.modNat = 0 then g a c.divNat else 0
/-- The digits of all columns at one place. -/
abbrev Place (ρ : Mldsa87.Row) := (a : Fin ρ.m) → Fin (2 * (ρ.bases[a] / 2) + 1)
/-- The tables for the cell d, for a law of the first part with its image and a product law of the second part. -/
def tables (g : Fin ρ.m → Fin 8 → Fq) (P₁ : PMF Ω) (img : Ω → Vec 8 Fq) (P₂ : Fin (8 * 256) → PMF E) (val : E → Fq)
    (d : Bound 13) (top : Fin 256 → ℝ) (thin : ℝ) : Tables Ω (Fin 8 → E) (Fin 8 → Fq) (Fin 256) (Place ρ) where
  P₁ := P₁
  img r j i := img r (finProdFinEquiv (i, j))
  P₂ j := piPMF fun i => P₂ (finProdFinEquiv (i, j))
  val e i := val (e i)
  gad _ v i := ∑ a, g a i * (((v a).val : Fq) - (ρ.bases[a] / 2 : ℕ))
  inCell j y := ∀ i, Fin.ofNat _ ((y i).val / 2 ^ 13) = d (finProdFinEquiv (i, j))
  top := top
  thin := thin
/-- The nominal rate of success of one try, which reads the cell, the bounds of the tables and the thinning alone. -/
def tryRate (d : Bound 13) (top : Fin 256 → ℝ) (thin : ℝ) : ℝ := thin * (cellLaw (encode 13) d).toReal / ∏ j, top j
/-- The law of the sampler cut after k exact tries, with the chance φ of failure if a try succeeds at the rate s₀. -/
def cutLaw [Inhabited E] (T : Tables Ω (Fin 8 → E) (Fin 8 → Fq) (Fin 256) (Place ρ)) (s₀ φ : ℝ) (k : ℕ) :
    PMF (Digits ρ × Option (Ω × Vec 8 E)) := (Lat.cut T.once (unif _) s₀ φ k).map fun p =>
  (fun a j => p.1 j a, p.2.map fun r => (r.1, fun c => r.2 c.modNat c.divNat))
/-- The cut law is near the ideal law of an opening, for each law of a nonce whose second part is a product and whose
images are flat, if the tops bound the tables and the rate, φ and k lie in range. -/
def ServedText : Prop := ∀ (ρ : Mldsa87.Row) (Ω E : Type) [Inhabited Ω] [Inhabited E] (g : Fin ρ.m → Fin 8 → Fq) (P₁ : PMF Ω)
  (img : Ω → Vec 8 Fq) (P₂ : Fin (8 * 256) → PMF E) (val : E → Fq) (d : Bound 13) top (thin φ ep : ℝ) (k : ℕ),
  let T := tables g P₁ img P₂ val d top thin
  let P := prodPMF P₁ (piPMF P₂)
  let whole := fun r : Ω × Vec 8 E => img r.1 + fun c => val (r.2 c)
  let s₀ := tryRate d top thin
  T.Bounded → Flat P whole (expo ep) → s₀ ≤ 15 / 16 → (1 - s₀) ^ k ≤ φ → φ ≤ 1 / 2 → 0 ≤ ep → 32 * k * ep ≤ 1 →
  Rime.tv (late P (fun r u => encode 13 (whole r - Mldsa87.mix u (constant g))) φ d) (cutLaw T s₀ φ k) ≤
    ENNReal.ofReal (ep * (1 + 64 * k))
/-- The tables for a core and a free part, at offset 0. -/
def nonceTables (g : Fin ρ.m → Fin 8 → Fq) (A : Mat) (d : Bound 13) (top : Fin 256 → ℝ) (thin : ℝ) :=
  tables g (prodPMF (piPMF fun _ : Fin (7 * 256) => gauss √(32 * ρ.V)) (piPMF fun _ : Fin (7 * 256) => gauss √ρ.vx1))
    (fun r => A.app (modq (r.1 + r.2))) (fun _ => prodPMF (gauss √ρ.V) (gauss √ρ.vx2)) (fun e => (e.1 + e.2 : ℤ)) d top thin
/-- The core and the free part as two stacked vectors. -/
def apart (r : (Vec 7 ℤ × Vec 7 ℤ) × Vec 8 (ℤ × ℤ)) : Pair × Pair :=
  ((r.1.1, fun c => (r.2 c).1), (r.1.2, fun c => (r.2 c).2))
/-- A sampler within δ of a cut on at most kk exact tries lies within 2^-398 (1 + 64 kk) + δ of its law, for kk up to 2^10
and φ up to 1/2, if the tops bound the tables and the rate of a try lies in range. -/
def ServedRow : Prop := ∀ (ρ : Mldsa87.Row) (g : Mat → Fin ρ.m → Fin 8 → Fq) (n : ℕ) (Y Cn M : Type) [Fintype Y] [Fintype Cn]
  [Nonempty Cn] (p : Play ρ n Y Cn M) (kk : ℕ) (δ : ℝ≥0∞), 0 < ρ.V → kk ≤ 2 ^ 10 → p.φ ≤ 1 / 2 →
  (∀ A d, Lat.Good ρ.V A → p.serves d → ∃ top thin k, k ≤ kk ∧ (nonceTables (g A) A d top thin).Bounded ∧
    tryRate d top thin ≤ 15 / 16 ∧ (1 - tryRate d top thin) ^ k ≤ p.φ ∧
    Rime.tv ((cutLaw (nonceTables (g A) A d top thin) (tryRate d top thin) p.φ k).map (Prod.map id (Option.map apart)))
      ((unif Cn).map (p.op A d)) ≤ δ) →
  farOne (fun A => constant (g A)) p ≤ ENNReal.ofReal ((1 + 64 * kk) / 2 ^ 398) + δ
end Rime.Lemmas.OneRound.Tok
