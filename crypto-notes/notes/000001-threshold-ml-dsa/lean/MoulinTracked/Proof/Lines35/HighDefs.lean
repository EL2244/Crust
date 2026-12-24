import MoulinTracked.Proof.Lines35.LibPaley
import MoulinTracked.Proof.Lines35.SpecNorm

open Finset
open scoped Classical

namespace MoulinTracked.Proof.Lines35.High

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

noncomputable def Kc (c u v : ℝ) : ℝ :=
  (√(1 - c ^ 2))⁻¹ * Real.exp (c / (2 * (1 + c)) * (u + v) ^ 2 / 2 - c / (2 * (1 - c)) * (u - v) ^ 2 / 2)

noncomputable def zl (l : Fin H) (ω : LCoin 93) : ℝ := lines.tl l ω / lines.σt

noncomputable def nT (c : ℝ) (l : Fin H) (T : Finset (Fin 93)) : ℝ :=
  (∑ ω : LCoin 93, ∑ ω' : LCoin 93, Kc c (zl l ω) (zl l ω') * chiT ω.1 T * chiT ω'.1 T) / (2 ^ 95 * 2 ^ 95)

noncomputable def nHat (x : ℝ) (l : Fin H) (T : Finset (Fin 93)) : ℝ :=
  x ^ 4 * nT (24 / 25) l T + ∑ k ∈ range 4, (x ^ k - x ^ 4) * lc lines rho l T k ^ 2

noncomputable def DeltaW (n : Fin H → Finset (Fin 93) → ℝ) (l : Fin H) (ζ : Fin 93 → Bool) : ℝ :=
  ∑ T ∈ (univ : Finset (Finset (Fin 93))).erase ∅, n l T * chiT ζ T

noncomputable def genW (n : Fin H → Finset (Fin 93) → ℝ) (w : ℝ) : ℝ :=
  ∑ S ∈ univ.filter (EvenS lines), w ^ (lns S).card * ∏ l ∈ lns S, n l (S l)

noncomputable def corr (l : Fin H) (ζ : Fin 93 → Bool) : ℝ :=
  (∑ k : Fin 93, if k.val < 4 then 0 else (weight (lineType l) k : ℝ) ^ 2 * sgn ζ k) / 5981

noncomputable def uu (l : Fin H) : ℝ := (∑ k : Fin 93, if k.val < 4 then 0 else (weight (lineType l) k : ℝ) ^ 4) / 5981 ^ 2

def QuadBound (t q : ℝ) : Prop :=
  avg (fun ζ : Point → Bool => Real.exp (t * ∑ l, (corr l (fun k => ζ (point l k)) ^ 2 - uu l))) ≤ Real.exp q

def LineBoundW (Δ : Fin H → (Fin 93 → Bool) → ℝ) (w κ : ℝ) (f : ℕ) (Φ : ℕ → ℝ) : Prop :=
  ∀ l, avg (fun ζ : Fin 93 → Bool => |1 + w * Δ l ζ| ^ f * Real.exp (-(f * κ * (corr l ζ ^ 2 - uu l)))) ≤
    Real.exp (Φ (lineType l))

end MoulinTracked.Proof.Lines35.High
