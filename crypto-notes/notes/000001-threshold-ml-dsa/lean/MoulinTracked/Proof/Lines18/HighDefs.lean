import MoulinTracked.Proof.Lines18.SpecNorm
import MoulinTracked.Proof.Signs.PPaley

open Finset
open scoped Classical

namespace MoulinTracked.Proof.Lines18.High

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs.Names

noncomputable def Kc (c u v : ℝ) : ℝ :=
  (√(1 - c ^ 2))⁻¹ * Real.exp (c / (2 * (1 + c)) * (u + v) ^ 2 / 2 - c / (2 * (1 - c)) * (u - v) ^ 2 / 2)

noncomputable def zl (l : Fin H) (ω : LCoin 97) : ℝ := lines.tl l ω / lines.σt

noncomputable def nT (c : ℝ) (l : Fin H) (T : Finset (Fin 97)) : ℝ :=
  (∑ ω : LCoin 97, ∑ ω' : LCoin 97, Kc c (zl l ω) (zl l ω') * chiT ω.1 T * chiT ω'.1 T) / (2 ^ 99 * 2 ^ 99)

noncomputable def nHat (x : ℝ) (l : Fin H) (T : Finset (Fin 97)) : ℝ :=
  x ^ 4 * nT (165 / 166) l T + ∑ k ∈ range 4, (x ^ k - x ^ 4) * lc lines rho l T k ^ 2

noncomputable def DeltaW (n : Fin H → Finset (Fin 97) → ℝ) (l : Fin H) (ζ : Fin 97 → Bool) : ℝ :=
  ∑ T ∈ (univ : Finset (Finset (Fin 97))).erase ∅, n l T * chiT ζ T

noncomputable def genW (n : Fin H → Finset (Fin 97) → ℝ) (w : ℝ) : ℝ :=
  ∑ S ∈ univ.filter (EvenS lines), w ^ (lns S).card * ∏ l ∈ lns S, n l (S l)

noncomputable def corr (l : Fin H) (ζ : Fin 97 → Bool) : ℝ :=
  (∑ k : Fin 97, if k.val < 4 then 0 else (weight (lineType l) k : ℝ) ^ 2 * sgn ζ k) / 6618

noncomputable def uu (l : Fin H) : ℝ := (∑ k : Fin 97, if k.val < 4 then 0 else (weight (lineType l) k : ℝ) ^ 4) / 6618 ^ 2

def QuadBound (t q : ℝ) : Prop :=
  avg (fun ζ : Point → Bool => Real.exp (t * ∑ l, (corr l (fun k => ζ (point l k)) ^ 2 - uu l))) ≤ Real.exp q

def LineBoundW (Δ : Fin H → (Fin 97 → Bool) → ℝ) (w κ : ℝ) (f : ℕ) (Φ : ℕ → ℝ) : Prop :=
  ∀ l, avg (fun ζ : Fin 97 → Bool => |1 + w * Δ l ζ| ^ f * Real.exp (-(f * κ * (corr l ζ ^ 2 - uu l)))) ≤
    Real.exp (Φ (lineType l))

end MoulinTracked.Proof.Lines18.High
