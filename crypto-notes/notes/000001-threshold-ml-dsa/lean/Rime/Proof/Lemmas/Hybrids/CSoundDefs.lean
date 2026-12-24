import Rime.Proof.Lemmas.Hybrids.CCode
import Rime.Proof.Lemmas.Hybrids.CDefs

open Finset Matrix

namespace Rime.Lemmas.Hybrids.C
open Common.Smoothing (nega rmul)
open Rime.Lemmas.SampleInBall (ball)

noncomputable def toR (s : ℝ) (a : Array ℤ) : Fin 256 → ℝ := fun m =>
  if 1 ≤ m.1 ∧ m.1 ≤ 127 then (a.getD m.1 0 : ℝ) / s
  else if 129 ≤ m.1 then -(a.getD (256 - m.1) 0 : ℝ) / s else 0
noncomputable def unitR (p : CheckP) (g : Array ℤ) (frac : ℕ) : Fin 256 → ℝ := fun m =>
  let u := fun j : ℕ => (g.getD j 0 : ℝ) * p.invNominal / 2 ^ (frac + 32)
  if m.1 = 0 then u 0 else if m.1 ≤ 127 then u m.1 else if 129 ≤ m.1 then -u (256 - m.1) else 0

def LogMgfSound : Prop := ∀ (cut : ℕ → ℤ) (a : Array ℤ) (b : ℤ), (∀ i, 0 ≤ cut i) →
  logMgf cut a = (b, true) →
  avgB 49 (fun c => Real.exp (Q (toR (2 ^ 30) a) (cR c))) ≤ Real.exp ((b + 38024) / 2 ^ 30)

def PassesLine : Prop := ∀ (p : CheckP) (g : Array ℤ) (frac : ℕ), 8 ≤ frac → 0 < p.invNominal →
  (∀ i, 0 ≤ p.cut i) → (∀ l ∈ p.lines, 0 ≤ l.1 ∧ l.1 ≤ 64) → passes p g frac = true →
  ∃ l ∈ p.lines, avgB 49 (fun c => Real.exp (l.1 * Q (unitR p g frac) (cR c))) ≤
    Real.exp (-(l.2 / 2 ^ 30) + 1 / 2 ^ 14)

end Rime.Lemmas.Hybrids.C
