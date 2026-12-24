import RimeCapped.Proof.Any.Joint.Cross
import RimeCapped.Levers.Statement.Any.Bound
/-! # The joint process, read one step at a time -/
noncomputable section
namespace RimeCapped.Levers.Any
open Classical Finset Function Common Levers.Row
open RimeCapped.Any (Planned)
open scoped ENNReal
/-! ## Lemma 2, read step by step -/
variable {G : Sharing} (e : ℝ) (N : ℕ → Place → ℝ) (A : Mat) (h : ℕ) (t : Vec 6 Fq) (u : Centre)
/-- One draw of the first part of the joint process for h + 1 nonces, and its law given that it is kept and has the index k. -/
def first (G : Sharing) : PMF (Option Pair) := (G.ρ.summed (h + 1)).coarse (e / (h + 1)) (N (h + 1)) A t u
def drawn (k : G.ρ.Index) : PMF Pair := given (sure (first e N A h t u G)) fun z => (index (Common.image A z - t) : G.ρ.Index) = k
/-- The law of the summed response, for the indices K and the sum r of the refinements. -/
def summedLaw (K : Fin (h + 1) → G.ρ.Index) (I : G.ρ.Places) (r : Vec 6 ℤ) : PMF Pair :=
  onCoset (ρ := G.ρ.summed (h + 1)) (e / (h + 1)) A u I (t + ∑ l, point (K l) + modq r)
structure Reads (G : Sharing) (k : ℝ) (k' : ℝ≥0∞) : Prop where
  stop : ∀ h < most G, ∀ t u, tries (first e N A h t u G) 4096 none ≤ .ofReal (1 / 2 ^ 300)
  coarse : ∀ h < most G, ∀ t u, Within k ((fun z => (index (Common.image A z - t) : G.ρ.Index)) <$> sure (first e N A h t u G)) (unif _)
  planned : ∀ h < most G, ∀ t u (K : Fin (h + 1) → G.ρ.Index) I, Planned k'
    ((drawn e N A h (t + ∑ l : Fin h, point (K l.succ)) u (K 0)).bind fun z => (z, ·) <$> joint (h + 1) e u K z I)
    (fun l => idealFiner (K l) I) (summedLaw e A h t u K I)
end RimeCapped.Levers.Any
