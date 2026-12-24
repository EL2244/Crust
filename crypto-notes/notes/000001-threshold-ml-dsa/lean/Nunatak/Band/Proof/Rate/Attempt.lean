import Nunatak.Band.Proof.Rate.Flat
import Nunatak.Band.Proof.Online.Step
/-! # An attempt passes

An attempt shows its verdict before its last opening, and an outcome shows `ψ` exactly when its verdict is a pass. What an
attempt shows before its last opening lies within `gapAt` of the simulated view, and for a short key `gapAt ≤ lossOf A`,
since `fine A ≥ 0`. So the chance of a pass is at most `lossOf A` below that of the simulated view, which `flatPasses`
bounds below. -/
noncomputable section
namespace Nunatak.Band
open Classical Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (law_map pr_eq_law Short)
open scoped BigOperators ENNReal

/-- The chance that an attempt passes is the chance that what it shows before its last opening has a pass. -/
theorem attempt_pr_event (H : Bytes → Out) (A : Mat) (s : Pair) (n : Named) (mu : Bytes) :
    Env.closed.Pr ((·.2 ≠ none) <$> attempt (fixedHash H) A s n mu) =
      ((law ((·.1.1) <$> attempt (fixedHash H) A s n mu)).toOuterMeasure {e | e.pass = true}).toReal := by
  have l : Env.closed.Pr ((·.2 ≠ none) <$> attempt (fixedHash H) A s n mu) =
      (mean (law (attempt (fixedHash H) A s n mu)) fun r => ind (r.2 ≠ none)).toReal := by
    rw [pr_eq_law, law_map, ← mean_ind_true, mean_map]
  have r : ((law ((·.1.1) <$> attempt (fixedHash H) A s n mu)).toOuterMeasure {e | e.pass = true}).toReal =
      (mean (law (attempt (fixedHash H) A s n mu)) fun r => ind (r.1.1.pass = true)).toReal := by
    rw [law_map, ← mean_ind, mean_map]
  rw [l, r]
  congr 1
  refine Chain.mean_attempt_congr H A s n mu fun o σ ho => ?_
  obtain ⟨e, _ | z⟩ := o
  · have : e.pass = false := by simpa [Chain.Tied] using ho
    simp [this]
  · have : e.pass = true := by simpa [Chain.Tied] using ho
    simp [this]

/-- The chance that a simulated view passes is the chance that what it shows before its last opening has a pass. -/
theorem flat_pr_event (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (n : Named) (mu : Bytes) :
    Env.closed.Pr ((·.2 ≠ none) <$> flat (fixedHash H) A t n mu) =
      ((law ((·.1) <$> flat (fixedHash H) A t n mu)).toOuterMeasure {e | e.pass = true}).toReal := by
  have l : Env.closed.Pr ((·.2 ≠ none) <$> flat (fixedHash H) A t n mu) =
      (mean (law (flat (fixedHash H) A t n mu)) fun r => ind (r.2 ≠ none)).toReal := by
    rw [pr_eq_law, law_map, ← mean_ind_true, mean_map]
  have r : ((law ((·.1) <$> flat (fixedHash H) A t n mu)).toOuterMeasure {e | e.pass = true}).toReal =
      (mean (law (flat (fixedHash H) A t n mu)) fun r => ind (r.1.pass = true)).toReal := by
    rw [law_map, ← mean_ind, mean_map]
  rw [l, r]
  congr 1
  refine Chain.mean_flat_congr H A n mu t fun o ho => ?_
  obtain ⟨e, _ | z⟩ := o
  · have : e.pass = false := by simpa [Chain.Tied] using ho
    simp [this]
  · have : e.pass = true := by simpa [Chain.Tied] using ho
    simp [this]

/-- **An attempt passes** with chance at least a tenth of the calm share less `lossOf A`, for a short key. -/
theorem attemptPasses : AttemptPasses := by
  intro H A s n mu h1 h2
  have hs : Short s := ⟨h1, h2⟩
  have hf := flatPasses H A (image A s) n mu
  have hgap := Chain.gapAt_le H A s n mu hs
  have hfine : 0 ≤ fine A := Common.Regularity.Main.meanFine.1 A
  have hloss : gapAt A H s n mu ≤ lossOf A := by unfold lossOf; linarith
  have hev := event_le_add_statDist (law ((·.1) <$> flat (fixedHash H) A (image A s) n mu))
    (law ((·.1.1) <$> attempt (fixedHash H) A s n mu)) {e | e.pass = true}
  rw [statDist_comm] at hev
  have hg : gapAt A H s n mu = statDist (law ((·.1.1) <$> attempt (fixedHash H) A s n mu))
      (law ((·.1) <$> flat (fixedHash H) A (image A s) n mu)) := rfl
  rw [flat_pr_event] at hf
  rw [attempt_pr_event]
  linarith

end Nunatak.Band
