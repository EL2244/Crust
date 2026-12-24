import Ogive.Proof.Plan.Fit
/-! # The claims on the integers and the rows, from the steps -/
namespace Ogive.Ints

/-- All claims of Statement/Rows that rest on more than one step. -/
structure Claims : Prop where
  (program : Program) (scored : Scored) (grids : Grids) (drawn : Drawn) (fit : Three.RowsFit) (lost : Three.BitsLost) (sampled : Three.Sampled)
  (three : Three.Unforgeable → Three.InNumbers) (pairs : Pairs.Unforgeable → Pairs.InNumbers)
theorem claims_of (pad : PadSize) (noise : NoiseLe) (mix : Mixture) (excess : Excess) (weights : Weights) (heights : Heights) (often : Often)
    (closed : Closed) (outer : Outer) (losses : Pairs.Losses) (a : ToProgram) (b : ToCount) (c : ToScored) (d : ToGrids) (e : ToDrawn)
    (f : ToTabled) (g : ToFigures) (h : ToFit) (i : ToSampled) (j : ToThree) (k : ToPairs) : Claims :=
  have grids := d weights heights
  have drawn := e grids.1 grids.2 often
  have scored := c (a pad) drawn.2 noise (b mix) excess
  have figures := g (f closed outer)
  have fit := h figures fun ρ m => (grids.1 ρ m).1
  ⟨a pad, scored, grids.1, drawn.1, fit.1, fit.2, i scored drawn.1, j figures fit.1 (i scored drawn.1), k losses drawn.1⟩
end Ogive.Ints
