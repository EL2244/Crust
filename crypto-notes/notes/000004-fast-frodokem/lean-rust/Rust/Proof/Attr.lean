import Lean

/-- The spec functions that Verus unfolds unasked. -/
register_simp_attr vdef

/-- The lemmas of vstd on sequences and integers. -/
register_simp_attr vseq

/-- `vdef` for `grind`. -/
register_grind_attr vd

/-- The recursive spec functions, for `grind`. -/
register_grind_attr vr
