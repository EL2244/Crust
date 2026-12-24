import Mathlib.Analysis.SpecialFunctions.Exp
macro "fresh" : tactic => `(tactic| trivial)
macro_rules | `(tactic| infer_instance) => `(tactic| exact 0)
