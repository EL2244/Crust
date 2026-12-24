import Lean

/-!
# The simp set of the aarch64 proofs

It is declared here because an attribute cannot be used in the file that declares it.
-/

/-- The lemmas that turn the arguments of a call into one equation for each register. -/
register_simp_attr arm_sim
