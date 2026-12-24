import Refine.Rime.Witness.Real.Calls
/-! # A run of the crate rime on the true hashes -/
/-- One run of the translated code on the true hashes ends in a signature that FIPS 204's Verify accepts. -/
theorem Rime.Tie.realRun : RimeReal.Signs := RimeReal.signs
