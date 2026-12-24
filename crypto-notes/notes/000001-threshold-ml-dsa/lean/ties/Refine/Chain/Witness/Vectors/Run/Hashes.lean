import Refine.Chain.Witness.Vectors.Check
/-! # The hashes, run in the kernel -/
namespace Refine.Chain.Witness.Vectors
open Fips204 Fips204.Witness
open _root_.Consensus (be)
set_option maxRecDepth 100000

theorem hash0 : labelledT "simplex-lists/header" header0 (fun y => decide (y = digest0)) = true := by decide +kernel
theorem hash9 : labelledT "simplex-lists/header" header9 (fun y => decide (y = digest9)) = true := by decide +kernel
theorem hash10 : labelledT "simplex-lists/header" header10 (fun y => decide (y = digest10)) = true := by decide +kernel
theorem hashA : labelledT "simplex-lists/committee" committeeA (fun y => decide (y = part header0 104 48)) = true := by decide +kernel
theorem hashB : labelledT "simplex-lists/committee" committeeB (fun y => decide (y = digestB)) = true := by decide +kernel
theorem hashA' : labelledT "simplex-lists/committee" (bump 100 committeeA) (fun y => decide (y ≠ part header0 104 48)) = true := by
  decide +kernel
theorem hashA'' : labelledT "simplex-lists/committee" (committeeA ++ [0]) (fun y => decide (y ≠ part header0 104 48)) = true := by
  decide +kernel
theorem name0 : labelledT "simplex-lists/identity" (be 8 0) (fun y => decide (y = id0)) = true := by decide +kernel
theorem name1 : labelledT "simplex-lists/identity" (be 8 1) (fun y => decide (y = id1)) = true := by decide +kernel
theorem name2 : labelledT "simplex-lists/identity" (be 8 2) (fun y => decide (y = id2)) = true := by decide +kernel
theorem name3 : labelledT "simplex-lists/identity" (be 8 3) (fun y => decide (y = id3)) = true := by decide +kernel
theorem name4 : labelledT "simplex-lists/identity" (be 8 4) (fun y => decide (y = id4)) = true := by decide +kernel
theorem name5 : labelledT "simplex-lists/identity" (be 8 5) (fun y => decide (y = id5)) = true := by decide +kernel
theorem shakeA : Twin.hash committeeA 32 (fun y => decide (y = sumA)) = true := by decide +kernel
theorem shakeFinal9 : Twin.hash final9 32 (fun y => decide (y = sumFinal9)) = true := by decide +kernel
theorem shakeAttest9 : Twin.hash attest9 32 (fun y => decide (y = sumAttest9)) = true := by decide +kernel

end Refine.Chain.Witness.Vectors
