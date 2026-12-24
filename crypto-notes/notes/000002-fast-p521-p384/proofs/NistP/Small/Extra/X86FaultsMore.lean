import NistP.Small.Extra.X86.FoundAvx2521secret
import NistP.Small.Extra.X86.FoundAvx2521wide
import NistP.Small.X86.Parts.LeAvx2521
import NistP.Small.Extra.X86.FoundIfma384secret
import NistP.Small.Extra.X86.FoundIfma384wide
import NistP.Small.X86.Parts.LeIfma384
import NistP.Small.Extra.X86.FoundIfma128521secret
import NistP.Small.Extra.X86.FoundIfma128521wide
import NistP.Small.X86.Parts.LeIfma128521
/-! # Controls: as X86Faults, on three more fields, with the units that the theorems use -/
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86

/-- Sound runs, and: another slot is loaded or stored, the programs are others, n is another number. -/
def furtherTrial (f : String) (D : Dump) (le : Nat → Nat → Bool) (secret wide : Done) : List Bool :=
  let edited (i code by' : Nat) : Dump := let l := (D.run i).prog
    { D with extras := D.extras.map fun p => if p == l then p.modify (p.findIdx (· % 256 == code)) (· + 10 * 2 ^ by') else p }
  let publicly (E : Dump) (i : Nat) := settledOk machine (field f) le wide E ([0], i)
  let handing (E : Dump) (i : Nat) := outputOk machine (field f) le wide E ([0], i)
  let secretly (E : Dump) (i : Nat) := caseOk machine (field f) le secret E ([0], i)
  let eightly (E : Dump) := eightOk machine (field f) le secret E ([0], 33)
  [publicly D 50, handing D 38, secretly D 20, eightly D] ++ [publicly (edited 50 2 16) 50, publicly { D with extras := D.extras.reverse } 59, handing (edited 38 3 32) 38,
    secretly (edited 20 3 32) 20, secretly (edited 20 2 16) 20, eightly { D with constants := D.constants.modify 40 (· + 2) }].map (!·)

#control further_avx2521 : (furtherTrial "avx2521" Dumps.avx2521 avx2521_le avx2521_secret_more avx2521_wide_more).all id = true
#control further_ifma384 : (furtherTrial "ifma384" Dumps.ifma384 ifma384_le ifma384_secret_more ifma384_wide_more).all id = true
#control further_ifma128521 : (furtherTrial "ifma128521" Dumps.ifma128521 ifma128521_le ifma128521_secret_more ifma128521_wide_more).all id = true

end NistP.Small.X86
