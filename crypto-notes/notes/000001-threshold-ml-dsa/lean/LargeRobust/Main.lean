import LargeRobust.Statement
import LargeRobust.Proof.Whole
import LargeRobust.Proof.Wire.Join
import LargeRobust.Proof.Wire.Board
import LargeRobust.Proof.Wire.Ends

/-! # Robust Frazil for large groups: the theorems -/
namespace LargeRobust.Main

theorem oneBurn : OneBurn := LargeRobust.oneBurn
theorem noRelease : NoRelease := LargeRobust.noRelease
theorem trueBurn : TrueBurn := LargeRobust.trueBurn
theorem onlyPasses : OnlyPasses := LargeRobust.onlyPasses
theorem testsShown : TestsShown := LargeRobust.testsShown
theorem unforgeable : Unforgeable := LargeRobust.unforgeable
theorem toLattices : ToLattices := LargeRobust.toLattices
theorem translates : Wire.Translates := Wire.translates_of Wire.stepBoard Wire.stepEnds
theorem onMessages : Wire.OnMessages := Wire.onMessages_of translates
theorem gate : Gate := LargeRobust.gate
theorem complaint : Complaint := LargeRobust.complaint
theorem locked : Locked := LargeRobust.locked
theorem decodes : Decodes := LargeRobust.decodes
theorem candidates : Candidates := LargeRobust.candidates
theorem figures : Figures := LargeRobust.figures

end LargeRobust.Main
