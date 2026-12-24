import MoulinUnaided.Proof.Whole.Flat.MarkClaims
import MoulinUnaided.Proof.Whole.Flat.MarkCountTop
import MoulinUnaided.Proof.Whole.Flat.MarkRingTop
import MoulinUnaided.Proof.Whole.Flat.MarkTop
namespace MoulinUnaided.Whole.Real.Mark
theorem claims : Claims := ⟨marked, keys, Moulin.Proof.Mark.dithers_keyed, counted, needed⟩
theorem all : All := ⟨claims, Ring.rings⟩
end MoulinUnaided.Whole.Real.Mark
