import JointTest.Proof.Share.RestsA
import JointTest.Proof.Share.RestsB
import JointTest.Proof.Share.RestsC
import JointTest.Proof.Share.RestsD
import JointTest.Proof.Share.RestsE
import JointTest.Proof.Share.RestsLink
/-! # The remainder in numbers -/
namespace JointTest.Share
open Rest

theorem rests : Rests := fun k hk => by
  obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hk
  have : i < 18 := h
  interval_cases i
  exacts [of_checked kind0, of_checked kind1, of_checked kind2, of_checked kind3, of_checked kind4, of_checked kind5,
    of_checked kind6, of_checked kind7, of_checked kind8, of_checked kind9, of_checked kind10, of_checked kind11,
    of_checked kind12, of_checked kind13, of_checked kind14, of_checked kind15, of_checked kind16, of_checked kind17]

end JointTest.Share
