import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys28 : List Nat := [116958073287540, 116958090063461, 29941283890490476, 29941296809342839, 456867738724, 29941284024708709, 29941241092402551, 116958072761957, 116958005653092, 116957956304759, 30229342934295907, 7664968714854691443, 7664954390836636531, 29941228088945006, 116958206980971]
theorem fns28 : keys28.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
