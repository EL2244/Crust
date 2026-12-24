import MoulinBinary.Bin.MoulinA64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinA64
open Small
open Lang

def keys27 : List Nat := [29941296809342839, 456867738724, 29941283890490476, 116958056249715, 29941284024708709, 29941241092402551, 116958005653092, 116957956304759, 30229342934295907, 7664958759070360946, 7664968714854691443, 7664954390836636531, 116958206980971, 7664968748979479863, 456867080564]
theorem fns27 : keys27.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinA64
