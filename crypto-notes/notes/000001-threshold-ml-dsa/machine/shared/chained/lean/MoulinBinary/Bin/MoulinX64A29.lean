import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys29 : List Nat := [456867080564, 116958005653092, 29941292464302132, 116957956304759, 116958073287540, 29941284007934069, 116958073940327, 116958090063461, 2341385144927743778329071561570917, 29941283890490476, 116958056249653, 7664952166279246434, 7664968748979479863]
theorem fns29 : keys29.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
