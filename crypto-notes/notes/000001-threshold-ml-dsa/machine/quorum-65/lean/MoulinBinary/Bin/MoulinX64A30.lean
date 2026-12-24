import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys30 : List Nat := [29941283806605939, 116958056249654, 1962232841934739698539, 456867080564, 116958005653092, 29941292464302132, 116957956304759, 116958073287540, 29941284007934069, 29941296758090869, 116958073940327, 2341385144927743778329071561570917]
theorem fns30 : keys30.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
