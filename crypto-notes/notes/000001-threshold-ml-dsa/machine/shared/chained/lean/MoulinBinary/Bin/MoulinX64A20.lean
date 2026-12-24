import MoulinBinary.Bin.MoulinX64Data
import MoulinBinary.Src
import MoulinBinary.BinKit
/-! The check of some functions. -/
namespace Threshold.Processor.MoulinX64
open Small
open Lang

def keys20 : List Nat := [29941241092402483, 456866948724, 29941241092402550, 456867930489, 456867738481, 29941283991545654, 1784639538]
theorem fns20 : keys20.all (data.fnOk data.wide srcMoulin) = true := by decide +kernel

end Threshold.Processor.MoulinX64
