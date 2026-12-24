import CoordinatorProg.LineCodeB
import Lang.LinkDef
/-! The entries of the coordinator of a batch, and the program that is printed. -/
namespace Threshold.JCode
inductive BatchEntry where | l_open | l_note | l_sheet | l_form | l_load | l_list | l_tell | l_step | l_same
def batchEntry : BatchEntry → Lang.Proc
  | .l_open => l_open | .l_note => l_note | .l_sheet => l_sheet | .l_form => l_form | .l_load => l_load
  | .l_list => l_list | .l_tell => l_tell | .l_step => l_step | .l_same => l_same
def batchEntries : List BatchEntry := [.l_open, .l_note, .l_sheet, .l_form, .l_load, .l_list, .l_tell, .l_step, .l_same]
def shippedL : List Lang.Proc := batchEntries.map fun e => (batchEntry e).link
end Threshold.JCode
