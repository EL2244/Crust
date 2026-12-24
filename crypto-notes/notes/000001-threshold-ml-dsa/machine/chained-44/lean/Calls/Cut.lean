import Calls.AskAll
import Calls.Types
import Model.Smooth.Cond5
import Model.PF.Smooth
import Model.PF.Ko
import Model.PF.FilterB
namespace Vecs
open Skel Skel.Dist Skel.Prog E2E Classical
open Sig.Assemble Sig.Encode

theorem bytes_cut (y : Y) : bytesOf (cut48 y) = (bytesOf y).take 48 := by
  apply List.ext_getElem
  · rw [List.length_take, PF.bytesOf_length, PF.bytesOf_length]; rfl
  · intro n h1 h2
    simp only [bytesOf, List.getElem_take, List.getElem_map, List.getElem_finRange, cut48]
    rfl

end Vecs
