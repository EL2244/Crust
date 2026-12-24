import Graupel.Proof.RowsField
import Graupel.Trace.Proof.Sums
import Graupel.Trace.Statement.Last
/-! # The meaning of the numbers, and the digests of the lists and numbers -/
namespace Graupel.Trace.Last
open Graupel.Proof.Rows hiding Name Near
open Graupel.Proof.Noise hiding Const
set_option maxRecDepth 100000

theorem refused_bit : ∀ g i : Fin 32, (refused g).testBit i = !window (128 * i) g := by decide +kernel
theorem meant : Meant := by
  refine ⟨?_, fun G ws o i h => ?_, fun k g i => ?_, fun v g => ?_⟩
  · simp only [smax, ex, etot, s2max, one, prf, Name.err, bounds, List.map]; norm_num
  · rw [show o = _ from h]; push_cast; norm_num
  · rw [fails, refused_bit g ⟨i % 32, Nat.mod_lt _ (by norm_num)⟩]; simp
  · rw [starts, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, Fin.le_def, rangeOf]
    show g.val ≤ 32 * (v.val / 769 ^ 3) / 769 ↔ _
    omega
theorem digests : Digests := ⟨Copy.sums (by decide +kernel), Copy.sums (by decide +kernel)⟩
end Graupel.Trace.Last
