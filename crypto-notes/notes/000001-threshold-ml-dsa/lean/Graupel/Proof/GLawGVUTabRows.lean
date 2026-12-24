import Graupel.Proof.GLawGVUTabDefs
import Graupel.Proof.Rejection.NumTabRows

open Finset
namespace Mldsa.LawG.VU
open Mldsa.LawG.Tab (F layout)

def tA (φ : F) : ℤ := (layout 33 rowsA).getD φ 0
def tB (φ : F) : ℤ := (layout 33 rowsB).getD φ 0

lemma lenA : (layout 33 rowsA).length = 769 := by decide +kernel
lemma lenB : (layout 33 rowsB).length = 769 := by decide +kernel
lemma tA_rev : ∀ φ : F, tA φ.rev = -tA φ := by decide +kernel
lemma tB_rev : ∀ φ : F, tB φ.rev = -tB φ := by decide +kernel
lemma tA_abs : ∀ φ : F, |tA φ| ≤ 137 := by decide +kernel
lemma tB_abs : ∀ φ : F, |tB φ| ≤ 202 := by decide +kernel

end Mldsa.LawG.VU
