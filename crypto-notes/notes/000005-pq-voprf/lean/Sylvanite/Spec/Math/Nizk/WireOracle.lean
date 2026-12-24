import Sylvanite.Spec.Lemmas.Math.Nizk.WireOracle
/-!
The proof system's typed oracle as a view of the oracle on byte strings.
-/
namespace Sylvanite.Nizk
open Hash Fips202

namespace Wire
variable {St Msg Leaf : Type} (w : Wire St Msg Leaf) {B : ℕ}

variable {w}

variable [Countable St] [Countable Msg] [Countable Leaf]

/-- The bridge from byte strings to the proof system's queries. -/
noncomputable def bridge (hw : w.Inj) (B : ℕ) [NeZero B] :
    Bridge (List Byte) Block (Q St Msg Leaf Digest) (Ans St Msg Leaf Digest (Raw B)) where
  I := Ix B
  Rest := SumR (fun _ => Fin num(17 - digestWords) → Word) fun _ => Unit
  finI q := by cases q <;> infer_instance
  neI q := by cases q <;> infer_instance
  decI q := by cases q <;> infer_instance
  finRest q := by cases q <;> infer_instance
  neRest q := by cases q <;> infer_instance
  enc := w.enc
  enc_inj := hw.enc
  split
    | .inl _ => (Equiv.funUnique Unit Block).trans (Fin.appendEquiv num(digestWords) num(17 - digestWords)).symm
    | .inr _ => (Equiv.curry _ _ _).trans (Equiv.prodPUnit _).symm

end Wire

end Sylvanite.Nizk
