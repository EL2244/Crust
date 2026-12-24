import Rust.Proof.Math.Sponge
import Rust.Proof.Views

/-! The lemmas of the Verus module frodo::product. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_filled (r : Nat) (before after : Seq u8) (done_ end_ : Int) (start now : Seq u64) (stream : Seq u8)
    (h1 : r = 136 ∨ r = 168)
    (h2 : 0 ≤ done_ ∧ done_ ≤ end_ ∧ end_ ≤ (Seq.len before : Int))
    (h3 : mod ((Seq.len before : Int) - done_) (r : Int) = 0)
    (h4 : stream = squeezed start r (asNat (end_ - done_)))
    (h5 : after = Seq.add (Seq.add (Seq.take before done_) stream) (Seq.skip before end_))
    (h6 : end_ = (Seq.len before : Int) ∨ end_ = done_ ∧ now = start) :
    mod ((Seq.len before : Int) - end_) (r : Int) = 0 ∧
    Seq.add (Seq.take after end_) (squeezed now r (asNat ((Seq.len before : Int) - end_))) = Seq.add (Seq.take before done_) (squeezed start r (asNat ((Seq.len before : Int) - done_))) := by
  have h7 := lemma_squeezed_len start r (asNat (end_ - done_))
  have h8 := lemma_squeezed_len now r (asNat ((Seq.len before : Int) - end_))
  have h9 : (0 : Int) % 136 = 0 ∧ (0 : Int) % 168 = 0 := by omega
  have h10 : Seq.add (Seq.take after end_) (squeezed now r (asNat ((Seq.len before : Int) - end_))) = Seq.add (Seq.take before done_) (squeezed start r (asNat ((Seq.len before : Int) - done_))) := by (apply Seq.ext <;> grind [vd])
  refine ⟨?_, ?_⟩
  · grind
  · assumption

end FrodoAsm.Verus.Kem
