import Rust.Proof.Steps

/-! The functions of support meet their Verus contracts. -/

set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

@[step] theorem support.SecretBuf.zeroed_spec (N : Std.Usize)  :
    fastfrodo.support.SecretBuf.zeroed N ⦃ r =>
      (by8 r.b.val) = Seq.new N.val (fun (i : Int) => 0#8) ⦄ := by
  simp [fastfrodo.support.SecretBuf.zeroed, by8_replicate]

@[step] theorem support.declassify_spec (bytes : Aeneas.Std.Slice Std.U8)  :
    fastfrodo.support.declassify bytes ⦃ _ =>
      True ⦄ := by
  unfold fastfrodo.support.declassify
  step*

@[step] theorem support.wipe_bytes_spec (bytes : Aeneas.Std.Slice Std.U8)  :
    fastfrodo.support.wipe_bytes bytes ⦃ bytes' =>
      Seq.len (by8 bytes'.val) = Seq.len (by8 bytes.val) ∧
      (∀ (p : Int), 0 ≤ p ∧ p < (Seq.len (by8 bytes'.val) : Int) → Seq.index (by8 bytes'.val) p = 0#8) ⦄ := by
  unfold fastfrodo.support.wipe_bytes
  step*
  simp only [*, by8_replicate, Seq.len_new, len_by8, true_and]
  exact fun p h0 hp => Seq.index_new _ _ h0 (by omega)

end FrodoAsm.Verus.Kem
