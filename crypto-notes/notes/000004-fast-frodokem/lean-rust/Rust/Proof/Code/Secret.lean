import Rust.Proof.Steps

/-! The functions of secret meet their Verus contracts. -/

set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

@[step] theorem secret.SecretBytes.expose_mut_spec {N : Std.Usize} (self : fastfrodo.secret.SecretBytes N)  :
    fastfrodo.secret.SecretBytes.expose_mut self ⦃ r back =>
      (by8 r.val) = SecretBytes.view self ∧
      (∀ r' : (Aeneas.Std.Array Std.U8 N), (by8 r'.val) = SecretBytes.view (back r')) ⦄ := by
  simp [fastfrodo.secret.SecretBytes.expose_mut, SecretBytes.view]

@[step] theorem secret.SecretBytes.expose_spec {N : Std.Usize} (self : fastfrodo.secret.SecretBytes N)  :
    fastfrodo.secret.SecretBytes.expose self ⦃ r =>
      (by8 r.val) = SecretBytes.view self ⦄ := by
  simp [fastfrodo.secret.SecretBytes.expose, SecretBytes.view]

@[step] theorem secret.SecretBytes.zeroed_spec (N : Std.Usize)  :
    fastfrodo.secret.SecretBytes.zeroed N ⦃ r =>
      Seq.len (SecretBytes.view r) = N.val ∧
      (∀ (i : Int), 0 ≤ i ∧ i < (N.val : Int) → Seq.index (SecretBytes.view r) i = 0#8) ⦄ := by
  simp only [fastfrodo.secret.SecretBytes.zeroed, SecretBytes.view, WP.spec_ok, Aeneas.Std.Array.repeat_val, by8_replicate,
    Seq.len_new, true_and]
  exact fun p hp => Seq.index_new _ _ hp.1 hp.2

@[step] theorem secret.Operation.begin_dit_spec   :
    fastfrodo.secret.Operation.begin_dit  ⦃ r =>
      True ⦄ := by
  unfold fastfrodo.secret.Operation.begin_dit
  step*

end FrodoAsm.Verus.Kem
