import Rust.Solution
import Rust.Witness.Keys

/-! # The hypotheses of the claims hold together, without a hypothesis -/

open Aeneas Aeneas.Std fastfrodo FrodoRust

namespace FrodoAsm.Verus.Kem.Witness

@[reducible] noncomputable def zero : Unspecified where
  index _ _ := default
  subrange _ _ _ := []
  div_zero _ := 0
  mod_zero _ := 0
  asNat _ := 0
  asU _ _ := 0
  choose p := Classical.epsilon (p · = true)
  choose_spec p c h := Classical.epsilon_spec (p := (p · = true)) ⟨c, h⟩

theorem closed : ∃ (_ : Unspecified) (_ : Outside), Contracts ∧ (∃ k s, Standard.Private k s) ∧ (∃ k, Standard.Public k) ∧
    (∃ k s, Ephemeral.Private k s) ∧ ∃ k, Ephemeral.Public k :=
  letI := zero
  let ⟨⟨k, _, _, a⟩, _, p, _, b⟩ := standard_keys Solution.Standard.GENERATE Solution.Standard.EXPOSE_BYTES
    Solution.Standard.FROM_BYTES Solution.Standard.ENCAPSULATION_KEY frodo.FRODO_640_AES
  let ⟨⟨l, _, _, c⟩, _, q, _, d⟩ := ephemeral_keys Solution.Ephemeral.GENERATE Solution.Ephemeral.EXPOSE_BYTES
    Solution.Ephemeral.FROM_BYTES Solution.Ephemeral.ENCAPSULATION_KEY_BYTES Solution.Ephemeral.PUBLIC_FROM_BYTES
    frodo.ephemeral.EFRODO_640_AES
  ⟨zero, steady true 1#u8, contracts .., ⟨k, _, a⟩, ⟨p, b⟩, ⟨l, _, c⟩, q, d⟩

end FrodoAsm.Verus.Kem.Witness
