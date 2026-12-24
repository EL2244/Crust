import Rust.Spec.Keys

/-!
# The claims on the Rust code, without proof

`f x ⦃ r => P r ⦄` says that the call returns, without a panic or an overflow, a value `r` with `P r`.
`(f x).run n ⦃ r m => P r m ⦄` says the same of a call after `n` reads of the random source, which
returns after `m` reads. The translated code of a function that is called without `run` does not read the source.
-/

open Aeneas Aeneas.Std fastfrodo fastfrodo.frodo FrodoAsm.Verus FrodoAsm.Verus.Kem

namespace FrodoRust.Challenge

namespace Standard
open Kem.Standard

/-- C6a. -/
def GENERATE : Prop := ∀ [Unspecified] [Outside] [Contracts] alg n,
  let p := params (paramSet alg)
  (DecapsulationKey.generate alg).run n ⦃ r m => m = n + 1 ∧
    OkIff (accepted (draw n)) (fun key =>
    key.alg = alg ∧ skOf key.key = (keygen p (Seq.take (draw n).bytes (seed_len p))).2) r ⦄

/-- C6b. -/
def FROM_BYTES : Prop := ∀ [Unspecified] [Outside] [Contracts] alg bytes,
  DecapsulationKey.from_bytes alg bytes ⦃ r => OkIff (is_loadable (params (paramSet alg)) (by8 bytes.val))
    (fun key => key.alg = alg ∧ skOf key.key = by8 bytes.val) r ⦄

/-- C6c. -/
def FROM_SEED : Prop := ∀ [Unspecified] [Outside] [Contracts] alg bytes,
  let p := params (paramSet alg)
  DecapsulationKey.from_seed alg bytes ⦃ r => OkIff (is_seed_form p (by8 bytes.val)) (fun key =>
    key.alg = alg ∧ skOf key.key = (keygen p (Seq.take (by8 bytes.val) (seed_len p))).2) r ⦄

/-- C6d. -/
def EXPOSE_BYTES : Prop := ∀ [Unspecified] key seed, Private key seed →
  key.expose_bytes ⦃ r => by8 r.val = skOf key.key ∧ is_loadable (params (paramSet key.alg)) (by8 r.val) ⦄

/-- C6d. -/
def EXPOSE_SEED : Prop := ∀ [Unspecified] key seed, Private key seed →
  let p := params (paramSet key.alg)
  key.expose_seed ⦃ r => r.map (by8 ·.val) = seed.map (seed_form p) ∧
    ∀ s ∈ seed, is_seed_form p (seed_form p s) ∧ Seq.take (seed_form p s) (seed_len p) = s ⦄

/-- C6d. -/
def ENCAPSULATION_KEY : Prop := ∀ [Unspecified] key seed, Private key seed →
  let p := params (paramSet key.alg)
  key.encapsulation_key ⦃ r => r.alg = key.alg ∧ pkOf r.key = (sk_parts p (skOf key.key)).2.1 ∧
    ∀ s ∈ seed, keygen p s = (pkOf r.key, skOf key.key) ⦄

/-- C6d. -/
def PUBLIC_FROM_BYTES : Prop := ∀ [Unspecified] [Outside] [Contracts] alg bytes,
  EncapsulationKey.from_bytes alg bytes ⦃ r => OkIff (bytes.val.length = pk_len (params (paramSet alg)))
    (fun key => key.alg = alg ∧ pkOf key.key = by8 bytes.val) r ⦄

/-- C6d. -/
def PUBLIC_BYTES : Prop := ∀ [Unspecified] key, Public key →
  key.bytes ⦃ r => by8 r.val = pkOf key.key ∧ r.val.length = pk_len (params (paramSet key.alg)) ⦄

/-- C6d. -/
def PUBLIC_CLONE : Prop := ∀ [Unspecified] key, Public key →
  EncapsulationKey.Insts.CoreCloneClone.clone key ⦃ r => r.alg = key.alg ∧ pkOf r.key = pkOf key.key ⦄

/-- C7. -/
def ENCAPSULATE : Prop := ∀ [Unspecified] [Outside] [Contracts] key n, Public key →
  let p := params (paramSet key.alg)
  key.encapsulate.run n ⦃ r m => m = n + 1 ∧ OkIff (accepted (draw n)) (fun (ct, ss) =>
    (by8 ct.val, by8 (held ss)) = encaps_with_coins (paramSet key.alg) (pkOf key.key) (draw n).bytes ∧
    ct.val.length = ct_len p ∧ (held ss).length = p.len_sec / 8) r ⦄

/-- C7. The closure is called on the secret alone, and only after an accepted draw. -/
def ENCAPSULATE_WITH : Prop := ∀ [Unspecified] [Outside] [Contracts] key n, Public key →
  ∀ {R F : Type} (call : core.ops.function.FnOnce F (Aeneas.Std.Slice U8) R) (kdf : F) (post : R → Prop),
  let p := params (paramSet key.alg)
  let e := encaps_with_coins (paramSet key.alg) (pkOf key.key) (draw n).bytes
  (accepted (draw n) → ∀ k, by8 k.val = e.2 → k.val.length = p.len_sec / 8 → call.call_once kdf k ⦃ post ⦄) →
  (key.encapsulate_with call kdf).run n ⦃ r m => m = n + 1 ∧ OkIff (accepted (draw n))
    (fun (ct, out) => by8 ct.val = e.1 ∧ ct.val.length = ct_len p ∧ post out) r ⦄

/-- C8. -/
def DECAPSULATE : Prop := ∀ [Unspecified] [Outside] [Contracts] key seed c, Private key seed →
  let p := params (paramSet key.alg)
  key.decapsulate c ⦃ r => OkIff (c.val.length = ct_len p)
    (fun ss => by8 (held ss) = decaps p (by8 c.val) (skOf key.key) ∧ (held ss).length = p.len_sec / 8) r ⦄

/-- C8. -/
def DECAPSULATE_WITH : Prop := ∀ [Unspecified] [Outside] [Contracts] key seed c, Private key seed →
  ∀ {R F : Type} (call : core.ops.function.FnOnce F (Aeneas.Std.Slice U8) R) (kdf : F) (post : R → Prop),
  let p := params (paramSet key.alg)
  (c.val.length = ct_len p → ∀ k, by8 k.val = decaps p (by8 c.val) (skOf key.key) →
    k.val.length = p.len_sec / 8 → call.call_once kdf k ⦃ post ⦄) →
  key.decapsulate_with call c kdf ⦃ r => OkIff (c.val.length = ct_len p) post r ⦄

/-- The six names denote their sets. -/
def SETS : Prop :=
  [FRODO_640_AES, FRODO_640_SHAKE, FRODO_976_AES,
    FRODO_976_SHAKE, FRODO_1344_AES, FRODO_1344_SHAKE].map paramSet =
  [⟨.N640, .Aes, false⟩, ⟨.N640, .Shake, false⟩, ⟨.N976, .Aes, false⟩, ⟨.N976, .Shake, false⟩,
    ⟨.N1344, .Aes, false⟩, ⟨.N1344, .Shake, false⟩]

/-- A key reports its algorithm. -/
def ALGORITHM : Prop :=
  (∀ key : DecapsulationKey, key.algorithm ⦃ r => r = key.alg ⦄) ∧ ∀ key : EncapsulationKey, key.algorithm ⦃ r => r = key.alg ⦄

/-- The lengths that an algorithm reports. -/
def LENGTHS : Prop := ∀ [Unspecified] (alg : Algorithm),
  let p := params (paramSet alg)
  alg.decapsulation_key_len ⦃ r => r.val = sk_len p ⦄ ∧ alg.encapsulation_key_len ⦃ r => r.val = pk_len p ⦄ ∧
  alg.ciphertext_len ⦃ r => r.val = ct_len p ⦄ ∧ alg.shared_secret_len ⦃ r => r.val = p.len_sec / 8 ⦄ ∧
  alg.seed_form_len ⦃ r => r.val = seed_len p + p.len_sec / 8 ⦄

end Standard

namespace Ephemeral
open Kem.Ephemeral

/-- C6a. -/
def GENERATE : Prop := ∀ [Unspecified] [Outside] [Contracts] alg n,
  let p := params (paramSet alg)
  (ephemeral.DecapsulationKey.generate alg).run n ⦃ r m => m = n + 1 ∧
    OkIff (accepted (draw n)) (fun key =>
    key.alg = alg ∧ skOf key.key = (keygen p (Seq.take (draw n).bytes (seed_len p))).2) r ⦄

/-- C6b. -/
def FROM_BYTES : Prop := ∀ [Unspecified] [Outside] [Contracts] alg bytes,
  ephemeral.DecapsulationKey.from_bytes alg bytes ⦃ r => OkIff (is_loadable (params (paramSet alg)) (by8 bytes.val))
    (fun key => key.alg = alg ∧ skOf key.key = by8 bytes.val) r ⦄

/-- C6d. -/
def EXPOSE_BYTES : Prop := ∀ [Unspecified] key seed, Private key seed →
  key.expose_bytes ⦃ r => by8 r.val = skOf key.key ∧ is_loadable (params (paramSet key.alg)) (by8 r.val) ⦄

/-- C6d. -/
def ENCAPSULATION_KEY_BYTES : Prop := ∀ [Unspecified] key seed, Private key seed →
  let p := params (paramSet key.alg)
  key.encapsulation_key_bytes ⦃ r => by8 r.val = (sk_parts p (skOf key.key)).2.1 ∧ r.val.length = pk_len p ∧
    ∀ s ∈ seed, keygen p s = (by8 r.val, skOf key.key) ⦄

/-- C6d. -/
def PUBLIC_FROM_BYTES : Prop := ∀ [Unspecified] [Outside] [Contracts] alg bytes,
  ephemeral.EncapsulationKey.from_bytes alg bytes ⦃ r => OkIff (bytes.val.length = pk_len (params (paramSet alg)))
    (fun key => key.alg = alg ∧ pkOf key.key = by8 bytes.val) r ⦄

/-- C7. -/
def ENCAPSULATE : Prop := ∀ [Unspecified] [Outside] [Contracts] key n, Public key →
  let p := params (paramSet key.alg)
  key.encapsulate.run n ⦃ r m => m = n + 1 ∧ OkIff (accepted (draw n)) (fun (ct, ss) =>
    (by8 ct.val, by8 (held ss)) = encaps_with_coins (paramSet key.alg) (pkOf key.key) (draw n).bytes ∧
    ct.val.length = ct_len p ∧ (held ss).length = p.len_sec / 8) r ⦄

/-- C7. The closure is called on the secret alone, and only after an accepted draw. -/
def ENCAPSULATE_WITH : Prop := ∀ [Unspecified] [Outside] [Contracts] key n, Public key →
  ∀ {R F : Type} (call : core.ops.function.FnOnce F (Aeneas.Std.Slice U8) R) (kdf : F) (post : R → Prop),
  let p := params (paramSet key.alg)
  let e := encaps_with_coins (paramSet key.alg) (pkOf key.key) (draw n).bytes
  (accepted (draw n) → ∀ k, by8 k.val = e.2 → k.val.length = p.len_sec / 8 → call.call_once kdf k ⦃ post ⦄) →
  (key.encapsulate_with call kdf).run n ⦃ r m => m = n + 1 ∧ OkIff (accepted (draw n))
    (fun (ct, out) => by8 ct.val = e.1 ∧ ct.val.length = ct_len p ∧ post out) r ⦄

/-- C8. -/
def DECAPSULATE : Prop := ∀ [Unspecified] [Outside] [Contracts] key seed c, Private key seed →
  let p := params (paramSet key.alg)
  key.decapsulate c ⦃ r => OkIff (c.val.length = ct_len p)
    (fun ss => by8 (held ss) = decaps p (by8 c.val) (skOf key.key) ∧ (held ss).length = p.len_sec / 8) r ⦄

/-- C8. -/
def DECAPSULATE_WITH : Prop := ∀ [Unspecified] [Outside] [Contracts] key seed c, Private key seed →
  ∀ {R F : Type} (call : core.ops.function.FnOnce F (Aeneas.Std.Slice U8) R) (kdf : F) (post : R → Prop),
  let p := params (paramSet key.alg)
  (c.val.length = ct_len p → ∀ k, by8 k.val = decaps p (by8 c.val) (skOf key.key) →
    k.val.length = p.len_sec / 8 → call.call_once kdf k ⦃ post ⦄) →
  key.decapsulate_with call c kdf ⦃ r => OkIff (c.val.length = ct_len p) post r ⦄

/-- The six names denote their sets. -/
def SETS : Prop :=
  [ephemeral.EFRODO_640_AES, ephemeral.EFRODO_640_SHAKE, ephemeral.EFRODO_976_AES,
    ephemeral.EFRODO_976_SHAKE, ephemeral.EFRODO_1344_AES, ephemeral.EFRODO_1344_SHAKE].map paramSet =
  [⟨.N640, .Aes, true⟩, ⟨.N640, .Shake, true⟩, ⟨.N976, .Aes, true⟩, ⟨.N976, .Shake, true⟩,
    ⟨.N1344, .Aes, true⟩, ⟨.N1344, .Shake, true⟩]

/-- A key reports its algorithm. -/
def ALGORITHM : Prop :=
  (∀ key : ephemeral.DecapsulationKey, key.algorithm ⦃ r => r = key.alg ⦄) ∧
  ∀ key : ephemeral.EncapsulationKey, key.algorithm ⦃ r => r = key.alg ⦄

/-- The lengths that an algorithm reports. -/
def LENGTHS : Prop := ∀ [Unspecified] (alg : ephemeral.Algorithm),
  let p := params (paramSet alg)
  alg.decapsulation_key_len ⦃ r => r.val = sk_len p ⦄ ∧ alg.encapsulation_key_len ⦃ r => r.val = pk_len p ⦄ ∧
  alg.ciphertext_len ⦃ r => r.val = ct_len p ⦄ ∧ alg.shared_secret_len ⦃ r => r.val = p.len_sec / 8 ⦄

end Ephemeral

/-- A ciphertext, its copy and a shared secret give out the bytes that the claims above speak of. -/
def OUTPUTS : Prop :=
  (∀ ct : Ciphertext, Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref ct ⦃ r => r.val = ct.val ⦄) ∧
  (∀ ct : Ciphertext, Ciphertext.Insts.CoreCloneClone.clone ct ⦃ r => r.val = ct.val ⦄) ∧
  ∀ ss : SharedSecret, SharedSecret.expose ss ⦃ r => r.val = held ss ⦄

/-- C9. -/
def CORRECT : Prop := ∀ [Unspecified], lemma_correct_for_seed

/-- The converse of C9. -/
def FAILS_OUTSIDE_MARGIN : Prop := ∀ [Unspecified], lemma_fails_outside_margin

/-- C10. -/
def ACCEPTS_ONLY_ENCAPSULATIONS : Prop := ∀ [Unspecified], lemma_accepts_only_encapsulations

end FrodoRust.Challenge
