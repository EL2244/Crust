import Sylvanite.Spec.Lemmas.Code.ApiLenCode
import Sylvanite.Gen.Scheme
/-! What scheme.rs does: names, lengths, and calls of api.rs. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Scheme
open Api

def ascii (s : String) : List ℕ := s.toList.map Char.toNat

def nameOf (code : ℕ) : List ℕ := ascii (["", "", "P192T", "V192", "V192T", "B192"].getD code "")

def Known (code : ℕ) : Prop := 2 ≤ code ∧ code ≤ 5

def upper (b : U8) : ℕ := if 97 ≤ b.val ∧ b.val ≤ 122 then b.val - 32 else b.val

structure Naming : Prop where
  known : ∀ code, scheme.known code ⦃ b => b = true ↔ Known code.val ⦄
  label : ∀ code : U8, Known code.val → scheme.name code ⦃ v => v.val.map (·.val) = nameOf code.val ⦄
  codeOf : ∀ text : Slice U8, scheme.code_of text ⦃ r => ∀ code : U8,
    r = some code ↔ Known code.val ∧ text.val.map upper = nameOf code.val ⦄
  unknown : ∀ code : U8, ¬ Known code.val → scheme.shape code = .ok none
  /-- The lengths of `Api.Lengths`. -/
  shape : ∀ code : U8, Known code.val → ∃ s, suites.suite code = .ok (some s) ∧
    scheme.shape code ⦃ r => ∃ h, r = some h ∧
      h.outputs = s.n_main ∧ (h.tagged ↔ s.tau.val = 2) ∧ (h.verifiable ↔ s.mode ≠ params.MODE_PLAIN) ∧
      h.parameters = s.pd ∧ h.key_ref.val = num(digestBytes + 1) ∧ h.max_public_key.val = (sizesN s).maxPk ∧
      h.min_request.val = (sizesN s).minReq ∧ h.max_request.val = (sizesN s).maxReq ∧
      h.response.val = (sizesN s).resp ⦄

abbrev plain := scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator
abbrev plainE := scheme.Plain.Insts.Sylvanite_coreSchemeErasePublicKeySessionServerEvaluator

/-- `Plain` is api.rs, with references and coins as strings. -/
structure Plain : Prop where
  validate : ∀ c pk (ref : Slice U8) (r : Ref), r.val = ref.val →
    plain.validate c pk ref = api.PublicKey.validate c pk r
  fromShort : ∀ c b (ref : Slice U8) (r : Ref), r.val = ref.val →
    plain.from_short c b ref = api.PublicKey.from_short c b r
  badRef : ∀ c b (ref : Slice U8), ref.length ≠ num(digestBytes + 1) →
    plain.validate c b ref = bad .InvalidKey ∧ plain.from_short c b ref = bad .InvalidKey
  shorten : plain.shorten = api.PublicKey.shorten
  coins : (∀ k, plain.blind_coins k = .ok num(digestBytes)#usize) ∧ ∀ c, plain.generate_coins c = .ok num(digestBytes)#usize
  blind : ∀ k xs info (coins : Slice U8) (rnd : DigestArr), rnd.val = coins.val →
    plain.blind k xs info coins = api.PublicKey.blind k xs info rnd
  generate : ∀ c (coins : Slice U8) (seed : DigestArr), seed.val = coins.val →
    plain.generate c coins = api.Server.generate c seed
  badCoins : ∀ k xs info c (coins : Slice U8), coins.length ≠ num(digestBytes) →
    plain.blind k xs info coins = bad .Rng ∧ plain.generate c coins = bad .Rng
  finalize : plain.finalize = api.PublicKey.finalize
  load : plain.load = api.Server.load
  secretRef : ∀ k r, api.Server.key_ref k = .ok r → plain.secret_ref k ⦃ v => v.val = r.val ⦄
  secretBytes : plain.secret_bytes = api.Server.to_bytes
  evaluationKey : plain.evaluation_key = api.Server.evaluation_key
  blindEvaluate : plain.blind_evaluate = api.Server.blind_evaluate
  evaluator : plain.evaluator = api.Evaluator.load
  evalRef : ∀ k r, api.Evaluator.key_ref k = .ok r → plain.eval_ref k ⦃ v => v.val = r.val ⦄
  evaluate : plain.evaluate = api.Evaluator.evaluate
  verify : plain.verify = api.Evaluator.verify
  erase : plainE.erase_state = api.Session.erase ∧ plainE.erase_secret = api.Server.erase ∧
    plainE.erase_eval = api.Evaluator.erase

open scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator scheme.Plain.Insts.Sylvanite_coreSchemeErasePublicKeySessionServerEvaluator in
/-- The fields of the instances are the methods of the impl blocks. -/
def PlainMethods : Prop :=
  plain = ⟨validate, shorten, from_short, blind_coins, scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.blind, finalize, generate_coins, generate, load, secret_ref, secret_bytes, evaluation_key, blind_evaluate, evaluator, eval_ref, evaluate, verify⟩ ∧
    plainE = ⟨plain, erase_state, erase_secret, erase_eval⟩

end Sylvanite.Impl.Scheme
