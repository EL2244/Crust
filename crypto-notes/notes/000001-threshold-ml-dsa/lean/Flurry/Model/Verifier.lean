import Flurry.Model.Party
/-! # Flurry's verifier

A verifier holds the member list and its hash. Once for each key it tests a certificate: the head of the key, T of its
makers and their vouches. After that it checks each signature as a stock ML-DSA-65 signature under the key. The check of
a signature under an identity key is the argument verify (key, formatted message, signature). -/
noncomputable section
namespace Flurry.Model
open Common Classical
open Nilas (Committee Terms formatted)

/-- What a certificate that passes tells the verifier: the list's hash, the makers, the public key and the terms. -/
structure Certified where (h : Dig) (D : List ℕ) (pk : Bytes) (terms : Terms)

variable (verify : Bytes → Bytes → Bytes → Code Bool) (L : Committee Bytes)

/-- For each party in turn, whether its signature verifies on the statement v, under its listed identity key and the
context of vouches. -/
def vouchesPass (v : Bytes) (who : List ℕ) (σs : List Bytes) : Code (List Bool) :=
  (who.zip σs).mapM fun x => verify ((L.key x.1).getD []) (formatted vouchContext v) x.2

/-- **Check.** The makers are T or more rising parties, the terms fit, the rest of the certificate (none if its length
is wrong) holds T rising makers, and each of their vouches verifies on the list's hash and the head. -/
def check (h : Dig) (head : Head) (rest : Option (List ℕ × List Bytes)) : Code (Except Abort Certified) :=
  if ¬ Quorum L head.D then pure (.error .set)
  else if ¬ Fit L head.terms then pure (.error .terms)
  else match rest with
  | none => pure (.error .malformed)
  | some (who, σs) =>
    if ¬ (who.length = L.t ∧ σs.length = L.t) then pure (.error .malformed)
    else if ¬ (Quorum L who ∧ ∀ j ∈ who, j ∈ head.D) then pure (.error .set)
    else do
      let passed ← vouchesPass verify L (head.statement h) who σs
      pure (if false ∈ passed then .error .vouch else .ok ⟨h, head.D, head.pk, head.terms⟩)

end Flurry.Model
