import TCB.Left
import Spec.KemApi
import Spec.DsaApi
import Spec.Sha3Api
/-! # The parts of the arguments on which what a function leaves in its local objects may depend -/
namespace PQ

/-- The encapsulation key, its hash in a decapsulation key, and the ciphertext in decapsulation. -/
def MlKem.remaining (k : Nat) : List (String × Open) :=
  let ek (j : Nat) : Part := { j, lo := 384 * k, hi := some (768 * k + 64) }
  [("keygen", { after := [{ j := 0 }] }), ("encaps", { before := [{ j := 2 }] }), ("decaps", { before := [{ j := 1 }, ek 2] }),
   ("prepare_ek", { before := [{ j := 1 }] }), ("prepare_dk", { before := [ek 1] }), ("keygen_prepared", { after := [{ j := 0 }] }),
   ("encaps_prepared", {}), ("decaps_prepared", { before := [{ j := 1 }] })]

/-- The public key, ρ and tr in a private key, tr in a prepared key, the message and the context; in verification all buffers. -/
def MlDsa.remaining : List (String × Open) :=
  let ρ : Part := { j := 1, hi := some 32 }
  let tr : Part := { j := 1, lo := 64, hi := some 128 }
  let all : Open := { before := (List.range 6).map ({ j := · }) }
  [("keygen", { after := [{ j := 0 }] }), ("sign", { before := [ρ, tr, { j := 2 }, { j := 4 }] }), ("sign_mu", { before := [ρ, tr] }),
   ("verify", all), ("verify_mu", all), ("prepare_sk", { before := [ρ] }), ("keygen_prepared", { after := [{ j := 0 }] }),
   ("sign_prepared", { before := [tr, { j := 2 }, { j := 4 }] }), ("sign_prepared_mu", {}), ("prepare_pk", { before := [{ j := 1 }] }),
   ("verify_prepared", all), ("verify_prepared_mu", all)]

open Standards.Fips203 in
/-- By the name of the function; for SHA-3 the number of the target and the first 12 bytes of the counters. -/
def remaining (target f : String) : Open :=
  let named (scheme : String) (l : List (String × Open)) := l.map fun e => (scheme ++ "_" ++ e.1 ++ "_" ++ target, e.2)
  (((named "fastpq_mlkem512" (MlKem.remaining ML_KEM_512.k) ++ named "fastpq_mlkem768" (MlKem.remaining ML_KEM_768.k) ++
    named "fastpq_mlkem1024" (MlKem.remaining ML_KEM_1024.k) ++ named "fastpq_mldsa" [("mu", { before := [{ j := 1 }, { j := 3 }, { j := 5 }] })] ++
    named "fastpq_mldsa44" MlDsa.remaining ++ named "fastpq_mldsa65" MlDsa.remaining ++ named "fastpq_mldsa87" MlDsa.remaining ++
    named "fastpq_sha3" (["absorb", "squeeze"].map (·, { before := [{ j := 0, lo := 200, hi := some 216 }] })))).lookup f).getD {}

/-- Bytes 64 to 127 of a prepared private key are tr. -/
def MlDsa.Keys.HoldsTr (K : MlDsa.Keys) : Prop :=
  ∀ [Perm] P sk i, K.Signer P sk i → (K.signer P).head? = some (32, 128) ∧ i[0]!.drop 32 = MlDsa.part sk 64 64

/-- The claim about what the 63 functions of an assembly target leave in their local objects. -/
def Build.Tidy (B : Build) (target : String) : Prop :=
  (∃ K, B.Cleared (fun _ => MlKem.api K target) (remaining target)) ∧ (∃ K, K.HoldsTr ∧ B.Cleared (fun _ => MlDsa.api K target) (remaining target)) ∧
    ∃ Is, Sha3.Proper Is ∧ B.Cleared (fun _ => Sha3.api Is target) (remaining target)

end PQ
