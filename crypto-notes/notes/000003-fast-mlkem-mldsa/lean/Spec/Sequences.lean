import TCB.Public
import Spec.KemApi
import Spec.DsaApi
import Spec.Sha3Api
import Spec.Real
/-! # The initialization functions of SHA-3, and sequences of calls of the public functions -/
namespace PQ
open NistP.Edge Api Spec

variable (A : Arch) (B : Below) (cpu : Nat)

namespace Sha3

def initNames : List String := ["fastpq_sha3_224_init", "fastpq_sha3_256_init", "fastpq_sha3_384_init", "fastpq_sha3_512_init",
  "fastpq_shake128_init", "fastpq_shake256_init"]

/-- A new object, and `cpu` between its state and its counters. -/
def starting (k : Nat × Nat) : Meaning where
  sig := { a64 := false, params := [.word true, .buffer 256 64 [] [(0, 200), (204, 220), (200, 204)] [(220, 256)] false] }
  pre i := Keccak.little i[0]! < 2 ^ 32
  post i o := o = fresh k ++ [i[0]!.take 4]

/-- Initialization, two calls of `absorb` and one of `squeeze` give the first `n` bytes of the function on the two strings joined. -/
def Hashes (init : Program) : Prop :=
  ∀ e ∈ initNames.zip kinds, ∀ m h a b o M N n, M.length < 2 ^ 64 → N.length < 2 ^ 64 → n < 2 ^ 64 →
    (taking [.scratch 256, .input M.length, .input N.length, .output n] fun _ => True).Admits B.P m [.ptr h, .ptr a, .ptr b, .ptr o] [M, N] →
    ∃ m₁ m₂ m₃ m₄ l₁ l₂ l₃ l₄, Ev init B.X B.Λ (.call e.1 [.int cpu, .ptr h]) #[] m (.ok [.unset]) #[] m₁ l₁ ∧
      Runs A B "fastpq_sha3_absorb" [.ptr h, .ptr a, .int M.length] m₁ .unset m₂ l₂ ∧
      Runs A B "fastpq_sha3_absorb" [.ptr h, .ptr b, .int N.length] m₂ .unset m₃ l₃ ∧
      Runs A B "fastpq_sha3_squeeze" [.ptr h, .ptr o, .int n] m₃ .unset m₄ l₄ ∧
      m₄.read o n = cells (output e.2 (M ++ N) n)

end Sha3

open Standards.Fips203 in
def MlKem.Prepared : Prop :=
  ∀ s ∈ [("512", ML_KEM_512), ("768", ML_KEM_768), ("1024", ML_KEM_1024)], let P := s.2
    let name f := "fastpq_mlkem" ++ s.1 ++ "_" ++ f
    let decaps : Use := ⟨name "decaps_prepared", decaps P, 2, 1⟩
    Prepares A B cpu (name "prepare_ek") (ekRoom P) (ekSize P) (encaps P).pre [⟨name "encaps_prepared", encaps P, 2, 0⟩] ∧
    Prepares A B cpu (name "prepare_dk") (dkRoom P) (dkSize P) (fun i => Ends P (seedOf P (ekOf P i[0]!))) [decaps] ∧
    Generates A B cpu (name "keygen_prepared") (ekSize P) (dkRoom P) 64 (keygen P).pre (fun _ => False)
      (fun ξ ek dk => (keygen P).post [ξ] [ek, dk]) [decaps]

open Standards.Fips204 in
def MlDsa.Prepared : Prop :=
  ∀ s ∈ [("44", ML_DSA_44), ("65", ML_DSA_65), ("87", ML_DSA_87)], let P := s.2
    let name f := "fastpq_mldsa" ++ s.1 ++ "_" ++ f
    let signs : List Use := [⟨name "sign_prepared", signC P, 1, 0⟩, ⟨name "sign_prepared_mu", signMuC P, 1, 0⟩]
    Prepares A B cpu (name "prepare_sk") (signerBytes P) (skBytes P) (fun _ => True) signs ∧
    Prepares A B cpu (name "prepare_pk") (verifierBytes P) (pkBytes P) (fun _ => True)
      [⟨name "verify_prepared", verifyMessage P, 0, 0⟩, ⟨name "verify_prepared_mu", verifyMuC P, 0, 0⟩] ∧
    Generates A B cpu (name "keygen_prepared") (pkBytes P) (signerBytes P) 32 (fun _ => True) (fun i => FallsShort P i[0]!)
      (fun ξ pk sk => keyGenInternal P ξ = some (pk, sk)) signs

end PQ
