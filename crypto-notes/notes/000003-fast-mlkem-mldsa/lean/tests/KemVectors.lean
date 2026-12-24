import Cases
import Spec.KemApi
import Spec.Sha3Api
import Spec.Real
import Standards.Fips203.Fast
/-! Runs the contracts of ML-KEM and the outputs of SHA-3 on files of vectors (../vectors/README.md): kemvectors FILE.. -/
open PQ PQ.Spec PQ.MlKem Standards.Fips203

/-! The definitions are compiled again over the fast forms of note 000014, which are proved equal to them. -/

instance {P d z ek dk} : Decidable (KeyGen P d z ek dk) := by unfold KeyGen; infer_instance
instance {P ek m K c} : Decidable (Encaps P ek m K c) := by unfold Encaps; infer_instance
instance {P dk c K} : Decidable (Decaps P dk c K) := by unfold Decaps; infer_instance
instance {P ρ} : Decidable (Ends P ρ) := by unfold Ends; infer_instance

/-- A call that must be refused is given the results of the algorithm without its checks. -/
def passes (line : List String) : Option Bool :=
  let set (s : String) := if s == "512" then ML_KEM_512 else if s == "768" then ML_KEM_768 else ML_KEM_1024
  let decapsulates (P : Params) (ok : Bool) (dk c K : Bytes) :=
    let K := if ok then K else ((ML_KEM.Decaps_internal (fit _ dk) (fit _ c)).map (·.toList)).getD []
    (dk.length == dkSize P || !dkValid P dk) && contract% decaps P on ok [c, dk] [K, word 1]
  let kind (k : Nat) (m out : Bytes) :=
    let k := Sha3.kinds[k]!
    let first := (Hash.states (k.1, .ofNat 8 k.2, m) 0).flatMap fun l => word l.toNat
    Sha3.output k m out.length == out && (out.take k.1).isPrefixOf first
  match line with
  | ["kem-keygen", s, seed, ek, dk] =>
    let P := set s
    seedOf P (hex ek) == MlKem.seed P ((hex seed).take 32) && ekOf P (hex dk) == hex ek && contract% keygen P on true [hex seed] [hex ek, hex dk]
  | ["kem-encaps", s, ok, ek, m, c, K] =>
    let (P, ok, ek, m) := (set s, ok == "1", hex ek, hex m)
    let (K, c) := if ok then (hex K, hex c) else ((ML_KEM.Encaps_internal (fit _ ek) (fit 32 m)).map fun r => (r.1.toList, r.2.toList)).getD default
    (ek.length == ekSize P || !ekValid P ek) && contract% encaps P on ok [ek, m] [c, K, word 1]
  | ["kem-decaps", s, ok, dk, c, K] => decapsulates (set s) (ok == "1") (hex dk) (hex c) (hex K)
  | ["kem-decaps-seed", s, ok, seed, ek, c, K] =>
    if (hex seed).length != 64 then ok == "0" else
      let P := set s
      (ML_KEM.KeyGen_internal (fit 32 (hex seed)) (fit 32 ((hex seed).drop 32))).any fun keys =>
        (ek == "-" || keys.1.toList == hex ek) && decapsulates P (ok == "1") keys.2.toList (hex c) (hex K)
  | ["kem-check-ek", s, ok, ek] => ekValid (set s) (hex ek) == (ok == "1")
  | ["kem-check-dk", s, ok, dk] => dkValid (set s) (hex dk) == (ok == "1")
  | ["sha3", bits, m, out] => kind (["224", "256", "384", "512"].idxOf bits) (hex m) (hex out)
  | ["shake", bits, m, out] => kind (if bits == "128" then 4 else 5) (hex m) (hex out)
  | _ => none

def main (files : List String) : IO UInt32 := runFiles files passes
