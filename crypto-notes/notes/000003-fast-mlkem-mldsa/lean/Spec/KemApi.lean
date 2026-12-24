import TCB.Means
import Standards.Fips203
/-!
# Contracts of the ML-KEM functions of `fastpq.h`

The results are those of FIPS 203 in note 000014, with the hash functions of `Spec/Keccak.lean`. Algorithm 7 has no bound on the bytes it
reads, so its termination is a precondition. `shows` and the public arguments are the leakage that is allowed, with the `hashes` of
public strings.
-/
namespace PQ.MlKem
open Spec Standards.Fips203
open Spec.Keccak (little)

abbrev Params := ParameterSet

variable [Perm] (P : Params)

/-! ## The algorithms on strings -/

def KeyGen (d z ek dk : Bytes) : Prop :=
  (ML_KEM.KeyGen_internal (fit 32 d) (fit 32 z)).map (fun r => (r.1.toList, r.2.toList)) = some (ek, dk)
def Encaps (ek m K c : Bytes) : Prop :=
  (ML_KEM.Encaps_internal (fit _ ek) (fit 32 m)).map (fun r => (r.1.toList, r.2.toList)) = some (K, c)
def Decaps (dk c K : Bytes) : Prop := (ML_KEM.Decaps_internal (fit _ dk) (fit _ c)).map (·.toList) = some K
def ekValid (ek : Bytes) : Bool := (EncapsulationKeyCheck ek).isSome
def dkValid (dk : Bytes) : Bool := (DecapsulationKeyCheck dk).isSome

/-- ρ in step 1 of Algorithm 13. -/
def seed (d : Bytes) : Bytes := (G (d ++ [BitVec.ofNat 8 P.k])).1.toList

/-- Sampling the matrix terminates. -/
def Ends (ρ : Bytes) : Prop := ∀ i < P.k, ∀ j < P.k, (SampleNTT (fit 34 (ρ ++ [BitVec.ofNat 8 j, BitVec.ofNat 8 i]))).isSome

/-- `B[a : b]`. -/
def slice (B : Bytes) (a b : Nat) : Bytes := (B.take b).drop a

/-- ρ within an encapsulation key, and the encapsulation key within a decapsulation key. -/
def seedOf (ek : Bytes) : Bytes := slice ek (384 * P.k) (384 * P.k + 32)
def ekOf (dk : Bytes) : Bytes := slice dk (384 * P.k) (768 * P.k + 32)

/-! ## The contracts -/

def ekSize : Nat := 384 * P.k + 32
def dkSize : Nat := 768 * P.k + 96
def ctSize : Nat := 32 * (P.du * P.k + P.dv)

/-- The encapsulation key and its hash within a decapsulation key. -/
def publicPart (dk : Bytes) : Bytes := slice dk (384 * P.k) (768 * P.k + 64)

/-- The hashes from which the matrix is sampled. -/
def matrixHashes (ρ : Bytes) : List Hash :=
  (List.range P.k).flatMap fun i => (List.range P.k).map fun j => (168, 0x1f, ρ ++ [BitVec.ofNat 8 j, BitVec.ofNat 8 i])

/-- With these, the hash of the encapsulation key at the start of `s`. -/
def keyHashes (s : Bytes) : List Hash := (136, 0x06, s.take (ekSize P)) :: matrixHashes P (seedOf P s)

def sig (l : List Param) (status := false) : Sig := { a64 := false, params := l, status }

def keygen : Meaning where
  sig := sig [.output (ekSize P), .output (dkSize P), .input 64]
  pre i := Ends P (seed P (i[0]!.take 32))
  post i o := KeyGen P (i[0]!.take 32) (i[0]!.drop 32) o[0]! o[1]!
  shows i := [seed P (i[0]!.take 32)]
  hashes s := matrixHashes P s[0]!

def encaps : Meaning where
  sig := sig [.output (ctSize P), .output 32, .input (ekSize P) 1 true, .input 32] true
  pre i := Ends P (seedOf P i[0]!)
  post i o := ekValid P i[0]! ∧ little o[2]! = 1 ∧ Encaps P i[0]! i[1]! o[1]! o[0]!
  fails i := ¬ekValid P i[0]!
  hashes s := matrixHashes P (seedOf P s[0]!)

def decaps : Meaning where
  sig := sig [.output 32, .input (ctSize P) 1 true, .input (dkSize P)] true
  pre i := Ends P (seedOf P (ekOf P i[1]!))
  post i o := dkValid P i[1]! ∧ little o[1]! = 1 ∧ Decaps P i[1]! i[0]! o[0]!
  fails i := ¬dkValid P i[1]!
  shows i := [publicPart P i[1]!]
  hashes s := keyHashes P s[1]!

/-- Prepared (precomputed) keys: the spans of the structure that are used, and the relation between an encoded key and their contents. -/
structure Keys where
  ek : Params → List Span
  dk : Params → List Span
  Ek : [Perm] → Params → Bytes → List Bytes → Prop
  Dk : [Perm] → Params → Bytes → List Bytes → Prop
  /-- The first 32 bytes are not used; the caller writes the tag of the key there after the call. -/
  free : ∀ P, ∀ s ∈ ek P ++ dk P, 32 ≤ s.1

variable (K : Keys)

def ekRoom : Nat := 576 * P.k * (P.k + 1) + 64
def dkRoom : Nat := 576 * P.k * (P.k + 1) + 1024 * P.k + 128
def reads (size : Nat) (l : List Span) : Param := .buffer size 64 l [] [] false
def fills (size : Nat) (l : List Span) : Param := .buffer size 64 [] l [(0, size)] false

def prepareEk : Meaning where
  sig := sig [fills (ekRoom P) (K.ek P), .input (ekSize P) 1 true] true
  pre i := Ends P (seedOf P i[0]!)
  post i o := ekValid P i[0]! ∧ little o.getLast! = 1 ∧ K.Ek P i[0]! o.dropLast
  fails i := ¬ekValid P i[0]!
  hashes s := matrixHashes P (seedOf P s[0]!)

def prepareDk : Meaning where
  sig := sig [fills (dkRoom P) (K.dk P), .input (dkSize P)] true
  pre i := Ends P (seedOf P (ekOf P i[0]!))
  post i o := dkValid P i[0]! ∧ little o.getLast! = 1 ∧ K.Dk P i[0]! o.dropLast
  fails i := ¬dkValid P i[0]!
  shows i := [publicPart P i[0]!]
  hashes s := keyHashes P s[0]!

def keygenPrepared : Meaning where
  sig := sig [.output (ekSize P), fills (dkRoom P) (K.dk P), .input 64]
  pre i := Ends P (seed P (i[0]!.take 32))
  post i o := ∃ dk, KeyGen P (i[0]!.take 32) (i[0]!.drop 32) o[0]! dk ∧ K.Dk P dk o.tail
  shows i := [seed P (i[0]!.take 32)]
  hashes s := matrixHashes P s[0]!

def encapsPrepared : Meaning where
  sig := sig [.output (ctSize P), .output 32, reads (ekRoom P) (K.ek P), .input 32]
  pre i := ∃ ek, K.Ek P ek i.dropLast
  post i o := ∀ ek, K.Ek P ek i.dropLast → Encaps P ek i.getLast! o[1]! o[0]!

def decapsPrepared : Meaning where
  sig := sig [.output 32, .input (ctSize P) 1 true, reads (dkRoom P) (K.dk P)]
  pre i := ∃ dk, K.Dk P dk i.tail
  post i o := ∀ dk, K.Dk P dk i.tail → Decaps P dk i[0]! o[0]!

def functions : List (String × Meaning) :=
  [("keygen", keygen P), ("encaps", encaps P), ("decaps", decaps P), ("prepare_ek", prepareEk P K), ("prepare_dk", prepareDk P K),
   ("keygen_prepared", keygenPrepared P K), ("encaps_prepared", encapsPrepared P K), ("decaps_prepared", decapsPrepared P K)]

def api (target : String) (f : String) (μ : Meaning) : Prop :=
  ∃ s ∈ [("512", ML_KEM_512), ("768", ML_KEM_768), ("1024", ML_KEM_1024)], ∃ e ∈ functions s.2 K,
    f = "fastpq_mlkem" ++ s.1 ++ "_" ++ e.1 ++ "_" ++ target ∧ μ = e.2

end PQ.MlKem
