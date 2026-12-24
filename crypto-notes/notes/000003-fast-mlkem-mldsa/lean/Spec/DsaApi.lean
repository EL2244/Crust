import Standards.Fips204
import Spec.Keccak
import TCB.Serves
/-!
# Contracts of the ML-DSA functions of `fastpq.h`

Each returns 1 with the result of FIPS 204, or 0 for a stated reason. The samplers read a bounded number of bytes and
signing makes at most 1024 attempts; these bounds are above the minimum values of appendix C. `shows` and the public arguments
are the leakage that is allowed, with the `hashes` of public strings.
-/
namespace PQ.MlDsa
open Standards hiding Byte Bytes Hash
open Standards.Fips204
open Spec (fit)
open Spec.Keccak (little)

variable [Perm] (P : ParameterSet)

def part (b : Bytes) (o n : Nat) : Bytes := (b.drop o).take n

def pkBytes : Nat := 32 + 320 * k
def skBytes : Nat := 128 + 32 * bitlen (2 * η) * (ℓ + k) + 416 * k
def sigBytes : Nat := lam / 4 + 32 * (1 + bitlen (γ₁ - 1)) * ℓ + ω + k

/-! ## The algorithms of the standard, on strings -/

def keyGenInternal (ξ : Bytes) : IfEnds (Bytes × Bytes) := (ML_DSA.KeyGen_internal (fit _ ξ)).map fun r => (r.1, r.2)
def signMu (sk μ rnd : Bytes) : IfEnds Bytes := (ML_DSA.Sign_μ (fit _ sk) (fit _ μ) (fit _ rnd)).map (·.toList)
def sign (sk M ctx rnd : Bytes) : IfEnds Bytes := (ML_DSA.Sign (fit _ sk) (bitsOfBytesLsb M) ctx (some (fit _ rnd))).join.map (·.toList)
def verifyMu (pk μ σ : Bytes) : IfEnds Bool := ML_DSA.Verify_μ (fit _ pk) (fit _ μ) (fit _ σ)
def verify (pk M σ ctx : Bytes) : IfEnds Bool := ML_DSA.Verify (fit _ pk) (bitsOfBytesLsb M) (fit _ σ) ctx

/-! ## Bounds of the samplers -/

/-- The number of coefficients that Algorithm 30 accepts. -/
def triples : Bytes → Nat
  | b₀ :: b₁ :: b₂ :: r => (CoeffFromThreeBytes b₀ b₁ b₂).isSome.toNat + triples r
  | _ => 0

/-- For each half-byte: 1 if Algorithm 31 accepts it. -/
def verdicts (z : Bytes) : Bytes :=
  z.flatMap fun b => [b.toNat mod 16, (b.toNat / 16) mod 16].map fun x => if (CoeffFromHalfByte x).isSome then 1 else 0

/-- The value of i in Algorithm 29 after the bytes `z`. -/
def placed (z : Bytes) : Nat := (z.drop 8).foldl (fun i j => if i < 256 ∧ j.toNat ≤ i then i + 1 else i) (256 - τ)

/-- Six blocks suffice for each entry of the matrix, four for each entry of s₁ and s₂, two for the challenge. -/
def FullA (ρ : Bytes) : Prop := ∀ r < k, ∀ s < ℓ, 256 ≤ triples (G (ρ ++ IntegerToBytes s 1 ++ IntegerToBytes r 1) 1008)
def FullS (ρ : Bytes) : Prop := ∀ n < ℓ + k, 256 ≤ (verdicts P (H (ρ ++ IntegerToBytes n 2) 544)).count 1
def FullC (c : Bytes) : Prop := placed P (H c 272) = 256

/-! ## Values that the algorithms compute on the way -/

/-- The entries of s₁ and s₂. -/
def short (sk : Bytes) : List R := let (_, _, _, s₁, s₂, _) := skDecode (fit _ sk); s₁.toList ++ s₂.toList
def InRange (sk : Bytes) : Prop := ∀ w ∈ short P sk, Within (-η) η w

def seeds (ξ : Bytes) : Bytes := H (ξ ++ IntegerToBytes k 1 ++ IntegerToBytes ℓ 1) 128
def mu (domain : Nat) (tr ctx M : Bytes) : Bytes := H (tr ++ (IntegerToBytes domain 1 ++ IntegerToBytes ctx.length 1 ++ ctx ++ M)) 64

section
variable (sk μ rnd : Bytes) (Â : Vector (Vector Tq ℓ) k) (n : Nat)

/-- ρ″ of Algorithm 7. -/
def maskSeed : 𝔹 64 := H (part sk 32 32 ++ rnd ++ μ) 64

/-- Attempt number n. -/
def attempt : IfEnds (Option Accepted) :=
  let (_, _, _, s₁, s₂, t₀) := skDecode (fit _ sk)
  ML_DSA.Sign_internal.attempt ((cast s₁).map NTT) ((cast s₂).map NTT) ((cast t₀).map NTT) Â (fit _ μ) (maskSeed sk μ rnd) (n * ℓ)

/-- Its y, w and c̃ (steps 11 to 15). -/
def mask : Vector Rq ℓ := cast (ExpandMask (maskSeed sk μ rnd) (n * ℓ))
def commitment : Vector Rq k := (MatrixVectorNTT Â ((mask P sk μ rnd n).map NTT)).map NTTinv
def commitHash : 𝔹 (lam / 4) :=
  H (μ ++ w1Encode (HighBits.vec (commitment P sk μ rnd Â n)) fun i j => by simpa [HighBits.vec] using HighBits_range _) (lam / 4)

/-- The index of the first entry of z, then of r₀, that fails the check at step 23. -/
def firstRefused : IfEnds Nat := do
  let (_, _, _, s₁, s₂, _) := skDecode (fit _ sk)
  let ĉ := NTT (← SampleInBall (commitHash P sk μ rnd Â n)).cast
  let z := mask P sk μ rnd n + (ScalarVectorNTT ĉ ((cast s₁).map NTT)).map NTTinv
  let r₀ := LowBits.vec (commitment P sk μ rnd Â n - (ScalarVectorNTT ĉ ((cast s₂).map NTT)).map NTTinv)
  pure ((z.toList.map (decide <| ‖·‖∞ ≥ γ₁ - β) ++ r₀.toList.map (decide <| ‖·‖∞ ≥ γ₂ - β)).findIdx id)

def Rejected : Prop := attempt P sk μ rnd Â n = some none
end

/-! ## Reasons to fail -/

def GivesUp (sk μ rnd : Bytes) : Prop :=
  ∃ Â n, ExpandA (fit _ (part sk 0 32)) = some Â ∧ (∀ m < n, Rejected P sk μ rnd Â m) ∧ (n = 1024 ∨ ¬ FullC P (commitHash P sk μ rnd Â n))

/-- A sampler of key generation would need more bytes. -/
def FallsShort (ξ : Bytes) : Prop := ¬ (FullA P ((seeds P ξ).take 32) ∧ FullS P (((seeds P ξ).drop 32).take 64))

def Refuses (sk μ rnd : Bytes) : Prop := ¬ InRange P sk ∨ ¬ FullA P (part sk 0 32) ∨ GivesUp P sk μ rnd

/-- The status is the result v of the standard for σ under pk, or 0 if a sampler reaches its bound. -/
def Returns (v : Option Bool) (pk σ : Bytes) (status : Nat) : Prop :=
  status = 1 ∧ v = some true ∨ status = 0 ∧ (v ≠ some true ∨ ¬ FullA P (part pk 0 32) ∨ ¬ FullC P (part σ 0 (lam / 4)))

/-! ## Leakage -/

/-- ρ, and which half-bytes the sampler for s₁ and s₂ rejects. -/
def generating (ξ : Bytes) : List Bytes := (seeds P ξ).take 32 :: (List.range (ℓ + k)).map fun n =>
  verdicts P (H (((seeds P ξ).drop 32).take 64 ++ IntegerToBytes n 2) 544)

/-- ρ, and which entries of s₁ and s₂ are in range. -/
def opening (sk : Bytes) : List Bytes := [part sk 0 32, (short P sk).map fun w => if Within (-η) η w then 1 else 0]

open Classical in
/-- For each attempt that is made: c̃ and, if the challenge can be sampled, that index and the signature if it is accepted. -/
noncomputable def attempts (sk μ rnd : Bytes) : List Bytes :=
  (List.range 1024).map fun n => ((ExpandA (fit _ (part sk 0 32))).map fun Â =>
    let c m : Bytes := commitHash P sk μ rnd Â m
    if InRange P sk ∧ FullA P (part sk 0 32) ∧ ∀ m < n, Rejected P sk μ rnd Â m ∧ FullC P (c m) then
      c n ++ if FullC P (c n) then IntegerToBytes ((firstRefused P sk μ rnd Â n).getD 0) 1 ++
        if (attempt P sk μ rnd Â n).join.isSome then (signMu P sk μ rnd).getD [] else [] else []
    else []).getD []

/-- No attempt is made if the context is too long. -/
noncomputable def attemptsOn (sk ctx M rnd : Bytes) : List Bytes :=
  if ctx.length < 256 then attempts P sk (mu 0 (part sk 64 64) ctx M) rnd else []

/-- The hashes from which the matrix is sampled, and the challenges of the attempts `l`. -/
def matrixHashes (ρ : Bytes) : List Hash :=
  (List.range k).flatMap fun r => (List.range ℓ).map fun s => (168, 0x1f, ρ ++ IntegerToBytes s 1 ++ IntegerToBytes r 1)
def challengeHashes (l : List Bytes) : List Hash := l.map fun a => (136, 0x1f, a.take (lam / 4))

/-! ## The functions -/

def fn (l : List Param) : Sig := { a64 := false, params := l, status := true }

/-- Strings j and j + 2 are the message and the context, each followed by its length. -/
def Lengths (i : List Bytes) (j : Nat) : Prop := little i[j + 1]! = i[j]!.length ∧ little i[j + 3]! = i[j + 2]!.length

def keygen : Meaning where
  sig := fn [.output (pkBytes P), .output (skBytes P), .input 32]
  pre _ := True
  post i o := little o[2]! = 1 ∧ keyGenInternal P i[0]! = some (o[0]!, o[1]!) ∨
    little o[2]! = 0 ∧ FallsShort P i[0]! ∧ o[1]! = List.replicate (skBytes P) 0
  shows i := generating P i[0]!
  hashes s := matrixHashes P s[0]!

noncomputable def signMuC : Meaning where
  sig := fn [.output (sigBytes P), .input (skBytes P), .input 64, .input 32]
  pre _ := True
  post i o := little o[1]! = 1 ∧ InRange P i[0]! ∧ signMu P i[0]! i[1]! i[2]! = some o[0]!
  fails i := Refuses P i[0]! i[1]! i[2]!
  shows i := opening P i[0]! ++ attempts P i[0]! i[1]! i[2]!
  hashes s := some (matrixHashes P s[0]! ++ challengeHashes P (s.drop 2))

noncomputable def signC : Meaning where
  sig := fn [.output (sigBytes P), .input (skBytes P), .free, .word true, .free, .word true, .input 32]
  pre i := Lengths i 1
  post i o := i[3]!.length < 256 ∧ little o[1]! = 1 ∧ InRange P i[0]! ∧ sign P i[0]! i[1]! i[3]! i[5]! = some o[0]!
  fails i := 256 ≤ i[3]!.length ∨ Refuses P i[0]! (mu 0 (part i[0]! 64 64) i[3]! i[1]!) i[5]!
  shows i := [i[2]!, i[4]!] ++ (opening P i[0]! ++ attemptsOn P i[0]! i[3]! i[1]! i[5]!)
  hashes s := some (matrixHashes P s[4]! ++ challengeHashes P (s.drop 6))

def verifyMuC : Meaning where
  sig := fn [.input (pkBytes P), .input (sigBytes P), .input 64]
  pre _ := True
  post i o := Returns P (verifyMu P i[0]! i[2]! i[1]!) i[0]! i[1]! (little o[0]!)
  shows i := i
  hashes _ := none

def verifyMessage : Meaning where
  sig := fn [.input (pkBytes P), .input (sigBytes P), .free, .word true, .free, .word true]
  pre i := Lengths i 2
  post i o := if i[4]!.length < 256 then Returns P (verify P i[0]! i[2]! i[1]! i[4]!) i[0]! i[1]! (little o[0]!) else little o[0]! = 0
  shows i := i
  hashes _ := none

/-- The number of parts of a prepared (precomputed) key. -/
def signerCount : Nat := 1 + ℓ * k + (ℓ + k) + k
def verifierCount : Nat := 1 + ℓ * k + k

/-- Prepared keys: the spans of the structure that are used, and the relation between an encoded key and their contents. -/
structure Keys where
  signer : ParameterSet → List Span
  verifier : ParameterSet → List Span
  Signer : [Perm] → ParameterSet → Bytes → List Bytes → Prop
  Verifier : [Perm] → ParameterSet → Bytes → List Bytes → Prop
  count : ∀ P, (signer P).length = signerCount P ∧ (verifier P).length = verifierCount P
  sized : ∀ [Perm] P key i, (Signer P key i → key.length = skBytes P) ∧ (Verifier P key i → key.length = pkBytes P)
  /-- The first 32 bytes are not used; the caller writes the tag of the key there after the call. -/
  free : ∀ P, ∀ s ∈ signer P ++ verifier P, 32 ≤ s.1

variable (K : Keys)

def rowBytes : Nat := 1024 * ℓ + 64
def signerBytes : Nat := 128 + rowBytes P * k + 832 * (ℓ + k) + 1600 * k
def verifierBytes : Nat := 128 + rowBytes P * k + 1600 * k
def kept (size : Nat) (l : List Span) : Param := .buffer size 64 l [] [] false
def made (size : Nat) (l : List Span) : Param := .buffer size 64 [] l [(0, size)] false

/-- The strings begin with the parts of a prepared key for the given encoded key. -/
def Keys.Signs (sk : Bytes) (i : List Bytes) : Prop := K.Signer P sk (i.take (signerCount P))
def Keys.Verifies (pk : Bytes) (i : List Bytes) : Prop := K.Verifier P pk (i.take (verifierCount P))

def prepareSk : Meaning where
  sig := fn [made (signerBytes P) (K.signer P), .input (skBytes P)]
  pre _ := True
  post i o := let status := little o.getLast!
    status = 1 ∧ InRange P i[0]! ∧ K.Signs P i[0]! o ∨ status = 0 ∧ (¬ InRange P i[0]! ∨ ¬ FullA P (part i[0]! 0 32))
  shows i := opening P i[0]!
  hashes s := matrixHashes P s[0]!

def preparePk : Meaning where
  sig := fn [made (verifierBytes P) (K.verifier P), .input (pkBytes P)]
  pre _ := True
  post i o := let status := little o.getLast!
    status = 1 ∧ K.Verifies P i[0]! o ∨ status = 0 ∧ ¬ FullA P (part i[0]! 0 32)
  shows i := i
  hashes _ := none

def keygenPrepared : Meaning where
  sig := fn [.buffer (pkBytes P) 1 [] [(0, pkBytes P)] [] true, made (signerBytes P) (K.signer P), .input 32]
  pre _ := True
  post i o := let status := little o.getLast!
    (status = 1 ∧ ∃ sk, keyGenInternal P i[0]! = some (o[0]!, sk) ∧ K.Signs P sk (o.drop 1)) ∨ status = 0 ∧ FallsShort P i[0]!
  fails i := FallsShort P i[0]!
  shows i := generating P i[0]!
  hashes s := matrixHashes P s[0]!

/-- An encoded key that the strings represent. -/
noncomputable def source (i : List Bytes) : Bytes := Classical.epsilon (K.Signs P · i)

noncomputable def signPreparedMu : Meaning where
  sig := fn [.output (sigBytes P), kept (signerBytes P) (K.signer P), .input 64, .input 32]
  pre i := ∃ sk, K.Signs P sk i
  post i o := let n := signerCount P
    ∀ sk, K.Signs P sk i → little o[1]! = 1 ∧ InRange P sk ∧ signMu P sk i[n]! i[n + 1]! = some o[0]!
  fails i := let n := signerCount P; ∀ sk, K.Signs P sk i → Refuses P sk i[n]! i[n + 1]!
  shows i := let n := signerCount P; attempts P (source P K i) i[n]! i[n + 1]!
  hashes s := challengeHashes P s

noncomputable def signPrepared : Meaning where
  sig := fn [.output (sigBytes P), kept (signerBytes P) (K.signer P), .free, .word true, .free, .word true, .input 32]
  pre i := (∃ sk, K.Signs P sk i) ∧ Lengths i (signerCount P)
  post i o := let n := signerCount P
    ∀ sk, K.Signs P sk i → i[n + 2]!.length < 256 ∧ little o[1]! = 1 ∧ InRange P sk ∧ sign P sk i[n]! i[n + 2]! i[n + 4]! = some o[0]!
  fails i := let n := signerCount P
    ∀ sk, K.Signs P sk i → 256 ≤ i[n + 2]!.length ∨ Refuses P sk (mu 0 (part sk 64 64) i[n + 2]! i[n]!) i[n + 4]!
  shows i := let n := signerCount P
    [i[n + 1]!, i[n + 3]!] ++ attemptsOn P (source P K i) i[n + 2]! i[n]! i[n + 4]!
  hashes s := challengeHashes P (s.drop 4)

def verifyPreparedMu : Meaning where
  sig := fn [kept (verifierBytes P) (K.verifier P), .input (sigBytes P), .input 64]
  pre i := ∃ pk, K.Verifies P pk i
  post i o := let n := verifierCount P
    ∀ pk, K.Verifies P pk i → Returns P (verifyMu P pk i[n + 1]! i[n]!) pk i[n]! (little o[0]!)
  shows i := i
  hashes _ := none

def verifyPrepared : Meaning where
  sig := fn [kept (verifierBytes P) (K.verifier P), .input (sigBytes P), .free, .word true, .free, .word true]
  pre i := (∃ pk, K.Verifies P pk i) ∧ Lengths i (verifierCount P + 1)
  post i o := let n := verifierCount P
    ∀ pk, K.Verifies P pk i →
      if i[n + 3]!.length < 256 then Returns P (verify P pk i[n + 1]! i[n]! i[n + 3]!) pk i[n]! (little o[0]!) else little o[0]! = 0
  shows i := i
  hashes _ := none

/-- μ from tr, the domain separator (0 for messages, 1 for pre-hashed messages), the context and the message. -/
def muC : Meaning where
  sig := fn [.output 64, .input 64, .word true, .free, .word true, .free, .word true]
  pre i := little i[1]! < 2 ^ 32 ∧ Lengths i 2
  post i o := little i[1]! ≤ 1 ∧ i[2]!.length < 256 ∧ little o[1]! = 1 ∧
    o[0]! = mu (little i[1]!) i[0]! i[2]! i[4]!
  fails i := 1 < little i[1]! ∨ 256 ≤ i[2]!.length
  shows i := [i[1]!, i[3]!, i[5]!]

noncomputable def functions : List (String × Meaning) :=
  [("keygen", keygen P), ("sign", signC P), ("sign_mu", signMuC P), ("verify", verifyMessage P), ("verify_mu", verifyMuC P),
   ("prepare_sk", prepareSk P K), ("keygen_prepared", keygenPrepared P K), ("sign_prepared", signPrepared P K),
   ("sign_prepared_mu", signPreparedMu P K), ("prepare_pk", preparePk P K), ("verify_prepared", verifyPrepared P K),
   ("verify_prepared_mu", verifyPreparedMu P K)]

def api (target : String) (f : String) (μ : Meaning) : Prop :=
  f = "fastpq_mldsa_mu_" ++ target ∧ μ = muC ∨
  ∃ s ∈ [("44", ML_DSA_44), ("65", ML_DSA_65), ("87", ML_DSA_87)], ∃ e ∈ functions s.2 K,
    f = "fastpq_mldsa" ++ s.1 ++ "_" ++ e.1 ++ "_" ++ target ∧ μ = e.2

end PQ.MlDsa
