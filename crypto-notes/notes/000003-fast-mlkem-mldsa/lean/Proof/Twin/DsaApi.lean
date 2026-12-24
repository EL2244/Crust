import Proof.Twin.DsaBounds
import TCB.Serves
/-! # The contracts of `Spec.DsaApi` over the forms on lists; `Proof.Twin.DsaSame` proves the two equivalent -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa
open Spec.Keccak (little)

variable [Perm] (P : Params)

def pkBytes : Nat := 32 + 320 * P.k
def skBytes : Nat := 128 + sBytes P.η * (P.l + P.k) + 416 * P.k
def sigBytes : Nat := P.lam / 4 + zBytes P.γ1 * P.l + P.ω + P.k

/-- Six blocks suffice for each entry of the matrix, four for each entry of s₁ and s₂, two for the challenge. -/
def FullA (ρ : Bytes) : Prop :=
  ∀ r < P.k, ∀ s < P.l, 256 ≤ (triples (take (shake128 (ρ ++ integerToBytes s 1 ++ integerToBytes r 1)) 1008)).length
def FullS (ρ : Bytes) : Prop := ∀ n < P.l + P.k, 256 ≤ (halves P.η (take (shake256 (ρ ++ integerToBytes n 2)) 544)).length
def FullC (c : Bytes) : Prop := (ballWalk P.τ (take (shake256 c) 272)).1 = 256

/-- Entry n of the concatenation of s₁ and s₂. -/
def shortOf (sk : Bytes) (n : Nat) : Poly := bitUnpack (part sk (128 + sBytes P.η * n) (sBytes P.η)) P.η P.η
def InRange (sk : Bytes) : Prop := ∀ n < P.l + P.k, Below (P.η + 1) (shortOf P sk n)

def seeds (ξ : Bytes) : Bytes := H (ξ ++ integerToBytes P.k 1 ++ integerToBytes P.l 1) 128
def mu (tr ctx M : Bytes) : Bytes := H (tr ++ formatted ctx M) 64

/-- c̃ of the attempt with the counter κ. -/
def commitHash (A : List (List Poly)) (μ ρ : Bytes) (κ : Nat) : Bytes :=
  H (μ ++ w1Encode P (each (highBits P.γ2) ((matrixVectorNTT A ((expandMask P ρ κ).map ntt)).map nttInv))) (P.lam / 4)

def GivesUp (sk μ rnd : Bytes) : Prop :=
  let ρ := H (part sk 32 32 ++ rnd ++ μ) 64
  ∃ A n, expandA P (part sk 0 32) = some A ∧ (∀ m < n, attempt P (skDecode P sk) A μ ρ (m * P.l) = some none) ∧
    (n = 1024 ∨ ¬ FullC P (commitHash P A μ ρ (n * P.l)))

/-- A sampler of key generation would need more bytes. -/
def FallsShort (ξ : Bytes) : Prop := ¬ (FullA P ((seeds P ξ).take 32) ∧ FullS P (((seeds P ξ).drop 32).take 64))

def Refuses (sk μ rnd : Bytes) : Prop := ¬ InRange P sk ∨ ¬ FullA P (part sk 0 32) ∨ GivesUp P sk μ rnd

/-- The status is the result v of the standard for σ under pk, or 0 if a sampler reaches its bound. -/
def Returns (v : Option Bool) (pk σ : Bytes) (status : Nat) : Prop :=
  status = 1 ∧ v = some true ∨ status = 0 ∧ (v ≠ some true ∨ ¬ FullA P (part pk 0 32) ∨ ¬ FullC P (part σ 0 (P.lam / 4)))

/-! ## Leakage -/

/-- ρ, and which half-bytes the sampler for s₁ and s₂ rejects. -/
def generating (ξ : Bytes) : List Bytes := (seeds P ξ).take 32 :: (List.range (P.l + P.k)).map fun n =>
  verdicts P.η (take (shake256 (((seeds P ξ).drop 32).take 64 ++ integerToBytes n 2)) 544)

open Classical in
/-- ρ, and which entries of s₁ and s₂ are in range. -/
noncomputable def opening (sk : Bytes) : List Bytes :=
  [part sk 0 32, (List.range (P.l + P.k)).map fun n => if Below (P.η + 1) (shortOf P sk n) then 1 else 0]

/-- The index of the first entry of z, then of r₀, that fails the check in line 23 of Algorithm 7. -/
def firstRefused (s : SecretKey) (A : List (List Poly)) (μ ρ : Bytes) (κ : Nat) : Option Nat := do
  let y := expandMask P ρ κ
  let c ← sampleInBall P (commitHash P A μ ρ κ)
  let times (v : List Poly) := (scalarVectorNTT (ntt c) (v.map ntt)).map nttInv
  let z := each2 (· + ·) y (times s.s1)
  let r := each (lowBits P.γ2) (each2 (· - ·) ((matrixVectorNTT A (y.map ntt)).map nttInv) (times s.s2))
  pure ((z.map (normGe [·] (P.γ1 - P.β)) ++ r.map (normGe [·] (P.γ2 - P.β))).findIdx id)

open Classical in
/-- For each attempt that is made: c̃ and, if the challenge can be sampled, that index and the signature if it is accepted. -/
noncomputable def attempts (sk μ rnd : Bytes) : List Bytes :=
  let s := skDecode P sk
  let ρ := H (part sk 32 32 ++ rnd ++ μ) 64
  (List.range 1024).map fun n => ((expandA P (part sk 0 32)).map fun A =>
    let c m := commitHash P A μ ρ (m * P.l)
    if InRange P sk ∧ FullA P (part sk 0 32) ∧ ∀ m < n, attempt P s A μ ρ (m * P.l) = some none ∧ FullC P (c m) then
      c n ++ if FullC P (c n) then
        integerToBytes ((firstRefused P s A μ ρ (n * P.l)).getD 0) 1 ++ (attempt P s A μ ρ (n * P.l)).join.getD [] else []
    else []).getD []

/-- No attempt is made if the context is too long. -/
noncomputable def attemptsOn (sk ctx M rnd : Bytes) : List Bytes :=
  if ctx.length < 256 then attempts P sk (mu (part sk 64 64) ctx M) rnd else []

/-- The hashes from which the matrix is sampled, and the challenges of the attempts `l`. -/
def matrixHashes (ρ : Bytes) : List Hash :=
  (List.range P.k).flatMap fun r => (List.range P.l).map fun s => (168, 0x1f, ρ ++ integerToBytes s 1 ++ integerToBytes r 1)
def challengeHashes (l : List Bytes) : List Hash := l.map fun a => (136, 0x1f, a.take (P.lam / 4))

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
  fails i := 256 ≤ i[3]!.length ∨ Refuses P i[0]! (mu (part i[0]! 64 64) i[3]! i[1]!) i[5]!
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
def signerCount : Nat := 1 + P.l * P.k + (P.l + P.k) + P.k
def verifierCount : Nat := 1 + P.l * P.k + P.k

/-- Prepared keys: the spans of the structure that are used, and the relation between an encoded key and their contents. -/
structure Keys where
  signer : Params → List Span
  verifier : Params → List Span
  Signer : [Perm] → Params → Bytes → List Bytes → Prop
  Verifier : [Perm] → Params → Bytes → List Bytes → Prop
  count : ∀ P, (signer P).length = signerCount P ∧ (verifier P).length = verifierCount P
  /-- The first 32 bytes are not used; the caller writes the tag of the key there after the call. -/
  free : ∀ P, ∀ s ∈ signer P ++ verifier P, 32 ≤ s.1

variable (K : Keys)

def rowBytes : Nat := 1024 * P.l + 64
def signerBytes : Nat := 128 + rowBytes P * P.k + 832 * (P.l + P.k) + 1600 * P.k
def verifierBytes : Nat := 128 + rowBytes P * P.k + 1600 * P.k
def kept (size : Nat) (l : List Span) : Param := .buffer size 64 l [] [] false
def made (size : Nat) (l : List Span) : Param := .buffer size 64 [] l [(0, size)] false

/-- The strings begin with the parts of a prepared key for the given encoded key. -/
def Keys.Signs (sk : Bytes) (i : List Bytes) : Prop := K.Signer P sk (i.take (signerCount P))
def Keys.Verifies (pk : Bytes) (i : List Bytes) : Prop := K.Verifier P pk (i.take (verifierCount P))

noncomputable def prepareSk : Meaning where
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
    ∀ sk, K.Signs P sk i → 256 ≤ i[n + 2]!.length ∨ Refuses P sk (mu (part sk 64 64) i[n + 2]! i[n]!) i[n + 4]!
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
    o[0]! = H (i[0]! ++ (integerToBytes (little i[1]!) 1 ++ integerToBytes i[2]!.length 1 ++ i[2]! ++ i[4]!)) 64
  fails i := 1 < little i[1]! ∨ 256 ≤ i[2]!.length
  shows i := [i[1]!, i[3]!, i[5]!]

noncomputable def functions : List (String × Meaning) :=
  [("keygen", keygen P), ("sign", signC P), ("sign_mu", signMuC P), ("verify", verifyMessage P), ("verify_mu", verifyMuC P),
   ("prepare_sk", prepareSk P K), ("keygen_prepared", keygenPrepared P K), ("sign_prepared", signPrepared P K),
   ("sign_prepared_mu", signPreparedMu P K), ("prepare_pk", preparePk P K), ("verify_prepared", verifyPrepared P K),
   ("verify_prepared_mu", verifyPreparedMu P K)]

def api (target : String) (f : String) (μ : Meaning) : Prop :=
  f = "fastpq_mldsa_mu_" ++ target ∧ μ = muC ∨
  ∃ s ∈ [("44", mldsa44), ("65", mldsa65), ("87", mldsa87)], ∃ e ∈ functions s.2 K,
    f = "fastpq_mldsa" ++ s.1 ++ "_" ++ e.1 ++ "_" ++ target ∧ μ = e.2

/-- The relations hold of keys of the right length only. -/
def Keys.Sized : Prop :=
  ∀ [Perm] P key i, (K.Signer P key i → key.length = skBytes P) ∧ (K.Verifier P key i → key.length = pkBytes P)

end PQ.Dsa
