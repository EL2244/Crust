import LowerBounds.Exact.Statement
import Fips204.Statement.DerivedFixed
/-! # The whole signer under threshold FHE: the plainest form

This file is a point of reference: it states a construction, and no lower bound.

Each party holds a Shamir share of the key of a homomorphic encryption, and the set-up publishes an encryption of the
signing key and of a PRF key. To sign, each party evaluates the signer on the ciphertext, with coins that the PRF derives
from the message representative `μ`, and sends its share of the decryption of every output bit, flooded by a multiple of
`N!`. `Signs` says that any `T` honest answers to one message give the bits of the signer's own output, if the modulus passes the noise (`Margin`).
`SignsValid` adds that at ML-DSA-65 these bits, on a key made within the loop bounds and under an encoding that can be undone, give the failure flag or a signature that verifies.

The other claims are on unforgeability, for the plainest form: no masks, no proofs and so no blame, a dealer, and exactly
`T - 1` parties corrupt from the start. `Padded` carries them to fewer corrupt parties. A message counts as signed once one
honest party has answered a request on it (TS-UF-0 of Bellare, Tessaro and Zhu), so no quorum of approvals is shown. The
forger's advantage is at most that of a forger of the signature scheme, an advantage against the encryption's CPA
security, one against the PRF, and a statistical term for the flooding. `Unforgeable` says so for any scheme whose signer
is a function of uniform coins and `μ`. `Standard` says so for the internal functions of ML-DSA-65 in FIPS 204, which take
no context, with the hedged signer, `rnd = PRF(K', μ)` and any fixed functions in place of SHAKE256 and SHAKE128. Messages
are any bytes, so the first term is for the internal functions on raw strings, a stronger premise than for Algorithm 2. The
signer is the standard's own at loop bounds of `Bound.least` or more. These claims do not ask `Margin`, so they also hold
for an encryption that decodes nothing, and they describe a signer only together with `Signs`, for an encoding that can be
undone.

The encryption is abstract: on the signer's circuits its decryption is linear modulo a prime above `N`, with noise a multiple of
`(N!)^2` and of size at most `(N!)^2 B'`, under a bound that never fails. Failure rates, approximate noise and composite
moduli lie outside. The CPA and PRF terms have no named instance, and circular security can hide in the first, since
`Pub` may hold bootstrapping keys. Flooding noise is drawn afresh for each answer. The evaluator reads the public key, and
the plaintext holds the whole signing key. Time is not modelled: each reduction evaluates the whole signer under
encryption for each answer, as an honest party does, and the claims have content for an efficient evaluator.

The construction is the universal thresholdizer of Boneh, Gennaro, Goldfeder, Jain, Kim, Rasmussen and Sahai (ePrint
2017/956). Cho, Kim and Lee (ePrint 2024/1858) show that equal factors break the proof and take `(N!)^2` and `(N!)^4`; here
the factors are `N!` and `(N!)^2`, as in Kim, Lee, Lee, Passelègue and Stehlé (ePrint 2026/973, section 3.5). Beside it, `LowerBounds.Generic.Count` states the verifier that counts. -/
noncomputable section
namespace LowerBounds.Generic
open Classical Finset Common LowerBounds.Exact
open scoped BigOperators

/-- Programs with no calls. -/
abbrev Game := Prog Empty (fun _ => Unit)

/-! ## The signer as a function of its coins -/

/-- A signature scheme whose algorithms call no oracle, with its signer cut at the message representative: `rep` computes
`μ` from the public key and the message, and `signMu` signs `μ` on given coins. -/
structure Signer where
  Γ : SigScheme Empty fun _ => Unit
  Coins : Type
  [fin : Fintype Coins]
  [ne : Nonempty Coins]
  rep : Γ.PK → Bytes → Bytes
  signMu : Γ.SK → Coins → Bytes → Option Γ.Sig
attribute [instance] Signer.fin Signer.ne

/-- On the keys that key generation gives, the scheme's signer is `signMu` on uniform coins. -/
def Signer.Hedged (S : Signer) : Prop := ∀ k ∈ (law S.Γ.keygen).support, ∀ msg,
  law (S.Γ.sign k.2 msg) = (unif S.Coins).map fun c => S.signMu k.2 c (S.rep k.1 msg)

/-- ML-DSA-65 as the standard computes it on the functions `X` with the loop bounds `b`. The coins are the 32 bytes `rnd`,
and `μ = H(tr ‖ M)` with `tr = H(pk)`. If key generation passes a bound, both keys and `tr` are empty. -/
def standard (X : Fips204.Xof) (b : Fips204.Bound) : Signer where
  Γ := Fips204.Fixed.standardAt X b false
  Coins := Fin 32 → Fin 256
  rep pk msg := X.h ((if pk.1 = [] then [] else X.h pk.1 64) ++ msg) 64
  signMu sk rnd mu := Fips204.signMu Fips204.ml65 X b sk mu (List.ofFn rnd)

/-! ## The encryption -/

/-- A homomorphic encryption of plaintexts in `X`, with one circuit of `m` output bits for each public key in `Y` and each
`μ`. So the evaluator may expand the matrix in the clear. An evaluated ciphertext is one vector modulo `P` for each bit. -/
structure FHE (X Y : Type) (m : ℕ) where
  (n P : ℕ) (Pub Ct : Type)
  [pos : NeZero P]
  keygen : PMF (Pub × (Fin n → ZMod P))
  enc : Pub → X → PMF Ct
  /-- The evaluation of the circuit for the public key and `μ`. It draws nothing. -/
  eval : Y → Bytes → Pub → Ct → Fin m → Fin n → ZMod P

attribute [instance] FHE.pos
namespace FHE
variable {X Y : Type} {m : ℕ} (E : FHE X Y m)
/-- The inner product of a vector with the key. -/
def dot (v k : Fin E.n → ZMod E.P) : ZMod E.P := ∑ l, v l * k l
/-- The CPA game: the distinguisher picks two plaintexts after it sees the public key, and sees an encryption of the
first or the second. -/
def cpaGame {σ : Type} (A : E.Pub → Game (X × X × σ)) (D : σ → E.Ct → Game Prop) (b : Bool) : Game Prop := do
  let pk ← sample E.keygen
  let (x₀, x₁, st) ← A pk.1
  D st (← sample (E.enc pk.1 (if b then x₁ else x₀)))
/-- The advantage against CPA security. -/
def cpa {σ : Type} (A : E.Pub → Game (X × X × σ)) (D : σ → E.Ct → Game Prop) : ℝ :=
  (law (E.cpaGame A D true) True).toReal - (law (E.cpaGame A D false) True).toReal
end FHE

/-! ## The threshold signer -/

/-- The parameters: `N` parties, any `T` sign, `m` output bits with their encoding, the flooding bound, the PRF that gives
the coins, and a fixed plaintext, such as zeros of the keys' length, that the reductions encrypt in place of the keys. -/
structure Params (S : Signer) (K : Type) where
  (N T m Bsm : ℕ)
  encode : Option S.Γ.Sig → Fin m → Bool
  prf : K → Bytes → S.Coins
  blank : S.Γ.SK × K

variable {S : Signer} {K : Type} [Fintype K] [Nonempty K] (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m)

/-- The function that the parties evaluate for `μ`, on the signing key and the PRF key. -/
def circuit (mu : Bytes) (x : S.Γ.SK × K) : Fin ρ.m → Bool := ρ.encode (S.signMu x.1 (ρ.prf x.2 mu) mu)

/-- The signer's circuits decrypt linearly on this ciphertext, at the representative of each message under the public key
`pk`: the inner product with the key is the output bit times `⌈P/2⌉`, plus noise that is a multiple of `(N!)^2` and at
most `(N!)^2 B'`. -/
def Good (B' : ℕ) (pk : S.Γ.PK) (pub : E.Pub) (k : Fin E.n → ZMod E.P) (x : S.Γ.SK × K) (ct : E.Ct) : Prop :=
  ∀ (msg : Bytes) (j : Fin ρ.m), ∃ e : ℤ, |e| ≤ B' ∧ E.dot (E.eval pk (S.rep pk msg) pub ct j) k =
    (if circuit ρ (S.rep pk msg) x j then (((E.P + 1) / 2 : ℕ) : ZMod E.P) else 0) + (((ρ.N.factorial ^ 2 : ℕ) * e : ℤ) : ZMod E.P)
/-- Correctness on the keys that key generation can give. -/
def CorrectOn (B' : ℕ) : Prop := ∀ pub dk, (pub, dk) ∈ E.keygen.support → ∀ k ∈ (law S.Γ.keygen).support, ∀ (key : K),
  ∀ ct ∈ (E.enc pub (k.2, key)).support, Good ρ E B' k.1 pub dk (k.2, key) ct

/-- The dealer's Shamir sharing of the key, of degree `T - 1`, at the points `1, …, N`. -/
def deal (n P : ℕ) [NeZero P] (k : Fin n → ZMod P) : PMF (Fin ρ.N → Fin n → ZMod P) := do
  let c ← unif (Fin (ρ.T - 1) → Fin n → ZMod P)
  pure fun i l => k l + ∑ j : Fin (ρ.T - 1), c j l * ((i.val + 1 : ℕ) : ZMod P) ^ (j.val + 1)

/-- A partial signature: the share of the decryption of each output bit, flooded by `N!` times a uniform value of
`[-Bsm, Bsm]`. -/
def partialSig (pk : S.Γ.PK) (pub : E.Pub) (ct : E.Ct) (share : Fin E.n → ZMod E.P) (mu : Bytes) :
    Game (Fin ρ.m → ZMod E.P) := do
  let e ← sample (unif (Fin ρ.m → Fin (2 * ρ.Bsm + 1)))
  pure fun ν => E.dot (E.eval pk mu pub ct ν) share + (((ρ.N.factorial : ℤ) * ((e ν).val - ρ.Bsm : ℤ) : ℤ) : ZMod E.P)

/-- A forger names its corrupt parties first. It then sees the public key, the encryption's public key and ciphertext,
and the shares of its parties, and asks honest parties for partial signatures. -/
structure Forger where
  corrupt : Finset (Fin ρ.N)
  run : S.Γ.PK × E.Pub × E.Ct × (Fin ρ.N → Option (Fin E.n → ZMod E.P)) →
    Prog (Fin ρ.N × Bytes) (fun _ => Fin ρ.m → ZMod E.P) (Bytes × S.Γ.Sig)

/-- The answers: an honest party answers a request and logs its message; a corrupt one answers nothing. -/
def answer (C : Finset (Fin ρ.N)) (pk : S.Γ.PK) (pub : E.Pub) (ct : E.Ct) (sh : Fin ρ.N → Fin E.n → ZMod E.P) :
    (x : Fin ρ.N × Bytes) → List Bytes → Game ((Fin ρ.m → ZMod E.P) × List Bytes)
  | (i, msg), log => if i ∈ C then pure (0, log) else (·, msg :: log) <$> partialSig ρ E pk pub ct (sh i) (S.rep pk msg)

/-- TS-UF-0 for the unmasked form: the forger wins with a signature that the scheme's verifier accepts, on a message that
no honest party answered. -/
def game (B : Forger ρ E) : Game Prop := do
  let k ← S.Γ.keygen
  let key ← sample (unif K)
  let (pub, dk) ← sample E.keygen
  let ct ← sample (E.enc pub (k.2, key))
  let sh ← sample (deal ρ E.n E.P dk)
  let ((msg, σ), log) ← (B.run (k.1, pub, ct, fun j => if j ∈ B.corrupt then some (sh j) else none)).serve
    (answer ρ E B.corrupt k.1 pub ct sh) []
  pure ((← S.Γ.verify k.1 msg σ) ∧ msg ∉ log)

/-- The forger asks at most `Q` partial signatures. -/
def Asks (B : Forger ρ E) (Q : ℕ) : Prop := ∀ v, (B.run v).Calls (fun _ => true) Q

/-! ## The reductions -/

/-- The point of party `i`. -/
def pt (i : Fin ρ.N) : ZMod E.P := ((i.val + 1 : ℕ) : ZMod E.P)
/-- The Lagrange coefficient of the node `s` in `A` at `x`. -/
def lag {P : ℕ} (A : Finset (ZMod P)) (s x : ZMod P) : ZMod P := ∏ s' ∈ A.erase s, (x - s') * (s - s')⁻¹

/-- A simulated partial signature of the honest party `i`: it interpolates through `0`, where it puts the output bits
`b` times `⌈P/2⌉`, and through the corrupt parties' shares of the decryption, and floods as the real one does. It reads
no honest share. -/
def simPartial (C : Finset (Fin ρ.N)) (shC : Fin ρ.N → Fin E.n → ZMod E.P) (pk : S.Γ.PK) (pub : E.Pub) (ct : E.Ct)
    (mu : Bytes) (b : Fin ρ.m → Bool) (i : Fin ρ.N) : Game (Fin ρ.m → ZMod E.P) := do
  let e ← sample (unif (Fin ρ.m → Fin (2 * ρ.Bsm + 1)))
  let A := insert 0 (C.image (pt ρ E))
  pure fun ν => lag A 0 (pt ρ E i) * (if b ν then (((E.P + 1) / 2 : ℕ) : ZMod E.P) else 0) +
    ∑ j ∈ C, lag A (pt ρ E j) (pt ρ E i) * E.dot (E.eval pk mu pub ct ν) (shC j) +
    (((ρ.N.factorial : ℤ) * ((e ν).val - ρ.Bsm : ℤ) : ℤ) : ZMod E.P)

/-- A program that asks for signatures of messages. -/
abbrev Signing (S : Signer) := Prog Bytes (fun _ => Option S.Γ.Sig)
/-- The messages answered, and the signature kept for each `μ`. -/
abbrev Kept (S : Signer) := List Bytes × (Bytes → Option (Option S.Γ.Sig))

/-- The simulated answers: a request to an honest party gets a simulated partial signature from the signature of its
message, which is asked once for each `μ` and kept. -/
def simAnswer (C : Finset (Fin ρ.N)) (pk : S.Γ.PK) (pub : E.Pub) (ct : E.Ct) (shC : Fin ρ.N → Fin E.n → ZMod E.P) :
    (x : Fin ρ.N × Bytes) → Kept S → Signing S ((Fin ρ.m → ZMod E.P) × Kept S)
  | (i, msg), st => if i ∈ C then pure (0, st) else do
      let mu := S.rep pk msg
      let sg ← match st.2 mu with
        | some sg => pure sg
        | none => call msg
      let p ← (simPartial ρ E C shC pk pub ct mu (ρ.encode sg) i).via fun x => x.elim
      pure (p, msg :: st.1, Function.update st.2 mu (some sg))

/-- The simulated run of the forger, on given keys, ciphertext and corrupt shares: it returns the forgery and the
messages that honest parties answered. -/
def simulationWith (B : Forger ρ E) (pk : S.Γ.PK) (pub : E.Pub) (ct : E.Ct) (shC : Fin ρ.N → Fin E.n → ZMod E.P) :
    Signing S ((Bytes × S.Γ.Sig) × List Bytes) := do
  let ((msg, σ), log) ← (B.run (pk, pub, ct, fun j => if j ∈ B.corrupt then some (shC j) else none)).serve
    (simAnswer ρ E B.corrupt pk pub ct shC) ([], fun _ => none)
  pure ((msg, σ), log.1)
/-- The simulation: it draws the encryption's keys, encrypts the blank plaintext and draws the corrupt shares uniformly. -/
def simulation (B : Forger ρ E) (pk : S.Γ.PK) : Signing S ((Bytes × S.Γ.Sig) × List Bytes) := do
  let (pub, _) ← sample E.keygen
  let ct ← sample (E.enc pub ρ.blank)
  let shC ← sample (unif (Fin ρ.N → Fin E.n → ZMod E.P))
  simulationWith ρ E B pk pub ct shC

/-- The forger of the signature scheme: it runs the simulation, and passes its requests to the signing oracle. -/
def toSigner (B : Forger ρ E) : S.Γ.Forger (Bytes × S.Γ.Sig) := fun pk =>
  Prod.fst <$> (simulation ρ E B pk).via fun msg => call (R := Two (fun _ : Empty => Unit) fun _ => Option S.Γ.Sig) (Sum.inr msg)

/-- The CPA adversary's first stage: it makes the signing key and the PRF key, and offers the blank and the keys. -/
def toCpaA (pub : E.Pub) : Game ((S.Γ.SK × K) × (S.Γ.SK × K) × (S.Γ.PK × S.Γ.SK) × K × E.Pub) := do
  let k ← S.Γ.keygen
  let key ← sample (unif K)
  pure (ρ.blank, (k.2, key), k, key, pub)
/-- The CPA adversary's second stage: it runs the simulation on the challenge, and signs with the PRF itself. -/
def toCpaD (B : Forger ρ E) (st : (S.Γ.PK × S.Γ.SK) × K × E.Pub) (ct : E.Ct) : Game Prop := do
  let shC ← sample (unif (Fin ρ.N → Fin E.n → ZMod E.P))
  let ((msg, σ), log) ← (simulationWith ρ E B st.1.1 st.2.2 ct shC).via fun msg =>
    pure (S.signMu st.1.2 (ρ.prf st.2.1 (S.rep st.1.1 msg)) (S.rep st.1.1 msg))
  pure ((← S.Γ.verify st.1.1 msg σ) ∧ msg ∉ log)

/-- The PRF distinguisher: it runs the simulation, and takes the signer's coins from its oracle. -/
def toPrf (B : Forger ρ E) : Prog (Empty ⊕ Bytes) (Two (fun _ : Empty => Unit) fun _ => S.Coins) Prop := do
  let k ← S.Γ.keygen.via fun x => x.elim
  let ((msg, σ), log) ← (simulation ρ E B k.1).via fun msg => do
    let coins ← call (R := Two (fun _ : Empty => Unit) fun _ => S.Coins) (Sum.inr (S.rep k.1 msg))
    pure (S.signMu k.2 coins (S.rep k.1 msg))
  pure ((← (S.Γ.verify k.1 msg σ).via fun x => x.elim) ∧ msg ∉ log)

/-- The padded forger: it also corrupts the parties `D`, keeps their shares from `B`, and answers for them as they would. -/
def pad (B : Forger ρ E) (D : Finset (Fin ρ.N)) : Forger ρ E where
  corrupt := B.corrupt ∪ D
  run v := (B.run (v.1, v.2.1, v.2.2.1, fun j => if j ∈ B.corrupt then v.2.2.2 j else none)).via fun x =>
    if x.1 ∈ D \ B.corrupt then
      (partialSig ρ E v.1 v.2.1 v.2.2.1 ((v.2.2.2 x.1).getD 0) (S.rep v.1 x.2)).via fun y => y.elim
    else call x

/-- The terms beside the forgery: CPA, the PRF and the flooding, where `(2N)^N` bounds `N!` times a Lagrange coefficient. -/
def loss (B' Q : ℕ) (B : Forger ρ E) : ℝ :=
  E.cpa (toCpaA ρ E) (toCpaD ρ E B) + prf Env.closed (fun k x => pure (ρ.prf k x)) (toPrf ρ E B) +
    Q * ρ.m * ((2 * ρ.N) ^ ρ.N * B' / (2 * ρ.Bsm + 1) : ℝ)
/-- The premises on the encryption, the sizes and the forger. -/
def Premises (B' Q : ℕ) (B : Forger ρ E) : Prop :=
  CorrectOn ρ E B' ∧ E.P.Prime ∧ ρ.N < E.P ∧ B.corrupt.card + 1 = ρ.T ∧ Asks ρ E B Q

/-! ## The claims -/

/-- **Unforgeability of the plainest form.** With exactly `T - 1` parties corrupt from the start, a forger that asks `Q` partial
signatures wins TS-UF-0 with chance at most the EUF-CMA advantage of the written forger and `loss`. -/
def Unforgeable : Prop := ∀ (S : Signer) (K : Type) [Fintype K] [Nonempty K] (ρ : Params S K)
    (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m) (B' Q : ℕ) (B : Forger ρ E), S.Hedged → Premises ρ E B' Q B →
  (law (game ρ E B) True).toReal ≤ S.Γ.euf .closed (toSigner ρ E B) + loss ρ E B' Q B
/-- **At the standard.** The same for ML-DSA-65: key generation, the hedged signer and the verifier are the internal
functions of FIPS 204, for all fixed hash functions and loop bounds. -/
def Standard : Prop := ∀ (X : Fips204.Xof) (b : Fips204.Bound) (K : Type) [Fintype K] [Nonempty K]
    (ρ : Params (standard X b) K) (E : FHE ((standard X b).Γ.SK × K) (standard X b).Γ.PK ρ.m) (B' Q : ℕ) (B : Forger ρ E),
    Premises ρ E B' Q B →
  (law (game ρ E B) True).toReal ≤ Fips204.Fixed.chance X b false false (toSigner ρ E B) + loss ρ E B' Q B
/-- **Fewer corrupt parties.** A forger wins no more often than its padded form, which asks no more. With fewer than `T`
corrupt parties and `T ≤ N`, some padding has exactly `T - 1`, so the two bounds above hold for the padded forger. -/
def Padded : Prop := ∀ (S : Signer) (K : Type) [Fintype K] [Nonempty K] (ρ : Params S K)
    (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m) (B : Forger ρ E),
  (∀ D, (law (game ρ E B) True).toReal ≤ (law (game ρ E (pad ρ E B D)) True).toReal ∧
    ∀ Q, Asks ρ E B Q → Asks ρ E (pad ρ E B D) Q) ∧
  (B.corrupt.card < ρ.T → ρ.T ≤ ρ.N → ∃ D, (pad ρ E B D).corrupt.card + 1 = ρ.T)
/-- The forger of the signature scheme asks at most one signature for each partial signature asked. -/
def ToSignerAsks : Prop := ∀ (S : Signer) (K : Type) (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m) (Q : ℕ) (B : Forger ρ E),
  Asks ρ E B Q → ∀ pk, (toSigner ρ E B pk).Calls Sum.isRight Q
/-- At the specification's flooding bound `Bsm = 2^192 N m (2N)^N M`, with `M` at least `B'`, the flooding term is at most
`Q / (2^193 N)`. -/
def FloodSmall : Prop := ∀ N m B' M Q : ℕ, 0 < N → B' ≤ M →
  (Q * m * ((2 * N) ^ N * B' / (2 * ((2 ^ 192 * N * m * (2 * N) ^ N * M : ℕ) : ℝ) + 1) : ℝ)) ≤ Q / (2 ^ 193 * N)
/-- The PRF distinguisher calls its oracle at most once for each partial signature asked. -/
def ToPrfAsks : Prop := ∀ (S : Signer) (K : Type) (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m) (Q : ℕ) (B : Forger ρ E),
  Asks ρ E B Q → (toPrf ρ E B).Calls Sum.isRight Q

/-! ## Signing -/

/-- The bits that the answers `p` of the parties `A` give: interpolate at 0, and read 1 between `P/4` and `3P/4`. -/
def readBits (A : Finset (Fin ρ.N)) (p : Fin ρ.N → Fin ρ.m → ZMod E.P) (ν : Fin ρ.m) : Bool :=
  let v := (∑ i ∈ A, lag (A.image (pt ρ E)) (pt ρ E i) 0 * p i ν).val
  decide (E.P < 4 * v ∧ 4 * v < 3 * E.P)
/-- The modulus passes four times the noise of the evaluation and of the flooding. -/
def Margin (B' : ℕ) : Prop := 4 * (ρ.N.factorial ^ 2 * B' + ρ.N * (2 * ρ.N) ^ ρ.N * ρ.Bsm) + 2 < E.P

/-- **The scheme signs.** On dealt shares, the answers of any `T` honest parties to a message give the encoding of what
the signer outputs on the key, the coins `PRF(K', μ)` and `μ`, whatever the noise. -/
def Signs : Prop := ∀ (S : Signer) (K : Type) (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m) (B' : ℕ),
  E.P.Prime → ρ.N < E.P → 1 ≤ ρ.T → Margin ρ E B' →
  ∀ pk pub dk x ct, Good ρ E B' pk pub dk x ct → ∀ sh ∈ (deal ρ E.n E.P dk).support, ∀ A : Finset (Fin ρ.N),
    A.card = ρ.T → ∀ msg (p : Fin ρ.N → Fin ρ.m → ZMod E.P),
    (∀ i ∈ A, p i ∈ (law (partialSig ρ E pk pub ct (sh i) (S.rep pk msg))).support) →
    readBits ρ E A p = circuit ρ (S.rep pk msg) x

/-- **The output verifies.** At ML-DSA-65, let `decode` undo the encoding on what the signer outputs, and let key generation end within its bounds. Then a string that
the answers of `T` honest parties decode to is accepted by the standard's verifier. -/
def SignsValid : Prop := ∀ (X : Fips204.Xof) (b : Fips204.Bound) (K : Type) (ρ : Params (standard X b) K)
  (E : FHE ((standard X b).Γ.SK × K) (standard X b).Γ.PK ρ.m) (B' : ℕ) (decode : (Fin ρ.m → Bool) → Option Bytes),
  (∀ sk c mu, decode (ρ.encode ((standard X b).signMu sk c mu)) = (standard X b).signMu sk c mu) →
  E.P.Prime → ρ.N < E.P → 1 ≤ ρ.T → Margin ρ E B' → CorrectOn ρ E B' →
  ∀ pub dk, (pub, dk) ∈ E.keygen.support → ∀ k ∈ (law (standard X b).Γ.keygen).support, k.1.1 ≠ [] → ∀ (key : K),
  ∀ ct ∈ (E.enc pub (k.2, key)).support, ∀ sh ∈ (deal ρ E.n E.P dk).support, ∀ A : Finset (Fin ρ.N), A.card = ρ.T →
  ∀ msg (p : Fin ρ.N → Fin ρ.m → ZMod E.P),
    (∀ i ∈ A, p i ∈ (law (partialSig ρ E k.1 pub ct (sh i) ((standard X b).rep k.1 msg))).support) →
    ∀ s, decode (readBits ρ E A p) = some s → Fips204.verifyInternal Fips204.ml65 X b k.1.1 msg s = some true

end LowerBounds.Generic
