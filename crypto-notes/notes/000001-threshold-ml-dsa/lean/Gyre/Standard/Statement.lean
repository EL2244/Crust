import Gyre.Reshare.Strong
import Gyre.Band.Reshare.Statement
import Gyre.Band.Reshare.Strong.Statement
import Common.LowBits.Statement
import Fips204.Statement.DerivedFixed
/-! # Gyre down to FIPS 204 as written

These are the last theorems of the chain, one for each setting of the circuit (short masks, band opening) and each notion (ordinary,
strong). At the top stand the parties of `Gyre.Reshare`: many committees, key generation, signing and resharing, with a corrupt
coordinator and a fixed corrupt set. A key is protected while each committee on its tree holds at most its bound `f` of corrupt
parties, with `2f + 1 ≤ T`. The adversary wins with bytes that the standard's Verify_internal accepts under the standard's encoding of
the public key. At the bottom stands a written forger against ML-DSA-65 as the standard computes it: KeyGen_internal on a seed, the
hedged Sign_internal on any string `M'`, and Verify_internal, with `t₁` alone in the public key. It makes at most `N + n` requests, where
`N` bounds the attempts that are opened under all keys and `n` counts the probes that find `t₀`.

`X` holds any two fixed functions in place of SHAKE256 and SHAKE128, and `b` bounds the standard's loops, with `L = b.tries` passes of
the signer. The instance to quote has `b` at or above `Bound.least`, `b.ball ≤ 256`, `L ≤ 13107`, `n = 2^38` and committees of at most 128
members (`Gyre.Reshare.Small`). Smaller bounds on the samplers, or much larger committees, leave the claims true and useless. The cone
term is above 1 for `n` under `2^37.5` and under `2^-256` at `2^38`, so the term for a repeated `rnd` is at least `2^-181`.

The bound does not rest on the standard's unforgeability alone. It also needs SHAKE256 to be pseudorandom in four uses, against
`N + n + 3` written distinguishers for each key generation, whose advantages enter with a minus sign and cannot be dropped. The terms
`atypical`, `matrixFails` and the mean over `ρ` are statistics of the fixed functions, and their size is a premise. For a random
hash and uniform matrices the share of atypical keys has mean under `2^-203` (`Common.LowBits.Mean`), and the mean over `ρ` is under
`2^-394` an attempt for short masks and `2^-199` for band opening. These values are a heuristic for SHAKE. No claim carries them through
the bounded ExpandA, which adds its chance to run out to each of them, and none gives a value for `matrixFails` or `runsOut` here. All terms but luck are paid for each of the `NG` key
generations at `N` attempts, so there are `NG · N` terms of MLWE, on the matrices of ExpandA.

What stays outside: real channels, signatures, tags, digests and pads, which are ideal here; a fixed function for the engine's hash `G`, which is a random
oracle here; adaptive corruption and erasure;
quantum adversaries, since all programs here are classical (`Gyre.Reshare.QuantumStock` has the quantum bound on uniform draws, and
no claim joins it to bytes); whether a batch ends; a verifier whose samplers read past `b`; running time, which includes the linear
programs of `S` and `L` passes for each request in each distinguisher; and the external interface with context strings. One run uses
one setting for all keys. -/
noncomputable section
namespace Gyre.Standard
open Common Classical Gyre.Reshare Fips204
open Finset hiding image
open Gyre.Engine (Setup Coins Suite gyre)
open Gyre.Band.Engine (band)
open Fips204.Fixed (plain IdealForger toReal chance advantage runsOut)
open scoped BigOperators
variable (X : Xof) (b : Bound) {p : Setup}

/-! ## The game on bytes -/
/-- The adversary drives the parties, and gives a name, a message and the bytes of a signature. -/
abbrev Attacker (p : Setup) := Prog (Move p) (fun _ => List Fq) (Name p × Bytes × Bytes)
/-- pkEncode of the seed and the high bits of `t`. -/
def publicKey (name : Name p) : Bytes := (pkOf false ((name.key.1, matrixOf X.G b name.key.1), name.key.2)).1
/-- When a pair of message and signature is no forgery, under the key with this root. -/
abbrev Excuse (p : Setup) := Coins p → State p → Name p → Bytes → Sig → Prop
/-- The game of `Gyre.Reshare`, with the standard's verifier. A signature that verifies has one encoding, so the excuse may read
it decoded. -/
def game (Γ : Suite) (excuse : Excuse p) (NG N : ℕ) (𝒜 : Attacker p) : (plain X b).Prog Prop := do
  let ω ← sample (unif (Coins p))
  let ((name, m, sig), s, _) ← aside Ask.law
    (𝒜.serve (answer Γ X.out (matrixOf X.G b) (fun _ _ _ _ _ v z => pure (v, z)) ω) (⟨[], [], [], [], []⟩, ()))
  pure (verifyInternal ml65 X b (publicKey X b name) m sig = some true ∧ (∃ i, (s.stored i name).isSome) ∧ name.Fit ∧
    s.Protects name.root ∧ ¬ excuse ω s name.root m (decodeSig sig) ∧ s.born.length ≤ NG ∧ (s.first.map (·.2.2)).sum ≤ N)
/-- Ordinary notion: enough members of one fit committee vouched for the message in one batch. -/
def approved : Excuse p := fun _ s root m _ => s.Excused root m
/-- The adversary calls `G` at most `qG` times and drives at most `a` other steps. -/
def Bounded (𝒜 : Attacker p) (qG a : ℕ) : Prop :=
  𝒜.Calls (· matches .hash _) qG ∧ 𝒜.Calls (fun x => !(x matches .hash _ || x matches .pad _)) a

/-! ## The reduction and its terms -/
/-- The adversary with its signature decoded. -/
def decoded (𝒜 : Attacker p) : Adversary p := (fun r => (r.1, r.2.1, decodeSig r.2.2)) <$> 𝒜
variable (pre : Bytes) (S : LowBits.Solver) (n : ℕ)
/-- From a forger that is given `t` to a forger of the standard: find `t₀` from `n` signatures, then pass between bytes and values. -/
def standard (B : IdealForger) : Fixed.Forger := toReal X b (LowBits.reduce (plain X b) pre S n B)
/-- The standard derives keys and nonces by hashing. This costs the signed advantages in four problems (`Q + 3` distinguishers; negated, each is the
advantage with the answer flipped), a repeated
`rnd`, an ExpandA that does not end, and a search for an input on which SampleInBall does not end. -/
def derived (strong : Bool) (F : Fixed.Forger) (Q : ℕ) : ℝ :=
  - advantage X b strong false F Q + Q ^ 2 / 2 ^ 256 + matrixFails X.G b + runsOut X b strong false F
/-- The standard hides `t₀`. This costs the share of atypical keys, the cone and a guess of a probed message. -/
def low : ℝ := LowBits.atypical (plain X b) pre Stock.key b.tries + LowBits.cone n + n / 2 ^ 512
/-- The forging term for one key generation. -/
def forging (strong : Bool) (B : IdealForger) (N : ℕ) : ℝ :=
  let F := standard X b pre S n B
  chance X b strong false F + derived X b strong F (N + n) + low X b pre n
/-- The forger of the standard makes at most `N + n` requests. -/
def Requests (B : IdealForger) (N : ℕ) : Prop := ∀ pk, (standard X b pre S n B pk).Calls (·.isRight) (N + n)
/-- The statistical terms of short masks and of band opening, for one key generation. -/
def shortLoss (N : ℕ) : ℝ := N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (matrixOf X.G b rho))) + N / 2 ^ 299
def bandLoss (N : ℕ) : ℝ :=
  (𝔼 rho, min 1 (N * (Band.irregular (matrixOf X.G b rho) + 7 / 4 * Regularity.fine (matrixOf X.G b rho)))) + N / 2 ^ 299

/-! ## The claims -/
/-- Short masks: the standard's signer, and `N` terms of ML-DSA-65's own MLWE instance for each key generation. -/
def Short : Prop := ∀ (p : Setup) X b (𝒜 : Attacker p) (NG N qG a n : ℕ) pre S, Bounded 𝒜 qG a → 6 ≤ b.tries → b.ball ≤ 256 →
  let W := plain X b
  let B g := toOnline X.out (matrixOf X.G b) g N (decoded 𝒜)
  W.Pr (game X b gyre approved NG N 𝒜) ≤ ∑ g ∈ range NG, (forging X b pre S n false (Online.toStock W b.tries (B g)) N +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false b.tries (B g) τ)) + NG * shortLoss X b N + (qG + p.T * a) * luck p ∧
  ∀ g, Requests X b pre S n (Online.toStock W b.tries (B g)) N
/-- Band opening: the standard's signer, and no lattice term. -/
def Wide : Prop := ∀ (p : Setup) X b (𝒜 : Attacker p) (NG N qG a n : ℕ) pre S, Bounded 𝒜 qG a → 6 ≤ b.tries → b.ball ≤ 256 →
  let W := plain X b
  let B g := Band.toStock W b.tries (Band.Reshare.toBand X.out (matrixOf X.G b) g N (decoded 𝒜))
  W.Pr (game X b band approved NG N 𝒜) ≤
    ∑ g ∈ range NG, forging X b pre S n false (B g) N + NG * bandLoss X b N + (qG + p.T * a) * luck p ∧
  ∀ g, Requests X b pre S n (B g) N
/-- Short masks, strong: a pair is excused only once an honest share of its mask has left. It has twice the MLWE terms. -/
def ShortStrong : Prop := ∀ (p : Setup) X b (𝒜 : Attacker p) (NG N qG a n : ℕ) pre S, Bounded 𝒜 qG a → 6 ≤ b.tries → b.ball ≤ 256 →
  let W := plain X b
  let R g := Strong.toReleased X.out (matrixOf X.G b) g N (decoded 𝒜)
  let B g := Online.Released.toOnline W (R g)
  W.Pr (game X b gyre (Strong.Given X.out (matrixOf X.G b)) NG N 𝒜) ≤
    ∑ g ∈ range NG, (forging X b pre S n true (Online.toStock W b.tries (B g)) N +
      ∑ τ ∈ range N, (W.mlwe65 (Online.toMlwe W true b.tries (B g) τ) + W.mlwe65 (Online.Released.toSearch W (R g) τ))) +
    NG * (shortLoss X b N + N * b.tries / 2 ^ 25600 + N / 2 ^ 13000) + (qG + p.T * a) * luck p ∧
  ∀ g, Requests X b pre S n (Online.toStock W b.tries (B g)) N
/-- Band opening, strong. -/
def WideStrong : Prop := ∀ (p : Setup) X b (𝒜 : Attacker p) (NG N qG a n : ℕ) pre S, Bounded 𝒜 qG a → 6 ≤ b.tries → b.ball ≤ 256 →
  let W := plain X b
  let B g := Band.toStock W b.tries (Band.Released.toBand W (BandStrong.toReleased X.out (matrixOf X.G b) g N (decoded 𝒜)))
  W.Pr (game X b band (BandStrong.Given X.out (matrixOf X.G b)) NG N 𝒜) ≤ ∑ g ∈ range NG, forging X b pre S n true (B g) N +
    NG * (bandLoss X b N + N * b.tries / 2 ^ 25600 + N / 2 ^ 2000) + (qG + p.T * a) * luck p ∧
  ∀ g, Requests X b pre S n (B g) N
/-- The two verifiers agree. Bytes that verify decode to a signature that the games accept, and are its only encoding. Where ExpandA
and SampleInBall end within their bounds, a signature that the games accept verifies once encoded. So the game on bytes differs from
that of `Gyre.Reshare` only where a sampler runs out, and can be won wherever that one can and both samplers end. -/
def Agrees : Prop := ∀ (p : Setup) X b (name : Name p) m, b.ball ≤ 256 →
  let games σ := accepts (plain X b).hash 55 (.of (name.key.1, matrixOf X.G b name.key.1) name.key.2) m σ = pure True
  (∀ sig, verifyInternal ml65 X b (publicKey X b name) m sig = some true → games (decodeSig sig) ∧ encodeSig (decodeSig sig) = sig) ∧
  ∀ σ, games σ → (expandA ml65 X b (List.ofFn name.key.1)).isSome → (sampleInBall ml65 X b σ.ct).isSome →
    verifyInternal ml65 X b (publicKey X b name) m (encodeSig σ) = some true ∧ decodeSig (encodeSig σ) = σ
end Gyre.Standard
