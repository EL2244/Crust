import Selection.Spec.Composition
import Selection.Spec.Toy
/-! # The protocol for the small scheme: a bound with no advantage left in it, and a forger that guesses a MAC -/
namespace Selection.Protocol
open Faest
open Faest.Prog hiding pure bind

/-- Three holders, `t = 2`, one corrupt holder. Messages are signed as they are, and the digest is their first 256 bits. -/
abbrev toy (h keyBits : Nat) : Protocol where
  S := Toy.scheme 128 h 2 0 0
  n := 3
  t := 2
  point i := ⟨.ofNat _ (i.val + 1)⟩
  corrupt := [2]
  keyBits := keyBits
  mu msg := pure msg
  digest _ msg := pure #v[⟨ofBits 128 msg⟩, ⟨ofBits 128 (msg.drop 128)⟩]

def Call.otherLength {G : Protocol} : Call G → Bool
  | .sign msg | .round1 _ _ _ msg _ | .round2 _ _ msg .. => msg.length != 256
  | _ => false

/-- With random functions for the PRF, one presignature, messages of 256 bits and no call of `mk` or `secret`, forgery is hard. -/
def ToyThreshold : Prop := ∀ h keyBits, h ≤ 128 → let G := toy h keyBits
  ∀ (B : Prog G.Api (BitVec 256 × G.S.Signature)) q,
  let A : G.Forger := fun _ => do let (msg, σ) ← B; pure (toBits msg, σ)
  Bounded Scheme.Query.isHash A q → q.presign + q.sign ≤ 1 → B.AtMost (Call.isFn (!·.isHash)) 0 →
  B.AtMost Call.otherLength 0 →
  Toy.mean (fun o => G.S.probROM o (G.withRandom (G.experiment A))) ≤
    (q.fn + 2) / 2 ^ h + (q.fn + 3) / 2 ^ 128 + (q.fn + 2) / 2 ^ 256 + q.round2 / 2 ^ 128

/-- Signatures verify, so the forgers of `ThresholdSanity.lean` win with probability 1 for this scheme where their hypotheses hold. Calls on messages of 256 bits
are allowed. -/
def ToyCorrect : Prop := ∀ h keyBits w E, let G := toy h keyBits
  G.Valid ∧ (∀ sid i Q msg known a m, msg.length = 256 →
    ([.sign msg, .round1 sid i Q msg known, .round2 sid i msg a m] : List (Call G)).all (!·.otherLength)) ∧
  ∀ F : G.S.Functions, (∀ q, F (.other q) = Toy.world w E q) → ∀ msg, G.S.probWith F (Sanity.correct G msg) = 1

/-- Skip round 1, and send the one signer a guess of its MAC. -/
def macGuesser {G : Protocol} (sid : Sid G) (i : G.Party) (msg : Bits) (default : G.S.Signature) : G.Forger := fun _ =>
  .query (.presign sid (.replicate _ (Sanity.noCoins G))) fun
  | none => pure (msg, default)
  | some (b : Blob G) => .query (.round2 sid i msg zeros 0) fun
    | none => pure (msg, default)
    | some (y : List G.K) => do
      let μ ← Sanity.locally G (G.S.others (G.mu msg))
      let (row, ch) ← Sanity.locally G (G.S.challenge b.pub zeros μ)
      let z := List.zipWith (· + ·) (G.S.phi ch (Sanity.entry G sid b.x i)) y
      pure (msg, ← Sanity.locally G (G.S.others (G.S.enc b.pub zeros μ row z)))

/-- The last term of `Unforgeable` is needed and is reached: here `t = 1`, the hidden value is empty and `default` is invalid. -/
def GuessedMacWins : Prop := ∀ G : Protocol, G.Valid → G.t = 1 → G.corrupt = [] → G.S.k = 0 → ∀ F name i msg default,
  (∀ pk μ, G.S.probWith F (G.S.check pk μ default) = 0) →
  let A := macGuesser ⟨name, [i]⟩ i msg default
  G.S.probWith F (G.withRandom (G.experiment A)) = G.S.probWith F (Sanity.correct G msg) / 2 ^ G.S.lam ∧
  G.S.probWith F (G.S.preGame (G.reduction A)) = 0 ∧ G.S.probWith F (G.crGame (G.collisionFinder A)) = 0

/-- These hypotheses hold together with correctness. -/
def GuessedMacInstance : Prop := ∀ h w,
  let G : Protocol := ⟨Toy.scheme 128 h 0 0 0, 1, 1, fun _ => 1, [], 0, pure, fun _ _ => pure zeros⟩
  G.Valid ∧ ∀ F : G.S.Functions, (∀ q, F (.other q) = Toy.world w (fun _ => 0) q) →
    (∀ pk μ, G.S.probWith F (G.S.check pk μ (1, #v[], 0)) = 0) ∧ ∀ msg, G.S.probWith F (Sanity.correct G msg) = 1

end Selection.Protocol
