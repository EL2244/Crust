import MoulinHelped.Sealed.Keys.Claims
import MoulinHelped.Sealed.Keys.Witness
/-! # Further witnesses and controls for key runs of helped Moulin under the sealed layer

The whole classical bound is small in one set-up, a forgery has a chance above 0, also under the premises of the bound, and the last round of the tag test refuses a value other than 0.

Limits. The bound is read at advantage 0 of the forger against ML-DSA-65, and no premise caps the runs, so other set-ups meet the premises with a bound
above 1. No claim puts a whole quantum bound below 1. The forgeries come from the runs of `Signs` and `Hands`, whose limits hold: all parties are honest, and the signature needs no signer. The set-up
of the first meets the premises for one step at most. The control on the tag test reads
the steps of one party: it does not show that a false share leads to a value other than 0, which the bounds over ideal channels carry. -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open MoulinMajority Classical Common Common.Threshold Finset
variable {G : Setup} {α : Type}

/-- Among 256 machines, with 2^23 keys and 2^64 resharings allowed, at 2^54 steps and 2^128 classical calls, the premises hold, and the right side of
`Unforgeable` is at most 2^-106 where the forger has advantage 0. -/
def WholeBound : Prop := ∃ G : Setup, G.n = 256 ∧ G.maxKeys = 2 ^ 23 ∧ G.maxReshares = 2 ^ 64 ∧ Fits G (2 ^ 128) (2 ^ 54) ∧ let M := 2 ^ 54; let c := 2 ^ 128 + own G M
  (M : ℕ) / (2 : ℝ) ^ 183 + loss G (fun _ => 0 + fixedPoint c (moves M)) + collision c (moves M) + addedTerm (.counted (2 ^ 128)) G (own G M) M ≤ 1 / 2 ^ 106
/-- An adversary that runs the network of `Signs` and then names a fixed sharing, message and signature has a chance of a forgery above 0. -/
def Wins : Prop := ∃ (G : Setup) (W : Wire G) (dec : _) (key : KeyInfo) (K : Size) (N N' : ℕ) (extra : _) (j : Party G) (p : ReadyBatch) (r : _) (a : Claim),
  G.Ok ∧ G.corrupt = ∅ ∧ W.Undoes dec ∧ 0 < forgery W fun _ => (fun _ => a) <$> whole W dec key K N N' extra j p r
/-- Under the premises of `Unforgeable`, an adversary that runs the network of `Hands` and then names the moved sharing with a fixed message and signature
has a chance of a forgery above 0. The run holds no approval and no signing. In the proof all parties are honest and all new parties fork. -/
def WinsWithin : Prop := ∃ (G : Setup) (W : Wire G) (dec : _) (N : ℕ) (S : _) (a : Claim) (n M : ℕ),
  let A : Threshold.Adversary (layered W) Claim := fun _ => (fun _ => a) <$> moving W dec N S
  Fits G n M ∧ (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) ∧ Sends Threshold.Move.isOracle A M ∧ a.1.committee = 1 ∧ 0 < forgery W A
/-- The step stores a share. -/
def Writes : Ask → Prop | .store .. => True | _ => False
/-- No step stores up to message number n, counted from 0. The steps end on each reply to it whose list does not fit, among the parties s at degree f, with
the value 0. -/
def EndsUnlessZero (s : Finset (Party G)) (f : ℕ) : ℕ → PostCommit G α → Prop
  | n, .ask x k => ¬ Writes x ∧ ∀ y, EndsUnlessZero s f n (k y)
  | 0, .send _ k => ∀ r l, (∀ c ∈ fit G.point s f l, wide (c 0) ≠ 0) → k r l = .fail
  | n + 1, .send _ k => ∀ r l, EndsUnlessZero s f n (k r l)
  | _, .fail => True
  | _, .done _ => False
/-- The last round of the tag test is message 8 after the commit point of a key generation and message 5 of a resharing. In some set-up a list fits there with
a value other than 0. -/
def Refuses : Prop := (∀ (G : Setup) ρ i sid no of, let t : Task G := .keygen ρ; EndsUnlessZero t.testers (t.degree true) 7 (keygenFinish t i sid no of)) ∧
  (∀ (G : Setup) S key ρ i no, let t : Task G := .reshare S key ρ; EndsUnlessZero t.testers (t.degree true) 4 (resharing t i key ρ no)) ∧
  ∃ (G : Setup) (S : _) (key : KeyInfo) (l : _), let t : Task G := .reshare S key 1
    G.Ok ∧ t.Ok ∧ ∃ c ∈ fit G.point t.testers (t.degree true) l, wide (c 0) ≠ 0
end MoulinHelped.Sealed.Keys
