import Rime.Estimates.Repair.Proof.End.Spec
import Rime.Estimates.Repair.Statement.Claims
import Rime.Estimates.Repair.Statement.Slip
/-! # Keys from seeds and repair: a number against quantum adversaries

One honest party h makes at most g runs of key generation. The adversary keeps the caps below. The solvers of lattice
problems under the key gain at most δ, for any δ of at least 2^-73, and each other solver gains at most δ / 2^29,
which is 2^-102 at the least δ. Then each win has a chance of at most (17 + 22 g) δ. Of the 17 parts, 16 are the terms
of ML-KEM and slip for repair, half each, at the caps on repair. Under 10 of the 22 parts a run come from the game
after key generation, the lattice terms among them, and the terms of ML-KEM and of seeds grow as g times the 2^24
runs.

The premise δ / 2^29 covers two more lattice schemes, ML-KEM-1024 and the identity keys, so δ is to be chosen for the
work on all three. Against one bound on all advantages the number loses 34 bits at g = 1 and 57 at g = 2^24
(computed). g counts the starts that the adversary makes under one description, aborted ones too. A key needs a run of
each honest party, so at most 2^23 keys exist within the caps, and at g = 2^24 the caps leave no run for another party
(read, not proved). The problems and premises are those of Statement.Claims, with grid MLWE in suite 7 and the premise
on helpers.

The number holds on typed oracles alone. It allows 2^120 queries in superposition, with depth times queries up to
2^150, so 2^75 queries if they run in sequence, beside 2^90 classical calls and 2^93 moves. The caps count no work on
lattices, so δ must be chosen for the work of the solvers, and the number is no security margin. A solver of ML-KEM
makes up to 2^145 calls of its own at these caps (computed), and each solver holds private random functions in
superposition, for which no term pays. Identity keys enter by the game whose forger names the signer's randomness. -/
open Rime.Estimates.Recorded Rime.Estimates.Repair.Bound
noncomputable section
namespace Rime.Estimates.Repair.Runs
open Rime.Estimates.Bound (Fit)
open Classical Finset Shared.Games Shared.GamesRime Common
/-- At most g runs at the party h, 2^24 runs in all, 2^92 offers, 2^68 commitments and 2^64 sessions under a key. -/
def Capped {n : ℕ} (W : World n) (g : ℕ) : Prop := W.qG ≤ g ∧ W.qRun ≤ 2 ^ 24 ∧ W.qOff ≤ 2 ^ 92 ∧ W.qC ≤ 2 ^ 68 ∧ W.qS ≤ 2 ^ 64
/-- The caps hold with equality. -/
def Full {n : ℕ} (W : World n) (g : ℕ) : Prop := W.qG = g ∧ W.qRun = 2 ^ 24 ∧ W.qOff = 2 ^ 92 ∧ W.qC = 2 ^ 68 ∧ W.qS = 2 ^ 64
variable [Caps]
/-- The win c (weak, released or strong) has a chance of at most x, in the inner game and in the game with the
specification's checks. For the released win the same holds when the verdict reads the challenge hash of the signature
in place of its input. -/
def Under {ρ : Row} {W : World ρ.n} (c : Win) (A : Attacker (Masked.signer ρ W)) (x : ℝ) : Prop :=
  ((game _ c).chance A ≤ x ∧ (Plain.game _ c).chance A ≤ x) ∧
    (c = .released → (Recorded.game _ Released).chance A ≤ x ∧ (Plain.recorded _ Released).chance A ≤ x)
variable (p : Route)
/-- The number. Moved caps repair at 2^24 new seeds, keys, helpers' messages and restores, and at 2^8 messages under one
key. Keeps holds the caps on queries and moves. The first premise on advantages ends at SelfTargetMSIS, and the second
at key-only forgery, by one of three routes e: under a uniform key, or under a key of ML-DSA-65, with the low part t0
shown or not, together with a term of MLWE at that key. -/
def Sized : Prop := ∀ (δ : ℝ) (g : ℕ), 1 / 2 ^ 73 ≤ δ → 1 ≤ g →
  ∀ ρ ∈ rows, ∀ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) ld (A : Foe _) q d h N,
  Fit C' ld → Capped W g → Bound.Moved → Keeps A q d h N → ∀ c,
    HardFlags p C' ld c A.shadow (δ / 2 ^ 29) δ ∨ (∃ e, End.Hard C' p e ld c A.shadow (δ / 2 ^ 29) δ) →
    Under c A.shadow ((17 + 22 * g) * δ)
/-- At each row and each g, with T - 1 corrupt parties, the premises hold together with all advantages at 0. The adversary
makes no call and no move, and the primitives are toys. The toy key encapsulation never fails and has the spread
2^-256. No witness shows a win under a second run, or two keys. -/
def Idle : Prop := ∀ g, ∀ ρ ∈ rows, ∃ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n)
  (A : Foe (Masked.signer ρ W)), #W.C = ρ.t - 1 ∧ Fit C' ld ∧ Full W g ∧ Keeps A (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) ∧
    (Slip.fails W.kem = 0 ∧ Slip.Spread W.kem (1 / 2 ^ 256)) ∧ ∀ c, HardFlags p C' ld c A.shadow 0 0 ∧ ∀ e, End.Hard C' p e ld c A.shadow 0 0
/-- At g = 1 the number gives the three other ones for a single run, 64 δ and 64 δ + 2^-100. -/
def OneRun : Prop := Sized p → Bound.Sized p ∧ Plain.Sized p ∧ End.Sized p
omit [Caps] in
/-- At δ = 2^-73 the number lies under 2^-67 for one run, under 2^-60 for 2^8 runs, and between 2^-45 and 2^-44 for 2^24
runs. -/
def Values : Prop := ((17 + 22 * 1) * (1 / 2 ^ 73) : ℝ) ≤ 1 / 2 ^ 67 ∧ ((17 + 22 * 2 ^ 8) * (1 / 2 ^ 73) : ℝ) ≤ 1 / 2 ^ 60 ∧
  (1 / 2 ^ 45 : ℝ) ≤ (17 + 22 * 2 ^ 24) * (1 / 2 ^ 73) ∧ ((17 + 22 * 2 ^ 24) * (1 / 2 ^ 73) : ℝ) ≤ 1 / 2 ^ 44
/-- The number and its witness for both ways through key generation, with the two checks above. -/
def Claims : Prop := (Sized Bound.tested ∧ Sized digested) ∧ (Idle Bound.tested ∧ Idle digested) ∧ (∀ p, OneRun p) ∧ Values
end Rime.Estimates.Repair.Runs
