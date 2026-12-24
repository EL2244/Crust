import Nunatak.Whole.Bound.Statement
import Nunatak.Engine.Keygen.Statement.Order
/-! # Nunatak as a whole: an opening of an instance that answered earlier

In the game of `Whole.Bound` the forger names a pair, and wins on the instance of it that passed its check and was not opened, the
*target*. No win counts beside an opened instance that is paired with the target. This file widens the win. It counts also if the
opened instance formed its digest while the target was silent, which means before the target's fresh string was sent or opened
(`Keygen.Statement.Order`). So a forger may open each instance that answered round 1 before the target spoke, at any time. By hand,
this stands for a leak of the seed of an earlier run that has ended or stopped. The game holds no seed, and no term pays for that step.

**The claims.** `Wider`: the wider win has at most the chance of the win of `Whole.Bound`, plus `n² / 2^255` for `n` runs, for every digest.
The reason is that such an instance would have heard a string that nobody had seen. `Narrower`: each win of `Whole.Bound` is a wider win.
So the two games differ by at most that term, and this file adds a reading of the rule on openings and no power of the forger.
`InTime` states the rule in time alone, with no word on pairing: each opened instance of the other honest party has an older digest
or none. With `Wider`, each bound of `Whole.Bound` and `Whole.Late` holds for these wins, at `n² / 2^254` in all for equal or guessed fresh strings.
The rule in time is not wider than that of `Whole.Bound`, which also counts a win beside an opened instance that is not paired.
`Whole.Signed.Late` states its bounds on the wider win, with a real signature.

**Sizes.** The term is `2^-215` at `2^20` runs. By hand, strings that come from seeds cost `3 (n - 1) q / 2^256` more for guessed seeds, which is
`2^-106` at `q = 2^128` calls, and `3 (n - 1)` terms for the expansion of a seed. The other sizes are those of `Whole.Late`, where the bounds pass 1 at `2^128` calls at the plain price of MLWE.

**What is not covered.** The rule reads the time of the digest, and not the time of the opening. No win counts beside an opened partner
that answered round 1 after the target spoke, also long after it stopped. So an instance that is opened before it answers
round 1 can give away the key of an instance that speaks later (`Witness.early`), since the network decides when it answers and the game has no
timeout. The notes record no end of a run. The signature of round 1 is ideal. All that `Whole.Bound` leaves out. -/
noncomputable section
namespace Nunatak.Whole.Later
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both)
open Nunatak.Whole.Bound (pairAt paired outside)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Wire.Record F M L) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
  (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat)
  (dg : Keygen.Bind.Digest G κ)
/-- The win of `Bound.Wins`, which counts also beside an opened paired instance whose digest is older than the target. -/
def Wins (y : ℕ × Prop) (past : List (List (Keygen.Bind.Note κ))) (N : List (Keygen.Bind.Note κ)) : Prop :=
  let run := pairAt c y.1
  y.2 ∧ ∃ i n, N[run i]? = some n ∧ n.passed i = some (run (Keygen.third i c)) ∧ ¬ n.opened i ∧
    ∀ a n', Keygen.Bind.Paired c N (run i) i a → N[a]? = some n' → n'.opened (Keygen.third i c) →
      Keygen.Bind.Older c past (run i) i a
/-- The rule in time alone: each opened instance of the other honest party has a digest that is older than the target, or none. -/
def WinsInTime (y : ℕ × Prop) (past : List (List (Keygen.Bind.Note κ))) (N : List (Keygen.Bind.Note κ)) : Prop :=
  let run := pairAt c y.1
  y.2 ∧ ∃ i n, N[run i]? = some n ∧ n.passed i = some (run (Keygen.third i c)) ∧ ¬ n.opened i ∧
    ∀ a n', N[a]? = some n' → n'.opened (Keygen.third i c) →
      Keygen.Bind.Older c past (run i) i a ∨ ¬ Keygen.Bind.Formed N a (Keygen.third i c)
/-- The chance of the wider win, ordinary or strong, on a pair in `J`. -/
def chance [EarlyRule] (H : Bytes → Out) (C : Wire.Code F M L) (strong : Bool) (J : Set ℕ)
    (B : Forger (paired G κ L c) F M (.plain H expandA)) : ℝ :=
  Keygen.Bind.timed c D nm Mac prf expandA dg (fun y past N => Wins c y past N ∧ y.1 ∈ J) (outside c e e' Fw expandA H C strong B)

/-- **The wider win costs `n² / 2^255`.** It holds for every digest and every forger that starts at most `n` runs. -/
def Wider : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (Fw : PairKey → Sid → Wire.Record F M L) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party)
    (dg : Keygen.Bind.Digest G κ) (strong : Bool) (B : Forger (paired G κ L c) F M (.plain H expandA)) (J : Set ℕ) (n : ℕ),
  B.KeyCalls (· matches .inr (.start _)) n →
  chance c e e' Fw D nm Mac prf expandA dg H C strong J B ≤
    Bound.chance c e e' Fw D nm Mac prf expandA dg H C strong J B + n ^ 2 / 2 ^ 255
/-- **The base win is narrower.** The chance in the game of `Whole.Bound` is at most the chance of the wider win. -/
def Narrower : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (Fw : PairKey → Sid → Wire.Record F M L) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party)
    (dg : Keygen.Bind.Digest G κ) (strong : Bool) (B : Forger (paired G κ L c) F M (.plain H expandA)) (J : Set ℕ),
  Bound.chance c e e' Fw D nm Mac prf expandA dg H C strong J B ≤ chance c e e' Fw D nm Mac prf expandA dg H C strong J B
/-- **The rule in time.** A win under the rule in time alone is a wider win. -/
def InTime : Prop := ∀ (κ : Keygen.Kem) (c : Party) (y : ℕ × Prop) (past : List (List (Keygen.Bind.Note κ))) (N : List (Keygen.Bind.Note κ)),
  WinsInTime c y past N → Wins c y past N
end Nunatak.Whole.Later
