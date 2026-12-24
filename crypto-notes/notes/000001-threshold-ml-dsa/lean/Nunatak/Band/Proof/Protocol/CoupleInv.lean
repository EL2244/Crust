import Nunatak.Band.Proof.Protocol.CoupleBase
/-! # The invariant of the coupling

A settled attempt of the lazy parties holds its true nonce and dithers, and what it shows is fixed by them: its
challenge, the parts that the signers send, the band, the fine cells and the verdict. The simulator's copy of an attempt
agrees with the lazy parties' on all that the forger has seen, and holds what the online game showed for it. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete lacking)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

section True
variable (H : Bytes → Out) (E : Rho → Mat) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (t : AttemptRec M)
  (msg : Bytes)

/-- The true `w₁` of an attempt. -/
def trueW1 : Vec 6 (ZMod 16) := highOf a.2 t.X t.u
/-- The true challenge of an attempt on a message. -/
def trueCh : Challenge := (trueW1 a t, chalAt H E a.2 t.X t.u (muOf H E (.of a (image a.2 s)) msg))
/-- The part that signer `i` sends. -/
def trueSent (i : Signer) : ModPair := sentAt a.2 piece t (trueCh H E a s t msg).2.2 t.trueOffsets i
/-- What both signers hold for the test. -/
def trueShared : Shared := sharedAt a.2 (image a.2 s) piece t (trueCh H E a s t msg) t.trueOffsets
/-- The true coarse cells. -/
def trueTop (i : Signer) : Top := topOf (trueSent H E a s piece t msg i)
/-- The true band. -/
def trueBand : Places := bandOf (trueShared H E a s piece t msg) (trueTop H E a s piece t msg)
/-- The true fine cells. -/
def trueFine (i : Signer) : Fine := fineOf (trueBand H E a s piece t msg) (trueSent H E a s piece t msg i)
/-- The true verdict. -/
def TruePass : Prop := Accepts (trueShared H E a s piece t msg) (trueTop H E a s piece t msg) (trueFine H E a s piece t msg)

/-- What the online game shows of a settled attempt. -/
def shownT (c : Corruption) : Shown × Option Sig :=
  settleV H E a.2 s (namedOf piece t (t.hidden c) t.trueOffsets) (t.X (t.hidden c)) (t.u (t.hidden c))
    t.trueOffsets (muOf H E (.of a (image a.2 s)) msg)

/-- **What the online game shows of a settled attempt, from its true values.** -/
theorem shownT_eq (c : Corruption) (hg : t.g = gOf t.X)
    (hk : ∑ K, keyPieceAt piece t.roles K = (modq s.1, modq s.2)) :
    (shownT H E a s piece t msg c).1 = (⟨trueW1 a t, t.trueOffsets, (sender (t.hidden c)).map (trueTop H E a s piece t msg),
      trueBand H E a s piece t msg, if members (trueBand H E a s piece t msg) ≤ 190 then
        (sender (t.hidden c)).map (trueFine H E a s piece t msg) else none,
      decide (TruePass H E a s piece t msg)⟩, if TruePass H E a s piece t msg then
        some (∑ K, partAt a.2 piece t (trueCh H E a s t msg).2.2 K).1 else none) := by
  rw [shownT, settleV_ideal H E a.2 s piece t _ _ _ hg hk]
  rfl
end True

/-! ## The invariant -/

section Inv
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- What a settled attempt of the lazy parties holds, for the message of its honest signers. -/
structure SetInv (t : AttemptRec M) (msg : Bytes) : Prop where
  g : t.g = gOf t.X
  mw : t.maskedW1 = highOf a.2 t.X t.u + (t.own 0).1 + (t.own 1).1
  hmsg : ∀ i, ¬ c.At t.roles (roleOf i) → t.message i = some msg
  seen : ∀ i, ¬ c.At t.roles (roleOf i) → t.seen i ≠ none →
    t.seen i = some (trueCh H E a s t msg, t.trueOffsets)
  seenBad : ∀ i, c.At t.roles (roleOf i) → t.seen i = none
  topSeen : ∀ i, t.topHeard i ≠ none → t.seen i ≠ none
  bandTop : ∀ i, t.band i ≠ none → t.topHeard i ≠ none
  verdictBand : ∀ i, t.verdict i ≠ none → t.band i ≠ none ∧ t.fineHeard i ≠ none
  top : ∀ i, ¬ c.At t.roles (roleOf i) → ¬ c.At t.roles (roleOf i.rev) → t.topHeard i ≠ none →
    t.topHeard i = some (trueTop H E a s piece t msg i.rev)
  band : ∀ i, ¬ c.At t.roles (roleOf i) → ¬ c.At t.roles (roleOf i.rev) → t.band i ≠ none →
    t.band i = some (trueBand H E a s piece t msg)
  fine : ∀ i, ¬ c.At t.roles (roleOf i) → ¬ c.At t.roles (roleOf i.rev) → t.fineHeard i ≠ none →
    t.fineHeard i = some (trueFine H E a s piece t msg i.rev)
  verdict : ∀ i, ¬ c.At t.roles (roleOf i) → ¬ c.At t.roles (roleOf i.rev) → t.verdict i ≠ none →
    t.verdict i = some (decide (TruePass H E a s piece t msg))
  badBand : ∀ i π, ¬ c.At t.roles (roleOf i) → c.At t.roles (roleOf i.rev) → t.band i = some π →
    ∃ h, t.topHeard i = some h ∧ π = bandOf (trueShared H E a s piece t msg) (both i (trueTop H E a s piece t msg i) h) ∧
      members π ≤ 190
  badVerdict : ∀ i b, ¬ c.At t.roles (roleOf i) → c.At t.roles (roleOf i.rev) → t.verdict i = some b →
    ∃ f, t.topHeard i = some (trueTop H E a s piece t msg i.rev) ∧ t.fineHeard i = some f ∧
      b = decide (Accepts (trueShared H E a s piece t msg) (trueTop H E a s piece t msg)
        (both i (trueFine H E a s piece t msg i) f))

/-- The simulator's copy of an attempt, beside the lazy parties' attempt and what the online game showed for it. -/
structure ARel (t t' : AttemptRec M) (o : Option Shown) : Prop where
  roles : t'.roles = t.roles
  g : t'.g = t.g
  key : t'.key = t.key
  message : t'.message = t.message
  seen : t'.seen = t.seen
  band : t'.band = t.band
  verdict : t'.verdict = t.verdict
  stopped : t'.stopped = t.stopped
  offJ : ∀ K, K ≠ t.hidden c → t'.X K = t.X K ∧ t'.u K = t.u K
  omega : ∀ k, (t'.own k).2 = (t.own k).2
  ownOff : ∀ k, pieceOf k ≠ t.hidden c → t'.own k = t.own k ∧ t'.tag k = t.tag k
  heardBad : ∀ i, c.At t.roles (roleOf i.rev) → t'.topHeard i = t.topHeard i ∧ t'.fineHeard i = t.fineHeard i
  heardNone : ∀ i, (t'.topHeard i = none ↔ t.topHeard i = none) ∧ (t'.fineHeard i = none ↔ t.fineHeard i = none)
  settled : Settled c t → ∃ msg, o = some (shownT H E a s piece t msg c).1 ∧ SetInv H E c a s piece t msg ∧
    t'.own = t.own ∧ t'.tag = t.tag
  unsettled : ¬ Settled c t → o = none ∧ Open c t ∧ (t.hidden c ≠ 2 → t'.maskedW1 = t.maskedW1) ∧
    ∀ i, t.topHeard i = none ∧ t.fineHeard i = none ∧ t.band i = none ∧ t.verdict i = none

/-- **The invariant of the coupling**, between the lazy parties' state and the simulator's with the online log. -/
structure CInv (u : State M × Extra M) (v : SimState M × Log) : Prop where
  log : v.2 = u.1.log
  table : v.1.st.table = u.1.table
  len : v.1.st.attempts.length = u.1.attempts.length
  rel : ∀ (j : ℕ) (t t' : AttemptRec M), u.1.attempts[j]? = some t → v.1.st.attempts[j]? = some t' →
    ARel H E c a s piece t t' (v.1.online j)
  past : ∀ j, u.1.attempts.length ≤ j → v.1.online j = none

theorem cinv_start : CInv (M := M) H E c a s piece (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩) (simStart, []) :=
  ⟨rfl, rfl, rfl, fun j t t' h => by simp at h, fun _ _ => rfl⟩
end Inv
end Nunatak.Band.Protocol
