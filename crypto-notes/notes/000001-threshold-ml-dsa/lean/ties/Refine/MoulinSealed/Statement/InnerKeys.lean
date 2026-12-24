import Refine.MoulinSealed.Statement.Party
/-! # Key generation and resharing: the hash moves on, and a failure lasts

These claims read the inner rounds themselves. They speak of calls that return. -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_majority
variable {G : Setup} (R : Reading G) (i : Party G) (keys : Party G → Dig) (hedge : Dig)

/-- The round grows by one, and the hash takes in the common part and the list. The first reply names the session from the task and
the first piece of its common part, and the first hash begins there. -/
def Moves (t : committee.Task) (ch ch' : channel.Channel) (inner list : Bytes) : Prop := letI := R.X.ext
  ch'.round.val = ch.round.val + 1 ∧
  (if ch.round.val = 1 then ∃ nonces, FirstPiece ch inner nonces ∧ t.session nonces = .ok ch'.session else ch'.session = ch.session) ∧
  digest ch'.view = R.X.hashOf "view" [bytes (if ch.round.val = 1 then ch'.session else ch.view).val, (unframe inner).1, list]
/-- The channel waits for no reply. -/
def Ended (ch : channel.Channel) : Prop := ch.fields.val = []

structure InnerKeysClaim : Prop where
  /-- A round that passes moves the hash on, keeps the seating after the first reply, and names the share by the last hash. -/
  keyMoves : letI := R.X.ext; ∀ (s s' : sealed.party.KeyGen) olds news due (incoming : Slice U8) inner list z, Seated R s.inner.ch olds news i keys →
    R.listed = olds ++ news → Waits s.layer due → Tested R i keys hedge due (bytes incoming.val) (.inr (inner, list)) →
    s.round incoming = .ok (.Ok z, s') → Moves R s.inner.task s.inner.ch s'.inner.ch inner list ∧ s'.inner.task = s.inner.task ∧
      (s.inner.ch.round.val ≠ 1 → Seated R s'.inner.ch olds news i keys) ∧ ∀ x m, z = .Done x m → x.public.name = s'.inner.ch.view
  /-- Each abort, of the layer or of the inner round, ends the session. -/
  keyEnds : letI := R.X.ext; ∀ (s s' : sealed.party.KeyGen) incoming a, s.round incoming = .ok (.Err a, s') → Ended s'.inner.ch
  /-- An ended session refuses each later reply, and stays ended. -/
  keyStays : letI := R.X.ext; ∀ (s : sealed.party.KeyGen) incoming, Ended s.inner.ch →
    (∀ r s', s.round incoming = .ok (r, s') → ∃ a, r = .Err a) ∧ (∀ r, s.confirm incoming = .ok r → ∃ a, r = .Err a) ∧
    (∀ seed, s.inner.round incoming seed = .ok (.Err .OutOfTurn, { s.inner with ch := closed s.inner.ch })) ∧ s.inner.confirm incoming = .ok (.Err .OutOfTurn)
  /-- The same in a resharing, where an old party ends with its last message, which empties the pair keys of the run and the sum of tags, so that no seating follows it. -/
  moveMoves : letI := R.X.ext; ∀ (s s' : sealed.party.Reshare) olds news due (incoming : Slice U8) inner list z, Seated R s.inner.ch olds news i keys →
    R.listed = olds ++ news → Waits s.layer due → Tested R i keys hedge due (bytes incoming.val) (.inr (inner, list)) →
    s.round incoming = .ok (.Ok z, s') → Moves R s.inner.task s.inner.ch s'.inner.ch inner list ∧ s'.inner.task = s.inner.task ∧
      (s.inner.ch.round.val ≠ 1 → (∀ m, z ≠ .Done none m) → Seated R s'.inner.ch olds news i keys) ∧
      ∀ m, z = .Done none m → Ended s'.inner.ch ∧ s' = left s'.inner s'.layer
  /-- Each abort ends the resharing. -/
  moveEnds : letI := R.X.ext; ∀ (s s' : sealed.party.Reshare) incoming a, s.round incoming = .ok (.Err a, s') → Ended s'.inner.ch
  /-- An ended resharing refuses each later reply. -/
  moveStays : letI := R.X.ext; ∀ (s : sealed.party.Reshare) incoming, Ended s.inner.ch →
    (∀ r s', s.round incoming = .ok (r, s') → ∃ a, r = .Err a) ∧ (∀ r, s.confirm incoming = .ok r → ∃ a, r = .Err a) ∧
    s.inner.round incoming = .ok (.Err .OutOfTurn, { s.inner with ch := closed s.inner.ch }) ∧ s.inner.confirm incoming = .ok (.Err .OutOfTurn)
end Refine.MoulinSealed
