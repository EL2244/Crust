import Refine.MoulinMajorityFull.Proof.AbsQuorum
import Refine.MoulinMajorityFull.Proof.LocalHere
import Rust.MoulinMajorityFull.Types.Link
/-! # The translated Link as the state of a run -/
open Common _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std moulin_majority_full
variable {G : Setup}

/-- Block p of a row of blocks of w bytes. -/
def blockAt (w p : ℕ) (row : Bytes) : Bytes := (row.drop (w * p)).take w
inductive Stage | early | shows | committed deriving DecidableEq
def modeOf (H : Here G) (s : Stage) : ℕ := if H.bare then 2 else if s = .shows then 1 else 0

structure LinkIs (x : link.Link) (H : Here G) (s : Stage) : Prop where
  (group : QuorumIs x.quorum.val H.l.task)
  (place : partyOfPlace H.l.task x.place.val = some H.l.party)
  (keys : ¬ H.bare → ∀ p j, partyOfPlace H.l.task p = some j → j ≠ H.l.party → H.keys j ≠ [] →
    blockAt 64 p (bytes x.keys.val.val) = H.keys j)
  (sid : H.l.n ≠ 0 → bytes x.rid.val = H.l.sid)
  (digest : H.l.n ≠ 0 → bytes x.digest.val = H.l.digest)
  (round : x.round.val + H.l.start = H.l.n + 1 ∨ s = .committed ∧ x.round.val + H.l.start = H.l.n + 2)
  (runs : s ≠ .committed → H.l.n ≠ 0 → ∀ p j, partyOfPlace H.l.task p = some j → j ∈ H.l.task.partners H.l.party →
    blockAt 64 p (bytes x.run_keys.val) = H.runs j)
  (erased : s = .committed → x.run_keys.val = [] ∧ x.seeds.val = [])
  (early : s = .early → x.seeds.val = [])
  (seeds : s = .shows → bytes x.seeds.val = H.seeds.flatten)
  (mode : x.mode.val = modeOf H s)
  (showing : s = .shows → H.l.task.attempts ≠ 0 ∧ H.l.n ≠ 0 ∧ H.l.runBelow.isLeft)

theorem LinkIs.round_eq {x : link.Link} {H : Here G} {s : Stage} (h : LinkIs x H s) (hl : s ≠ .committed) :
    x.round.val + H.l.start = H.l.n + 1 := h.round.resolve_right fun e => hl e.1
theorem LinkIs.taken_past {x : link.Link} {H : Here G} {s : Stage} (h : LinkIs x H s) (tk : ℕ) (p : List (Broadcast G)) :
    LinkIs x { H with l := { H.l with taken := tk }, past := p } s :=
  ⟨h.group, h.place, h.keys, h.sid, h.digest, h.round, h.runs, h.erased, h.early, h.seeds, h.mode, h.showing⟩
end Refine.MoulinMajorityFull
