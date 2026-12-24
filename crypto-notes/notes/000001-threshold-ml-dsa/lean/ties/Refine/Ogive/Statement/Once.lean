import Refine.Ogive.Statement.Blocks
import Refine.Ogive.Statement.Chain
import Refine.Ogive.Statement.Lists
import Refine.Ogive.Statement.Stage
/-! # Single use in the life of a keeper

These claims speak of one keeper in the specification. An attempt is named by its pool and its index, and a kit by its pool and its
number. That two names mean two nonces rests on Making, which forms the links of a pool on its pid, and on the hash. In all forms the
places after a called one return to the stock after a test, so one nonce can meet many challenges, and in the form slots its part
leaves under a pad at each test that gives the flag 1 while a slot is left. That these tests and parts stay hidden rests on the tests in Frees and on the hash. That an approval
serves one list rests on the caller, and that a helper's answer needs an approver's reply rests on the hash. The claims are written
for any function in the place of the hash of FIPS 204 (Shake), and Main proves them at SHAKE256. -/
noncomputable section
namespace Refine.Ogive
open Common
variable [Shake] (φ : Fns)

def Attempt.id (a : Attempt) : Bytes × ℕ := (a.pool, a.j)
def Block.ids (y : Block) : List (Bytes × ℕ) := upTo y.count fun m => (y.pool, y.first + m)
/-- The attempts of a list that can still be tested or freed. After Release these are the places after the called one. -/
def Listing.ids (l : Listing) : List (Bytes × ℕ) :=
  (if l.last = .released then l.attempts.drop (l.stage.called + 1) else l.attempts).map Attempt.id
/-- The attempts in blocks, in the stock and in lists that can still be tested or freed. -/
def Keeper.live (K : Keeper) : List (Bytes × ℕ) := K.blocks.flatMap Block.ids ++ K.free.map Attempt.id ++ K.lists.flatMap Listing.ids
/-- A call that changes a keeper. -/
inductive Move
  | keep (a : Pool) | forget (id : Bytes) | close (id : Bytes) | dropBlocks | commit (b : Bytes) | «open» (b : Bytes) | take (b : Bytes)
  | list (b did gid : Bytes) (i S : ℕ) (ctx msg : Bytes) | help (b : Bytes) | decline (b : Bytes)
  | score (b : Bytes) | release (b : Bytes) | reclaim (b : Bytes) | flags (b : Bytes) | call (b : Bytes)
namespace Keeper
variable (K : Keeper)
def move : Move → Keeper
  | .keep a => (K.keep a).1 | .forget id => K.forget id | .close id => K.close id | .dropBlocks => K.dropBlocks
  | .commit b => (K.commit φ b).1 | .open b => (K.open φ b).1 | .take b => (K.take φ b).1
  | .list b did gid i S ctx msg => (K.list φ b did gid i S ctx msg).1 | .help b => (K.help φ b).1 | .decline b => (K.decline b).1
  | .score b => (K.score φ b).1 | .release b => (K.release φ b).1 | .reclaim b => (K.reclaim b).1
  | .flags b => (K.flags φ b).1 | .call b => (K.call b).1
/-- The open list that a request names. -/
def listOf (b : Bytes) : Option Listing := (takeOut K.lists (·.id = b.take 16)).map (·.1)
/-- The attempts that a Commit draws, once (B0) has passed. -/
def drawn : Move → List (Bytes × ℕ)
  | .commit b => if (K.admits b).isOk then upTo (num b 18 1) fun m => (b.take 16, num b 16 2 + m) else []
  | _ => []
/-- The list and the place in it that a Release or a Call names, if the step passes. -/
def calls : Move → Option (Listing × ℕ)
  | .release b => if (K.release φ b).2.isOk then (K.listOf b).map fun l => (l, l.stage.places[num b 16 1 - 1]!) else none
  | .call b => if (K.call b).2.isOk then (K.listOf b).map (·, num b 16 1) else none
  | _ => none
/-- The called attempt, and the attempts of its list up to it. -/
def called (m : Move) : List (Bytes × ℕ) := ((K.calls φ m).map fun y => (y.1.attempts[y.2]!).id).toList
def spent (m : Move) : List (Bytes × ℕ) := (K.calls φ m).elim [] fun y => (y.1.attempts.take (y.2 + 1)).map Attempt.id
/-- The kits that a Score takes, if it passes: one for each place of the new stage of the list that it puts back. -/
def kitsTaken : Move → List (Bytes × ℕ)
  | .score b => if (K.score φ b).2.isOk then (K.score φ b).1.lists.getLast?.elim [] fun l =>
      upTo l.stage.places.length fun k => (l.pool, num b 17 2 + k) else []
  | _ => []
/-- All that f notes along a list of calls. -/
def along (f : Keeper → Move → List (Bytes × ℕ)) : Keeper → List Move → List (Bytes × ℕ)
  | _, [] => []
  | K, m :: rest => f K m ++ along f (K.move φ m) rest
end Keeper
/-- In any list of calls on a new keeper, where pools come with no link key, as Making gives them, no attempt is drawn twice, no
attempt is called twice and no kit serves twice. At the end each live attempt lies in one place, and none lay at or before a called
place. One more call makes no attempt live but those that it draws, so a dropped attempt stays spent. -/
def Once : Prop := ∀ φ s (ms : List Move), (∀ a, .keep a ∈ ms → a.link = none) →
  let K := ms.foldl (Keeper.move φ) (.new s)
  (Keeper.along φ Keeper.drawn (.new s) ms).Nodup ∧ (Keeper.along φ (Keeper.called φ) (.new s) ms).Nodup ∧
  (Keeper.along φ (Keeper.kitsTaken φ) (.new s) ms).Nodup ∧ K.live.Nodup ∧
  List.Disjoint K.live (Keeper.along φ (Keeper.spent φ) (.new s) ms) ∧
  ∀ m, (K.move φ m).live ⊆ K.live ++ K.drawn m
/-- An attempt becomes free by a Take that passes on the opened block that holds it, or after the called place by a Reclaim on the own seal or by a Call on a place whose body
left with the flag 1 and on its showing. -/
def Frees : Prop := ∀ φ (K : Keeper) m, ∀ a ∈ (K.move φ m).free, a ∈ K.free ∨
  (∃ b, m = .take b ∧ ∃ y ∈ K.blocks, y.opened.isSome ∧ a.id ∈ y.ids ∧ y.pool = (readHead b).1 ∧ y.first = (readHead b).2.1 ∧
    (K.take φ b).2 = .ok ()) ∨
  ∃ b, ∃ l ∈ K.listOf b,
  (m = .reclaim b ∧ l.last = .released ∧ b.drop 16 = l.stage.sealed ∧ a ∈ l.attempts.drop (l.stage.called + 1)) ∨
  (m = .call b ∧ (∃ y ∈ l.chain.places, y.k = num b 16 1 ∧ y.sent ∧ y.flag ∧ y.shown = b.drop 17) ∧ a ∈ l.attempts.drop (num b 16 1 + 1))
/-- Each open list has the mu of a List on an approval of this description, key, party, set, context and message, or of a help whose request names T
approvers in the set other than the party, and its attempts are those of this set. -/
def Approved : Prop := ∀ φ s (ms : List Move), ∀ l ∈ (ms.foldl (Keeper.move φ) (.new s)).lists,
  (∃ b S ctx msg, .list b s.g.did s.g.gid s.i S ctx msg ∈ ms ∧ l.mu = muOf s.g.tr ctx msg ∧ ∀ a ∈ l.attempts, a.set = S) ∨
  ∃ b x, .help b ∈ ms ∧ readList b = .ok x ∧ ¬ has x.approvers s.i ∧ size x.approvers = s.g.τ.T ∧ l.mu = muOf s.g.tr x.ctx x.msg ∧
    (∀ j, has x.approvers j → has x.set j) ∧ ∀ a ∈ l.attempts, a.set = x.set
end Refine.Ogive
