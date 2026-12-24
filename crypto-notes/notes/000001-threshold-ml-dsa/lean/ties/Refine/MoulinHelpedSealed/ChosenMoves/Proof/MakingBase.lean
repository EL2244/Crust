import Refine.MoulinHelpedSealed.ChosenMoves.Proof.RepliesMore
import Refine.MoulinHelpedSealed.Keys.Proof.Making
/-! # Key generation: the committee, the seating and the outer tests -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Helped (Here afterFirst keyIn ChannelIs placeOf blockAt partyList CommitteeIs)
open Refine.Helped.ShutKey (Place InnerAt Shown keyAfter greeting)
open Refine.Helped.Shut (bareCh)
open Refine.Helped.Key (keepAt moveSent passed after24 after28)
open MoulinHelped.Sealed.OnBytes (taggers unframe Listing Mark)
open Aeneas.Std.WP
open Refine.HelpedLayer (Waits Tested Wrapped Cuts digest closedBytes Leaves Octets)
open Refine.MoulinHelpedSealed.Keys (Fails outer getD_nats points_of isStored blocks_of zip_map pointsOf)
open Refine.MoulinHelpedSealed.Keys.Machine (piece_at list_all ofFn_blockAt lookup_self)
variable {G : Setup} {α : Type}

namespace Machine
variable {M : Machine G} {b : Wallet G} {a : Held G} {H : Here G} {y : Bytes}
/-- The members in a row. -/
abbrev all (M : Machine G) : List (Party G) := (G.members M.home).sort (· ≤ ·)
theorem claims (hS : M.Ok) (R : HelpedLayer.Reading G) (i keys hedge) : HelpedLayer.PartyClaim R i keys hedge :=
  HelpedLayer.party_claim hS.wide R i keys hedge
theorem taggers_all {t : MoulinHelped.Task G} (h : t = .keygen M.home) (d) : taggers t d = G.members M.home := by subst h; unfold taggers; split <;> rfl
/-- The channel seats all members under the keys that it holds. -/
theorem seated {c : channel.Channel} {e} (ch : ChannelIs .live e 0 (bareCh c) H) (ht : H.l.task = .keygen M.home) (hp : H.l.party = M.i)
    {R : HelpedLayer.Reading G} (hR : R.number = G.point) {keys : Party G → Dig}
    (hk : ∀ j ∈ G.members M.home, blockAt 64 (M.all.idxOf j) (bytes (show Octets from c.pair_keys).val) = List.ofFn (keys j)) :
    HelpedLayer.Seated R c M.all [] M.i keys := by
  have g := ch.group; have mem := ch.member; have me := ch.me; have ln := ((if_pos rfl).mp ch.keys).1
  rw [ht] at g mem me ln; rw [list_all] at mem ln; rw [hp] at mem me
  have few := g.sound.size_le
  rw [list_all] at few
  refine ⟨by simpa using (Finset.sortedLT_sort _).pairwise, by simpa using few, g.old, ⟨g.new, g.joining.trans (by simp [Task.receiverList, Task.receivers])⟩,
    ⟨fun _ _ => by rw [hR], nofun⟩, ?_, ?_⟩
  · rw [List.append_nil, show c.me.val = M.all.idxOf M.i from me.trans (by rw [if_neg nofun, placeOf, list_all]), List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem mem),
      List.getElem_idxOf]
  · have ln' : (bytes (show Octets from c.pair_keys).val).length = 64 * M.all.length := by rw [Rust.bytes_length]; exact ln
    rw [List.append_nil, ← List.flatMap_congr fun j m => hk j ((mem_sort _).1 m), flat_places (sort_nodup ..) fun p => blockAt 64 p _]
    conv_lhs => rw [← blocks_flat _ _ ln']
    exact List.flatMap_congr fun p m => ofFn_blockAt (by have := List.mem_range.1 m; rw [ln']; omega)
/-- The keys that a channel holds. -/
def heldBy (M : Machine G) (c : channel.Channel) (j : Party G) : Dig := block 64 (bytes (show Octets from c.pair_keys).val) (M.all.idxOf j)
theorem seated_held {c : channel.Channel} {e} (ch : ChannelIs .live e 0 (bareCh c) H) (ht : H.l.task = .keygen M.home) (hp : H.l.party = M.i)
    {R : HelpedLayer.Reading G} (hR : R.number = G.point) : HelpedLayer.Seated R c M.all [] M.i (M.heldBy c) :=
  seated ch ht hp hR fun j m => (ofFn_blockAt (by
    have ln := ((if_pos rfl).mp ch.keys).1
    rw [ht, list_all] at ln
    have : M.all.idxOf j < ((G.members M.home).sort (· ≤ ·)).length := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 m)
    rw [Rust.bytes_length, show (show Octets from c.pair_keys).val.length = _ from ln]; omega)).symm
/-- The keys as the channel lists them after the first reply. -/
def listed (M : Machine G) (b : Wallet G) (κ : Ring G) (j : Party G) : Dig := if j = M.i then 0 else M.keyAt b j (κ j)
theorem seated_listed {c : channel.Channel} {e} (ch : ChannelIs .live e 0 (bareCh c) H) (ht : H.l.task = .keygen M.home) (s : M.Standing b a H) (d : a.proc.depth ≠ 0)
    {R : HelpedLayer.Reading G} (hR : R.number = G.point) : HelpedLayer.Seated R c M.all [] M.i (M.listed b a.ring) :=
  seated ch ht s.party hR fun j m => by
    have pl (k) : placeOf H.l.task k = M.all.idxOf k := by rw [ht, placeOf, list_all]
    unfold listed; split
    · next u => rw [u, ← pl, ← s.party]; exact (ch.own rfl (s.party ▸ s.self)).trans (by simp)
    · next u =>
      have k := (s.begun d).2.2 j m u
      rw [← k, ← pl]
      exact ((if_pos rfl).mp ch.keys).2 j (by rw [ht, list_all]; exact (mem_sort _).2 m) (s.party ▸ u) (by rw [k]; simp)
theorem take_layer (h : a.proc.t = .keygen M.home) (armed x) : a.take M.i M.W armed (.layer x) = match x with
    | .reply r handed tags sum list own => if a.proc.live ∧ a.proc.waits then a.reply M.i M.W r handed tags sum list own else pure none
    | .drop => if a.proc.live ∧ (a.proc.depth = 0 ∨ a.proc.waits) then a.drop else pure none
    | _ => pure none := (if_neg (by rw [h]; nofun)).trans (by cases x <;> rfl)
/-- A key generation takes replies alone. -/
theorem takes_other (s : M.Standing b a H) (armed) {y : Feed} (h : ∀ z, y ≠ .reply z) : M.takes b armed a y = none := by
  have e : a.reads M.i M.W y = pure (.layer .pass) := (if_neg (by rw [s.task]; nofun)).trans (by cases y <;> first | exact (h _ rfl).elim | rfl)
  rw [takes, e, Hop.eval_pure, take_layer s.task]; rfl
/-- No step of a key generation erases a batch. -/
theorem never_falls (h : a.proc.t = .keygen M.home) (y : Feed) (w) : a.falls M.i M.W (Hop.eval (M.asks b) (a.reads M.i M.W y)) w = false := by
  unfold Seat.reads
  dsimp only
  rw [if_neg (by rw [h]; nofun), Hop.eval_pure]
  cases y <;> dsimp only <;> repeat' split
  all_goals rfl
theorem greet_bad (hS : M.Ok) (hz : M.Listed a.about.1 M.home) {u x} {list : Listing G} {own} (h : list M.i ≠ (M.beneath b a).point (.hash (.part own))) :
    Hop.eval (M.asks b) (a.greet M.i M.W u x list own) = some (.nothing, { a with proc.live := false }, none) := by
  unfold Seat.greet
  rw [Hop.eval_bind]
  refine (congrArg _ (if_pos (.inl ?_))).trans rfl
  rw [show Hop.eval (M.asks b) (wish _) = M.asks b _ from rfl, (further G M b).1]
  exact fun e => h (e.trans (point_spot hS hz _ _ _ (.hash (.part own)) trivial).symm)
theorem reply_bad (hS : M.Ok) (hz : M.Listed a.about.1 M.home) (pl : a.ring.new = ∅) (ht : a.proc.t = .keygen M.home) {r u tags sum} {list : Listing G} {own}
    (h : list M.i ≠ (M.beneath b a).point (.hash (.part own)) ∨ 2 ≤ a.proc.depth ∧ sum ≠ (M.beneath b a).dueAt a.proc) :
    Hop.eval (M.asks b) (a.reply M.i M.W r u tags sum list own) = some (.nothing, { a with proc.live := false }, none) := by
  have tg (d) : tagging a.proc.t d = taggers a.proc.t d := by rw [ht]; rfl
  unfold Seat.reply
  dsimp only
  rw [Hop.eval_bind, eval_old hS hz pl [] [] (fair_want (by rfl))]
  by_cases c : list M.i ≠ (M.beneath b a).point (.hash (.part own))
  · exact (congrArg _ (if_pos c)).trans rfl
  obtain ⟨d, e⟩ := h.resolve_left c
  refine (congrArg _ (if_neg c)).trans ?_
  rw [if_neg (show ¬ a.proc.depth = 1 by omega), Hop.eval_bind]
  refine (congrArg _ (if_pos ?_)).trans rfl
  cases sum with
  | none => exact Bool.false_ne_true
  | some x =>
    rw [Fixed.dueAt, if_neg (by omega)] at e
    rw [Option.elim_some, eval_old hS hz pl [] [] (fair_want (by rfl)), tg]
    show ¬ (M.beneath b a).asks (.due ..) = true
    rw [Fixed.asks_due]; simpa using e
theorem takes_fails (s : M.Standing b a H) (armed) (f : Fails (M.beneath b a) a.proc y) :
    M.takes b armed a (.reply y) = some (.nothing, { a with proc.live := false }, none) := by
  have tg (d) : tagging a.proc.t d = taggers a.proc.t d := by rw [s.task]; rfl
  have dr : Hop.eval (M.asks b) (a.take M.i M.W armed (.layer .drop)) = some (.nothing, { a with proc.live := false }, none) := by
    rw [take_layer s.task]
    exact (congrArg _ (if_pos ⟨s.live, (eq_or_ne _ _).imp id s.waits⟩)).trans rfl
  unfold takes Seat.reads
  dsimp only
  rw [if_neg (by rw [s.task]; nofun), Hop.eval_pure, show everyone a.proc.t = taggers a.proc.t a.proc.depth by rw [s.task]; exact (union_empty _).trans (by unfold taggers; split <;> rfl), placed_key s.task]
  rcases f with c | ⟨c, bad⟩
  · rw [if_pos c]; exact dr
  rw [if_neg c]
  by_cases z : a.proc.depth = 0
  · rw [if_pos z]
    split
    swap; · exact dr
    rename_i hc
    have ev : everyone a.proc.t = taggers a.proc.t a.proc.depth := by rw [s.task, z]; exact union_empty _
    have bad' := bad.resolve_right (by rw [Fixed.due_none.2 (by omega)]; simp [z])
    refine (congrArg _ (if_pos ⟨s.live, z, by rw [s.task]; nofun, hc, by rw [ev, placed_key s.task]⟩)).trans (greet_bad s.suits s.listed ?_)
    rw [if_pos (show a.proc.depth ≤ 1 by omega)] at bad' ⊢
    rwa [List.take_zero, List.append_nil] at bad'
  rw [if_neg z, if_neg (c := Departs M.i a.proc.t ∧ _) fun u => by have := u.1.1; rw [s.task] at this; cases this]
  split
  swap; · exact dr
  rw [take_layer s.task]
  refine (congrArg _ (if_pos ⟨s.live, s.waits z⟩)).trans (reply_bad s.suits s.listed s.plain s.task (bad.imp id fun e => ⟨?_, e⟩))
  by_contra u
  exact e (by rw [if_pos (if_pos (by omega)), Fixed.due_none.2 (by omega)])
end Machine
end Refine.MoulinHelpedSealed.ChosenMoves
