import Refine.ChainDesk.Properties
/-! # Runs of the rules in the specification -/
noncomputable section
namespace Refine.ChainDesk.Witness
open Classical Refine.ChainStreams.Spec Refine.ChainDesk.Spec
open Common (Bytes)

variable {P : Type} [LinearOrder P] {a b c d : P}

/-- Four voters, who are also the parties, at height 0. -/
def four (a b c d : P) : Chain P := ⟨0, none, [a, b, c, d], [a, b, c, d], []⟩
def block (view : ℕ) (x : Bytes) : Told := toLex (view, toLex (1, x))
def fresh : Heard P := ⟨[], [], [], 10, 100⟩
def once (x : Bytes) : Heard P := ⟨[(block 1 x, ⟨[(1, 7)], none, false⟩)], [(1, 1)], [], 10, 100⟩
def twice (x : Bytes) (lacks : Option Bool) : Heard P :=
  ⟨[(block 1 x, ⟨[(1, 7), (2, 7)], lacks, true⟩)], [(1, 1), (2, 1)], [], 10, 100⟩

/-- One voter does not start a draw, and it cannot announce again in the view. The second voter does, and a late answer
of the store changes nothing. -/
theorem announces (h : a ≠ b) (x y : Bytes) :
    fresh.have (four a b c d) a (block 1 x) 7 = (once x, false, false) ∧
    (once x).have (four a b c d) a (block 1 y) 7 = (once x, false, false) ∧
    (once x).have (four a b c d) b (block 1 x) 7 = (twice x none, false, true) ∧
    (twice x none : Heard P).held (block 1 x) false = (twice x (some true), true) ∧
    (twice x (some false) : Heard P).held (block 1 x) false = (twice x (some false), false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Heard.have, Heard.held, Heard.change, Heard.makeRoom, Heard.own, fresh, once, twice, four, block, place, Told.height,
      Told.view, look, put, _root_.Consensus.Receipts.faults, List.findIdx?_cons, h]

/-- A head that party 1 may draw. -/
def holder (a : P) (n : Name) (x : Bytes) : Desk P :=
  { room := { me := a }, shelf := { pieces := [(n, ⟨x, 1, none⟩)], readers := [(n, {1}, 1)] } }

/-- Party 1 draws the head. Party 2 draws nothing, and its request waits. -/
theorem serves (h : a ≠ b) (g x : Bytes) (hx : x.length = 5) :
    ((holder d (toLex (0, g)) x).want (four a b c d) a (toLex (0, g)) ⟨0, 1, 0⟩ 0 0).sends =
      [(a, .chunk (toLex (0, g)) 5 0 x)] ∧
    ((holder d (toLex (0, g)) x).want (four a b c d) b (toLex (0, g)) ⟨0, 1, 0⟩ 0 0).sends = [] ∧
    ((holder d (toLex (0, g)) x).want (four a b c d) b (toLex (0, g)) ⟨0, 1, 0⟩ 0 0).room.parked =
      [(b, [(toLex (0, g), ⟨0, 1, 0⟩, 0)])] := by
  have : x.take 65536 = x := List.take_of_length_le (by omega)
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Desk.want, Desk.wait, Room.park, Room.waiting, Room.leave, holder, four, Spec.Shelf.Allowed, Spec.Shelf.ready,
      Name.IsShard, Name.piece, Name.kind, Name.as, place, look, put, List.findIdx?_cons, h, Streams.due, join, waits,
      Streams.serve, Streams.draw, Streams.mark, chunk, hx, this]

/-- A wanted fragment of a block. -/
def sought (a : P) (g : Bytes) : Slots P ℕ := ({} : Slots P ℕ).seek 0 [(toLex (a, toLex (13, g)), 0, 9)]

/-- A fragment goes to work and a second one waits. Shards from another slot change nothing. The own shards come back,
and the second fragment goes to work with them. -/
theorem slot (h : a ≠ b) (g x y : Bytes) :
    let s : Slots P ℕ := { sought a g with arrived := [(a, toLex (5, g), x), (b, toLex (5, g), y)] }
    let r := s.decode {} (four a b c d)
    r.2.map (fun j => (j.k, j.slot, j.shards)) = [(1, 1, 0)] ∧ r.1.arrived = [(b, toLex (5, g), y)] ∧
    ((r.1.back (toLex (5, g)) 0 7).decode {} (four a b c d)).2 = [] ∧
    ((r.1.back (toLex (5, g)) 1 7).decode {} (four a b c d)).2.map (fun j => (j.k, j.slot, j.shards)) = [(2, 1, 7)] := by
  simp [sought, Slots.seek, Slots.decode, Slots.hand, Slots.back, four, Spec.Shelf.committee, Name.IsShard, Name.piece,
    Name.kind, Name.as, Name.digest, place, look, put, List.findIdx?_cons, h]

/-- Party 1 waits for the fragment of a head, after one session has ended. -/
def waiter (a me : P) (g x : Bytes) : Desk P :=
  { room := { me, parked := [(a, [(toLex (8, g), ⟨0, 1, 0⟩, 0)])], turn := 1 }
    shelf := { pieces := [(toLex (0, g), ⟨x, 1, none⟩)], readers := [(toLex (8, g), {1}, 1)] } }

/-- A fragment from a job of the ended session is dropped, and one of the running session is served. -/
theorem late (g x y : Bytes) (hy : y.length = 5) :
    (waiter a d g x).made (four a b c d) a (toLex (0, g)) y 0 0 = waiter a d g x ∧
    ((waiter a d g x).made (four a b c d) a (toLex (0, g)) y 1 0).sends = [(a, .chunk (toLex (8, g)) 5 0 y)] := by
  have : y.take 65536 = y := List.take_of_length_le (by omega)
  refine ⟨if_pos ⟨by simp [Name.kind], by simp [waiter]⟩, ?_⟩
  simp [waiter, four, Desk.made, Desk.want, Desk.coded, Desk.next, Desk.again, Room.waiting, Room.leave,
    Spec.Shelf.fragment, Spec.Shelf.change, Spec.Shelf.Allowed, Spec.Shelf.ready, Name.IsShard, Name.shard, Name.piece,
    Name.kind, Name.as, place, look, put, erase, List.findIdx?_cons, Streams.due, join, waits, Streams.serve, Streams.draw,
    Streams.mark, chunk, hy, this]

/-- Three kept signatures with the body of the own one are a quorum of three, and not of four. -/
theorem quorum (x : Bytes) :
    let g : Gate P := { vouches := [(toLex (10, 1), x), (toLex (10, 2), x), (toLex (10, 3), x), (toLex (27, 1), x)] }
    g.quorum 10 (some x) 3 = some [(1, x, []), (2, x, []), (3, x, [])] ∧ g.quorum 10 (some x) 4 = none := by
  simp [Gate.quorum]

/-- A lacked block is wanted from its two announcers alone, and a block that the store has not yet answered for from none. -/
theorem needs (h : a < b) (hb : b < d) (g : ℕ → ℕ → ℕ) (x : Bytes) :
    Spec.gather d [] (blockNeeds g (four a b c d) (twice x (some true))) =
      [(toLex (a, toLex (13, x)), 2 ^ 64 - 2, g 4 7), (toLex (b, toLex (13, x)), 2 ^ 64 - 2, g 4 7)] ∧
    blockNeeds g (four a b c d) (twice x none) = [] := by
  have one : ∀ k, 1 ≤ k → k ≤ 128 → members {k} = [k] := by decide +kernel
  simp [Spec.gather, add, Need.streams, blockNeeds, twice, four, block, Told.view, Told.digest, one, look, put, Prod.Lex.lt_iff, h,
    ne_of_lt h, not_lt_of_gt h, ne_of_lt hb, ne_of_lt (h.trans hb)]

open Refine.ChainBoard.Spec (Session Place Dig Rules Fits Fields partOf maxPart rank)
theorem placed_one (a : Place) : placed (fun j => if j = 1 then some a else none) = [(1, a)] := by
  unfold placed
  rw [show List.range' 1 128 = 1 :: List.range' 2 127 from rfl, List.filterMap_cons]
  have : List.filterMap (fun j => (if j = 1 then some a else none).map (j, ·)) (List.range' 2 127) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro j hj
    have : j ≠ 1 := by have := (List.mem_range'_1.1 hj).1; omega
    simp [this]
  rw [this]; simp
def zero : Dig := fun _ => 0
def dealt : Bytes := [2, 0, 0, 0, 2, 0, 0, 0, 0, 0]
def owing : Place := { post := ⟨2, 10, zero⟩, owed := {2}, shown := some (4, zero) }
def showing (R : Rules) : Session :=
  { Session.start R 0 with stage := .bundles, since := 5, posts := fun j => if j = 1 then some owing else none }
/-- Under a constant hash, party 1 owes party 2 an empty part and shows its bundle. Party 2 gets the head and the bundle,
the test passes, and its receipt names party 1. -/
theorem bundled (st : varve.setup.Setup) (R : Rules) (n : R.n = 4) :
    ∃ (s : Spec.Shelf ℕ) (ts : List Test), Reached (fun _ _ => zero) st 2 (showing R) s ts ∧
      (s.reply st zero (showing R) 2).2.1 = .receipt (.bundles 1 2 {1} []) false := by
  have fits : Fits st owing.post (nums dealt) := by
    refine ⟨rfl, 0, [], [], ?_, .inl rfl, by simp⟩
    simp [Fields, Refine.Seed.Log.Short, Refine.Seed.Log.frame, dealt, nums, owing]
  have live : ¬ (¬ (showing R).Listed 2 ∨ (showing R).Done) := by
    simp [Session.Listed, Session.Done, showing, Session.start, n]
  have pl : placed (showing R).posts = [(1, owing)] := placed_one owing
  have r0 : Reached (P := ℕ) (fun _ _ => zero) st 2 (Session.start R 0) _ [] :=
    .opens (s := {}) (h := 0) (w := none) (by simp [Spec.Shelf.Sound]) (by simp) rfl rfl
  have r1 := Reached.final (c' := showing R) (h := 5) (w := none) r0 (.inr ⟨rfl, by simp [Session.start, showing, rank]⟩)
  have r2 := Reached.put (n := named 0 zero) (b := dealt) (since := 1) r1 (fun _ => rfl)
  have r3 := Reached.put (n := named 2 zero) (b := [0, 0, 0, 0]) (since := 1) r2 (fun _ => rfl)
  generalize e : Spec.Shelf.put _ (named 2 zero) [0, 0, 0, 0] 1 = s at r3
  have lt : named 0 zero < named 2 zero := by simp [named, Prod.Lex.lt_iff]
  have ne : named 0 zero ≠ named 2 zero := ne_of_lt lt
  have fin : ∀ (t : Spec.Shelf ℕ), (t.finalized st (showing R) 5 2 none).pieces = t.pieces ∧ (t.finalized st (showing R) 5 2 none).bundles = t.bundles := by
    intro t
    simp only [Spec.Shelf.finalized, pl]
    simp [showing, Session.start, rank, Spec.Shelf.grantHead, Spec.Shelf.grant]
  have op : ((({} : Spec.Shelf ℕ)).finalized st (Session.start R 0) 0 2 none).pieces = [] ∧
      ((({} : Spec.Shelf ℕ)).finalized st (Session.start R 0) 0 2 none).bundles = [] := by
    simp [Spec.Shelf.finalized, Session.start, rank, Spec.Shelf.forget]
  have p : s.pieces = [(named 0 zero, ⟨dealt, 1, none⟩), (named 2 zero, ⟨[0, 0, 0, 0], 1, none⟩)] ∧ s.bundles = [] := by
    subst e
    simp [Spec.Shelf.put, Spec.Shelf.Holds, fin, op, look, put, lt, ne, not_lt_of_gt lt]
  have h0 : s.head st owing.post = some dealt := by
    have : owing.post.digest = zero := rfl
    simp [Spec.Shelf.head, Spec.Shelf.bytes, this, p.1, look, Option.filter, fits]
  let t : Test := ⟨shown 1 1 zero, s.turn, [0, 0, 0, 0], dealt, {2}, maxPart st 2, 4⟩
  have tt : s.test st 1 (1, owing) = some t := by
    have e1 : owing.shown = some (4, zero) := rfl
    simp only [Spec.Shelf.test, e1, Option.bind_some, p.2, h0]
    simp [Spec.Shelf.bytes, p.1, look, ne, t, owing]
  have st' : (showing R).stage = .bundles := rfl
  have rd : (showing R).round = 1 := rfl
  have rp : s.reply st zero (showing R) 2 = ({ s with bundles := [(shown 1 1 zero, none)] }, (s.reply st zero (showing R) 2).2.1, [t]) := by
    simp [Spec.Shelf.reply, live, st', rd, pl, tt, p.2, put, t]
  have r4 := Reached.reply r3
  rw [rp] at r4
  have pass : t.Passes (fun _ => zero) ([[]].map nums) := by
    refine ⟨rfl, ?_, ?_⟩
    · simp [Fields, Refine.Seed.Log.Short, Refine.Seed.Log.frame, nums, t]
    · simp [t, nums, dealt, partOf]
  have r5 := Reached.passed (t := t) r4 (by simp) pass
  refine ⟨_, _, r5, ?_⟩
  have e1 : owing.shown = some (4, zero) := rfl
  simp [Spec.Shelf.reply, live, st', rd, pl, Spec.Shelf.unbundled, t, look, put, Spec.Shelf.tested, e1, Spec.Shelf.put, Spec.Shelf.renew, Spec.Shelf.change]
  split_ifs <;> simp [look, e1, List.filter_cons]
end Refine.ChainDesk.Witness
