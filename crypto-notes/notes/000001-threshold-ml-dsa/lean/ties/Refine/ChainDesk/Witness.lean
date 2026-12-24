import Refine.ChainDesk.Main
import Refine.ChainDesk.Witness.Rules
import Refine.ChainStreams.Witness
import Refine.ChainBoard.Witness.Run
/-! # Witnesses: the premises can be met, and the translated calls reach their ends

The outside calls are the stand-ins of Refine.ChainBoard.Witness, so these runs show nothing on hashes or signatures. -/
noncomputable section
namespace Refine.ChainDesk.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Classical
open Refine.ChainStreams Refine.ChainStreams.Spec Refine.ChainDesk.Spec
open Refine.ChainBoard (parties entry session Formed CallsAre)
open Refine.ChainBoard.Spec (Calls)
open Refine.ChainBoard.Witness (vec noRoots outside values calls_are four_set vec_val slice_val)
open Rust (bytes)

/-- Bytes as peers meet the premise on order, equality and clone. -/
theorem peers : Peers core.clone.CloneU8 core.cmp.OrdU8 :=
  { ChainStreams.Witness.lawful with eq := fun _ _ => by congr!, ne := fun p q => by by_cases h : p = q <;> simp [h] }

abbrev C := core.clone.CloneU8
abbrev O := core.cmp.OrdU8
def voters : desk.Chain U8 := ⟨0#u64, none, ⟨vec [0#u8, 1#u8, 2#u8, 3#u8]⟩, ⟨vec [0#u8, 1#u8, 2#u8, 3#u8]⟩, ⟨[]⟩⟩

/-- On the translated code, the first announcement of a block asks nothing, and the second one asks the store. -/
def Asks : Prop := Words64 → ∀ d : Digest, (do
  let h ← desk.heard.Heard.new C O 10#u64 100#usize
  let (first, h) ← desk.heard.Heard.have C O h voters 0#u8 (1#u64, 1#u64, d) 7#u32
  let (second, _) ← desk.heard.Heard.have C O h voters 1#u8 (1#u64, 1#u64, d) 7#u32
  ok (first.2, second.2)) ⦃ r => r = (false, true) ⦄

def posted : board.Post := ⟨1#u8, 10#u32, .repeat _ 0#u8⟩
def head : Slice U8 := (vec [2#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]).slice
def board' (st : varve.setup.Setup) (stage : board.Stage) (since : U64) (first : Option board.Place) : board.Session :=
  ⟨⟨st⟩, 1#u16, stage, since, 15#u128, vec [0#u8, 0#u8, 0#u8, 0#u8], vec [first, none, none, none], 0#u128, 0#u16, noRoots, none⟩

/-- A session opens, party 1 posts, and the stage of heads begins. Party 2 names no head and waits. Once it holds the
head, its receipt names party 1. Both states meet the premises of Truthful. -/
def Signs : Prop := Words64 → ∃ (_ : Ext) (H : Calls), CallsAre H ∧ ∃ hash st s s', hash 1 = H.part ∧
  let x := board' st .Heads 11#u64 (some ⟨posted, 0#u128, 0#u128, none, 0#u128⟩)
  Ran H C O hash 0 st 2#u16 x s [] ∧ Ran H C O hash 0 st 2#u16 x s' [] ∧ (toShelf s).Small ∧ (toShelf s').Small ∧
  desk.shelf.Shelf.reply C O s x 2#u16 ⦃ r => ∃ e, r.1.1 = .Receipt e true ∧ entry e = .heads 1 2 ∅ ∅ [] ⦄ ∧
  desk.shelf.Shelf.reply C O s' x 2#u16 ⦃ r => ∃ e, r.1.1 = .Receipt e false ∧ entry e = .heads 1 2 {1} ∅ [] ⦄

/-- A bound on fragments that meets the premise of Wants. -/
theorem bound : ∃ i : core.ops.function.Fn Unit (Usize × Usize) Usize, ∀ n most : Usize, i.call () (n, most) ⦃ x => x.val = most.val ⦄ :=
  ⟨⟨⟨⟨fun _ x => ok x.2⟩, fun f x => ok (x.2, f)⟩, fun _ x => ok x.2⟩, fun _ _ => by simp⟩

theorem stand_ins : ∃ (_ : Ext) (H : Calls), CallsAre H ∧ ∃ vk, ChainBoard.SetUp (ChainBoard.Witness.four vk) := by
  obtain ⟨vk, sk, _, _, -, -, hvk, -⟩ := Mldsa.Witness.keys_exist .MlDsa65
  exact ⟨outside true (Refine.Seed.Witness.standIn sk vk), _, calls_are true _, vk, four_set ⟨_, hvk⟩⟩

theorem asks : Asks := by
  intro w d
  obtain ⟨X, H, hH, -⟩ := stand_ins
  obtain ⟨new, calls⟩ := (Main.refines w H hH U8 C O peers).2.1
  have k : Known voters := ⟨by simp [voters], by simp [voters, alloc.vec.Vec.length], by simp [voters], by simp [voters]⟩
  have ch : toChain H voters = four 0#u8 1#u8 2#u8 3#u8 := by simp [toChain, voters, four]
  have n : voters.voters.val.length = (four 0#u8 1#u8 2#u8 3#u8).voters.length := by simp [voters, four, alloc.vec.Vec.length]
  have key : toKey ((1#u64, 1#u64, d) : U64 × U64 × Digest) = block 1 (bytes d.val) := rfl
  obtain ⟨a, -, b, -⟩ := announces (a := 0#u8) (b := 1#u8) (c := 2#u8) (d := 3#u8) (by decide) (bytes d.val) (bytes d.val)
  have g : (fresh : Heard U8).Good voters.voters.val.length := ⟨by simp [fresh], by simp [fresh, Rises], by simp [fresh],
    by simp [fresh, Heard.own], by simp [fresh], by simp [fresh]⟩
  refine spec_bind (new _ _) fun h e => ?_
  have e : toHeard h = fresh := e
  refine spec_bind ((calls h voters k (e ▸ g) (by simp [e, fresh, Heard.Small])).1 0#u8 _ 7#u32) fun ⟨r, h1⟩ e1 => ?_
  rw [e, ch, key, show (7#u32).val = 7 from rfl, a] at e1
  have g1 := Heard.have_good g (four 0#u8 1#u8 2#u8 3#u8) n.ge 0#u8 (block 1 (bytes d.val)) 7
  rw [a] at g1
  obtain ⟨e1, e1'⟩ := Prod.mk.inj e1
  simp only [uncurry_apply_pair]
  refine spec_bind ((calls h1 voters k (e1 ▸ g1) (by rw [e1]; simp [once, Heard.Small])).1 1#u8 _ 7#u32) fun ⟨r2, h2⟩ e2 => ?_
  rw [e1, ch, key, show (7#u32).val = 7 from rfl, b] at e2
  have e1' : r = (false, false) := e1'
  have e2' : r2 = (false, true) := (Prod.mk.inj e2).2
  simp [e1', e2']

theorem signs : Signs := by
  intro w
  obtain ⟨X, H, hH, vk, hs⟩ := stand_ins
  let hash : ℕ → List ℕ → ChainBoard.Spec.Dig := fun k => if k = 1 then H.part else fun _ => (ChainBoard.post posted).digest
  refine ⟨X, H, hH, hash, ChainBoard.Witness.four vk, ?_⟩
  set st := ChainBoard.Witness.four vk
  obtain ⟨new, calls, -⟩ := (Main.refines w H hH U8 C O peers).2.2.2.1
  have formed : ∀ g t a, Formed (board' st g t a) := fun _ _ _ =>
    ⟨hs, by simp [board', st, ChainBoard.Witness.four, alloc.vec.Vec.length],
      by simp [board', st, ChainBoard.Witness.four, alloc.vec.Vec.length], by simp [board']⟩
  have me : Party 2#u16 := by simp [Party]
  have small : ({} : Spec.Shelf U8).Small := by simp [Spec.Shelf.Small, Streams.entries]
  have small1 : ({ turn := 1 } : Spec.Shelf U8).Small := by simp [Spec.Shelf.Small, Streams.entries]
  set x := board' st .Heads 11#u64 (some ⟨posted, 0#u128, 0#u128, none, 0#u128⟩) with hx
  obtain ⟨s0, -, h0⟩ := spec_imp_exists new
  obtain ⟨e0, g0⟩ := h0 0
  have g1 : ({ turn := 1 } : Spec.Shelf U8).Good 0 := ⟨g0.maps, g0.short, g0.voted, g0.streams⟩
  obtain ⟨s1, r1, e1, -⟩ := spec_imp_exists (((calls 0 s0 (e0 ▸ g0) (e0 ▸ small)).2.2.2.2.2.2 _ (formed .Posts 10#u64 none)).1
    10#u64 2#u16 none me (by simp [board']))
  have e1 : toShelf s1 = { turn := 1 } := by
    rw [e1, e0]; simp [Spec.Shelf.finalized, session, board', ChainBoard.stage, ChainBoard.Spec.rank, Spec.Shelf.forget, Streams.forget]
  have ran1 : Ran H C O hash 0 st 2#u16 (board' st .Posts 10#u64 none) s1 [] :=
    .opens (e0 ▸ g0) (e0 ▸ small) (by simp [e0, Spec.Shelf.Sound]) (by simp) (formed ..) rfl rfl rfl rfl r1
  obtain ⟨s2, r2, e2, -⟩ := spec_imp_exists (((calls 0 s1 (e1 ▸ g1) (e1 ▸ small1)).2.2.2.2.2.2 x (formed ..)).1
    11#u64 2#u16 none me (by simp [hx, board']))
  have e2 : toShelf s2 = { turn := 1 } := by
    rw [e2, e1]; simp [Spec.Shelf.finalized, session, hx, board', ChainBoard.stage, ChainBoard.Spec.rank]
  have ran2 : Ran H C O hash 0 st 2#u16 x s2 [] := .final ran1 (e1 ▸ small1) (formed ..) rfl (by simp [hx, board'])
    (.inr ⟨rfl, by simp [session, hx, board', ChainBoard.stage, ChainBoard.Spec.rank]⟩) r2
  have short : Short head := by simp [Short, head, Slice.length, slice_val]
  obtain ⟨s3, r3, e3, g3⟩ := spec_imp_exists ((calls 0 s2 (e2 ▸ g1) (e2 ▸ small1)).2.2.1 (0#u8, posted.digest) head 1#u64 short)
  have nm : toName (0#u8, posted.digest) = named 0 (ChainBoard.post posted).digest := toName_named ..
  have g3 : (toShelf s3).Good 0 := e3 ▸ g3
  have e3 : toShelf s3 = { pieces := [(named 0 (ChainBoard.post posted).digest, ⟨bytes head.val, 1, none⟩)], turn := 1 } := by
    rw [e3, e2, nm]; simp [Spec.Shelf.put, Spec.Shelf.Holds, look, put]
  have small3 : (toShelf s3).Small := by simp [e3, Spec.Shelf.Small, Streams.entries]
  have live : ¬ (¬ (session H x).Listed (2#u16).val ∨ (session H x).Done) := by
    simp [ChainBoard.Spec.Session.Listed, ChainBoard.Spec.Session.Done, session, hx, board', ChainBoard.Spec.rulesOf, st,
      ChainBoard.Witness.four, ChainBoard.roots, noRoots, ChainBoard.Proof.mem_parties]
    decide
  have n4 : (session H x).rules.n = 4 := rfl
  have posts : ∀ j, (session H x).posts j = if j = 1 then some ⟨ChainBoard.post posted, ∅, ∅, none, ∅⟩ else none := by
    intro j
    rcases j with _ | _ | _ | _ | _ | j <;> simp [session, hx, board', ChainBoard.places, ChainBoard.place]
  have those : ∀ p, (session H x).those p = if p ⟨ChainBoard.post posted, ∅, ∅, none, ∅⟩ then {1} else ∅ := by
    intro p
    generalize (⟨ChainBoard.post posted, ∅, ∅, none, ∅⟩ : ChainBoard.Spec.Place) = z at posts
    ext j
    simp only [ChainBoard.Spec.Session.those, n4, posts, Finset.mem_filter, Finset.mem_Icc]
    by_cases q : j = 1 <;> by_cases q' : p z <;> simp [q, q']
  have bound : (session H x).bound = ∅ := by
    simp [ChainBoard.Spec.Session.bound, those, ChainBoard.Spec.BoundStep, ChainBoard.post, posted]
  have placed' : ∀ y, y ∈ placed (session H x).posts ↔ y = (1, ⟨ChainBoard.post posted, ∅, ∅, none, ∅⟩) := by
    rintro ⟨j, a⟩
    simp only [placed, posts, List.mem_filterMap, List.mem_range'_1]
    constructor
    · rintro ⟨i, -, e⟩
      by_cases q : i = 1
      · simpa [q, eq_comm] using e
      · simp [q] at e
    · rintro ⟨⟩
      exact ⟨1, by omega, rfl⟩
  have receipt : ∀ (r : desk.shelf.Reply) e b, toReply r = .receipt e b → ∃ e', r = .Receipt e' b ∧ entry e' = e := by
    intro r e b h
    cases r <;> simp only [toReply, Reply.receipt.injEq, reduceCtorEq] at h
    exact ⟨_, by rw [h.2], h.1⟩
  have stage : (session H x).stage = .heads := rfl
  have round : (session H x).round = 1 := rfl
  have fits : ChainBoard.Spec.Fits st (ChainBoard.post posted) (Rust.nats head.val) := by
    refine ⟨by simp [head, slice_val, posted, ChainBoard.post], 0, [], [], ?_, .inl rfl, by simp⟩
    simp [ChainBoard.Spec.Fields, Refine.Seed.Log.Short, Refine.Seed.Log.frame, head, slice_val, posted, ChainBoard.post, Rust.nats]
  have none' : ChainBoard.Spec.partOf (Rust.nats head.val) 2 = none := by simp [ChainBoard.Spec.partOf, head, slice_val]
  refine ⟨s2, s3, rfl, ran2, .put ran2 (e2 ▸ small1) short (fun _ => nm) r3, e2 ▸ small1, small3, ?_, ?_⟩
  · refine spec_mono (((calls 0 s2 (e2 ▸ g1) (e2 ▸ small1)).2.2.2.2.2.2 x (formed ..)).2 2#u16) fun r ⟨_, h, _⟩ => receipt _ _ _ ?_
    rw [h, e2, Spec.Shelf.reply, if_neg live]
    simp [stage, round, those, bound, placed', Spec.Shelf.head, Spec.Shelf.bytes, Spec.Shelf.Lacks, Spec.Shelf.part,
      Spec.Shelf.Holds]
  · refine spec_mono (((calls 0 s3 g3 small3).2.2.2.2.2.2 x (formed ..)).2 2#u16)
      fun r ⟨_, h, _⟩ => receipt _ _ _ ?_
    have es : x.setup.val = st := rfl
    rw [h, e3, Spec.Shelf.reply, if_neg live]
    simp [stage, round, those, bound, placed', Spec.Shelf.head, Spec.Shelf.bytes, Spec.Shelf.Lacks, Spec.Shelf.part, look,
      es, fits, none', Option.filter]
end Refine.ChainDesk.Witness
