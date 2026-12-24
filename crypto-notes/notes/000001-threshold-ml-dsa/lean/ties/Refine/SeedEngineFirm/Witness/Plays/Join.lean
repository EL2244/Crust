import Refine.SeedEngineFirm.Witness.Plays.Facts
import Refine.SeedEngineFirm.Witness.Keys.Crews
import Refine.SeedEngineFirm.Proof.Honest.Pair.Codes
/-! # Holder 0 and the coordinator pass Join -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Plays
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word vec vec_val word_val most)
open Common (Bytes)
open Met.Plans Honest
open seed_engine.firm.crew (Crew)
open seed_engine.run.firm (Phase)
variable {aes : Cipher} {k : keys.Keys} {c : Crew} {id g : Bytes} {key : Bytes × Bytes}

/-- The keys of holder 0, and its state in the batch with the name id. -/
def Mine (k : keys.Keys) : Prop := k.me.val = 0 ∧ k.terms = four ∧ k.«seal» = none
def st (k : keys.Keys) (c : Crew) (id : Bytes) (key : Bytes × Bytes) (g : Bytes) (stage : run.Stage) (done : ℕ) (mem : Mem) (lists : Bytes)
    (phase : Phase) (views sent : List Bytes) (passed : List Bool) (t : Option Tally) (works : List Work) : Member :=
  ⟨⟨⟨B, 0, bytes k.«name».val, id, g, stage, done, mem, none, [], none, [], lists, [[], [], [], []], none, .replicate 32 0⟩, [], []⟩,
    some c, phase, views, sent, passed, key, t, works, [], none⟩
def desk (g : Bytes) (next : Option ℕ) (publics : ℕ → Vec) (views : List Bytes) (log : List (List Bytes)) (commits : List Bytes)
    (passed : Option Bool) : Desk := ⟨⟨g, next, publics⟩, views, log, commits, passed, []⟩
def nothing : Mem := ⟨fun _ => .none, fun _ => .none, fun _ => .none, fun _ => .none, []⟩
theorem Mine.on (h : Mine k) : k.me.val = 0 ∧ k.terms = B.terms ∧ printOf k = none := ⟨h.1, h.2.1, by rw [printOf, h.2.2]; rfl⟩

/-! ## Entries -/
/-- An entry with the element a, and the commits on e by holder 0 and on d by the others. -/
def IsEntry (a : K) (e : Bytes) : Prop := ∃ salt : Bytes, salt.length = 32 ∧ e = kBytes a ++ salt
def commits (label g e d : Bytes) : List Bytes := [commitOf label g 0 e, commitOf label g 1 d, commitOf label g 2 d, commitOf label g 3 d]
theorem IsEntry.reads {a e} (h : IsEntry a e) : e.length = 64 ∧ entryOf [.K] e = some [.k [a]] := by
  obtain ⟨s, l, rfl⟩ := h
  have := Pair.entry_opens (rings := [.K]) (v := [.k [a]]) (.cons ⟨by simp [Pair.Free], rfl, rfl⟩ .nil) l
  exact ⟨by simp [kBytes, l], by simpa [wholeBytes] using this⟩
theorem cancel_iff {a b : K} : Cancel [.K] [[.k [a]], [.k [b]], [.k [b]], [.k [b]]] ↔ a = b := by
  have : a + b + b + b = a - b := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, CharTwo.sub_eq_add]
  simp [Cancel, Vec.add, Vec.zero, this, sub_eq_zero]
theorem digest_length (s : String) (b : Bytes) : (digest s b).length = 64 := by simp [digest]
theorem tb : Nat.testBit 15 0 = true ∧ Nat.testBit 15 1 = true ∧ Nat.testBit 15 2 = true ∧ Nat.testBit 15 3 = true := by decide
theorem passes_iff {x : Member} {a b e d label} (p : x.plan = B) (me : x.me = 0) (he : IsEntry a e) (hd : IsEntry b d)
    (t : x.tally = some ⟨label, g, e, some (rootOf label g (commits label g e d)), true⟩) : x.Passes [.K] (d ++ (d ++ d)) ↔ a = b := by
  have l := hd.reads.1
  have w : withOwn 15 0 64 e (d ++ (d ++ d)) = [e, d, d, d] := by
    simp [withOwn, l15, show besides 15 0 = [1, 2, 3] by decide, piece, List.take_left' l, List.drop_append, l, List.take_of_length_le]
  simp [Member.Passes, t, p, me, b1, he.reads, hd.reads, w, l15, commits, cancel_iff]
theorem listed_is {D : Desk} {a b e d label f} (he : IsEntry a e) (hd : IsEntry b d) (t : D.commits = commits label g e d) :
    Desk.listed B D [e, d, d, d] label g [.K] f = (.ok (f (Desk.others [e, d, d, d])), { D with passed := some (decide (a = b)) }) := by
  simp [Desk.listed, Desk.naming, b6, holder, t, commits, he.reads, hd.reads, cancel_iff]

/-! ## The party -/
theorem entry_of (a : K) (x : Member) (n : ℕ) : IsEntry a (kBytes a ++ x.secret n) := ⟨_, by simp [Member.secret, short], rfl⟩
theorem starts (h : Mine k) (kid : Array U8 64#usize) (C : IsCrew k (bytes kid.val) 15 c) (held coins : Bytes) :
    ∃ s q, q.body.val.length < 2 ^ 32 ∧ ∃ a e, IsEntry a e ∧ let id := firmName q held; let label := tallyName id 0 joinNo
      Member.start aes k c s q held B coins = .ok (st k c id (coins.take 32, coins.drop 32) id .Joined 0 nothing [] .Joining [id] [[]] []
        (some ⟨label, id, e, none, false⟩) [], commitOf label id 0 e) := by
  let z : Array U8 64#usize := Array.repeat 64#usize 0#u8
  let q : name.Request := ⟨kid, k.«name», 15#u32, 0#u32, vec [], vec [z, z, z, z]⟩
  have m0 : members 0 = ∅ := by decide
  have ad : Admits q k ⟨kid, k.«name», z, none⟩ := by simp [Admits, SeedEngine.Fits, targets, place, q, m15, m0, h.1, h.2.1, four, vec_val]
  have ck : c.kid = kid := Aeneas.Std.Array.ext _ _ (by rw [← unbytes_bytes c.kid.val, C.names.2.1, unbytes_bytes])
  have cp : c.preparers = 15#u32 := UScalar.eq_of_val_eq C.names.1
  refine ⟨⟨kid, k.«name», z, none⟩, q, by simp [q, vec_val], ?_⟩
  rw [Member.start, if_pos ⟨ad, rfl, cp, C.names.2.2.1, C.names.2.2.2, ck, rfl, h.2.1.symm, by simp [GuardedAs, b1, h.2.2], rfl⟩]
  simp [Member.commit, Member.fresh, Member.words, asks, worded, committed, b5, b1, b6, wholeOf, Vec.scale, wholeBytes, h.1, h.on.2.2, st, nothing]
  exact ⟨_, entry_of ..⟩
theorem take_root (h : Mine k) {label e root} (l : root.length = 64) :
    (st k c id key id .Joined 0 nothing [] .Joining [id] [[]] [] (some ⟨label, id, e, none, false⟩) []).take aes k root =
      .ok (.ok (), st k c id key id .Joined 0 nothing [] .Joining [id] [[]] [] (some ⟨label, id, e, some root, false⟩) []) := by
  simp [Member.take, st, Party.On, h.on, Member.now, Member.joining, Member.takeRoot, l, Member.ends, pure, Except.pure, Functor.map, Except.map]
theorem send_entry (h : Mine k) {label e root} :
    (st k c id key id .Joined 0 nothing [] .Joining [id] [[]] [] (some ⟨label, id, e, some root, false⟩) []).send aes k =
      .ok (.ok e, st k c id key id .Joined 0 nothing [] .Joining [id] [e] [] (some ⟨label, id, e, some root, true⟩) []) := by
  simp [Member.send, st, Party.On, h.on, Member.now, Member.reveal, Member.ends, pure, Except.pure]
/-- The memory after Join: a source, a mask and the note of the lock. -/
def Drawn (m : Mem) : Prop := (∃ a, m.points 0 = .k [a]) ∧ (∃ a, m.points 1 = .k [a]) ∧ (∃ l, l.length = 512 ∧ m.handed 0 = .k l) ∧ m.stars = []
theorem take_list (h : Mine k) {label e a} (he : IsEntry a e) : ∃ m, Drawn m ∧
    (st k c id key id .Joined 0 nothing [] .Joining [id] [e] [] (some ⟨label, id, e, some (rootOf label id (commits label id e e)), true⟩) []).take aes k
      (e ++ (e ++ e)) = .ok (.ok (), st k c id key id .Ready 0 m [] .Working [id] [e] [] none []) := by
  have ne : e ≠ [] := fun c => by simpa [c] using he.reads.1
  refine ⟨_, ?_, by
    rw [Member.take, if_pos (by simp [st, Party.On, h.on, Member.now]), if_pos (by simp [st, Member.now]), Member.joining, if_neg (by exact ne),
      if_pos ((passes_iff rfl rfl he he rfl).2 rfl)]
    simp [st, b1, need, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind, l15]
    rfl⟩
  simp [Drawn, Batch.drawn, drawnOn, b7, word_val, Batch.total, nothing, Batch.bitsOf]

/-! ## The coordinator -/
theorem desk_commits {label e} (l : label = tallyName id 0 joinNo) : coordinateFirm B (blank id 0) (commits label id e e) =
    (.ok (.replicate 4 (rootOf label id (commits label id e e))), desk id (some 0) (fun _ => .none) [id] [[]] (commits label id e e) none) := by
  simp [coordinateFirm, blank, b6, commits, Desk.join, Desk.naming, commitOf, desk, l, Except.toBool]
theorem desk_lists {label e a} (l : label = tallyName id 0 joinNo) (he : IsEntry a e) :
    coordinateFirm B (desk id (some 0) (fun _ => .none) [id] [[]] (commits label id e e) none) [e, e, e, e] =
      (.ok (.replicate 4 (e ++ (e ++ e))), desk id (some 1) (fun _ => .none) [id] [[e, e, e, e]] (commits label id e e) (some true)) := by
  have := listed_is (D := desk id (some 0) (fun _ => .none) [id] [[e, e, e, e]] (commits label id e e) none) (f := _root_.id) he he rfl
  subst l
  simp only [desk] at this
  simp [coordinateFirm, b6, Desk.join, Desk.naming, he.reads.1, desk, this, Except.toBool, show commits (tallyName id 0 joinNo) id e e ≠ [] from nofun,
    Desk.others, List.range_succ]

end Refine.SeedEngineFirm.Met.Plays
