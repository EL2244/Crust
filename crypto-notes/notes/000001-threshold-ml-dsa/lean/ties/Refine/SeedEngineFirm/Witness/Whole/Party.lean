import Refine.SeedEngineFirm.Witness.Plays.Rounds
/-! # Each holder plays the batch with a packed place -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Whole
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit members
open Build (word vec vec_val word_val most)
open Common (Bytes)
open Met.Plans Honest
open Met.Plays hiding st Mine
open seed_engine.firm.crew (Crew)
open seed_engine.run.firm (Phase)
variable {aes : Cipher} {k : keys.Keys} {c : Crew} {id g : Bytes} {key : Bytes × Bytes} {m : Mem} {views sent : List Bytes} {j : ℕ}

/-- The keys of holder j, and its state in the batch with the name id. -/
def Mine (k : keys.Keys) (j : ℕ) : Prop := k.me.val = j ∧ k.terms = four ∧ k.«seal» = none ∧ j < 4
def st (j : ℕ) (k : keys.Keys) (c : Crew) (id : Bytes) (key : Bytes × Bytes) (g : Bytes) (stage : run.Stage) (done : ℕ) (mem : Mem) (lists : Bytes)
    (phase : Phase) (views sent : List Bytes) (t : Option Tally) : Member :=
  ⟨⟨⟨B, j, bytes k.«name».val, id, g, stage, done, mem, none, [], none, [], lists, [[], [], [], []], none, .replicate 32 0⟩, [], []⟩,
    some c, phase, views, sent, [], key, t, [], [], none⟩
theorem Mine.on (h : Mine k j) : k.me.val = j ∧ k.terms = B.terms ∧ printOf k = none ∧ Nat.testBit 15 j := ⟨h.1, h.2.1, by rw [printOf, h.2.2.1]; rfl, by
  have := h.2.2.2
  interval_cases j <;> decide⟩
/-- The request of all holders. -/
def zero : Array U8 64#usize := Array.repeat 64#usize 0#u8
def asked (kid a : Array U8 64#usize) : name.Request := ⟨kid, a, 15#u32, 0#u32, vec [], vec [zero, zero, zero, zero]⟩
theorem starts (h : Mine k j) (kid : Array U8 64#usize) (C : IsCrew k (bytes kid.val) 15 c) (held coins : Bytes) :
    ∃ e, e ≠ [] ∧ let id := firmName (asked kid k.«name») held; let label := tallyName id 0 joinNo
      Member.start aes k c ⟨kid, k.«name», zero, none⟩ (asked kid k.«name») held B coins =
        .ok (st j k c id (coins.take 32, coins.drop 32) id .Joined 0 nothing [] .Joining [id] [[]] (some ⟨label, id, e, none, false⟩), commitOf label id j e) := by
  have m0 : members 0 = ∅ := by decide
  have ad : Admits (asked kid k.«name») k ⟨kid, k.«name», zero, none⟩ := by
    obtain ⟨a, b, -, lt⟩ := h
    interval_cases j <;> simp [Admits, SeedEngine.Fits, targets, place, asked, m15, m0, a, b, four, vec_val] <;> decide
  have ck : c.kid = kid := Aeneas.Std.Array.ext _ _ (by rw [← unbytes_bytes c.kid.val, C.names.2.1, unbytes_bytes])
  have cp : c.preparers = 15#u32 := UScalar.eq_of_val_eq C.names.1
  rw [Member.start, if_pos ⟨ad, rfl, cp, C.names.2.2.1, C.names.2.2.2, ck, rfl, h.2.1.symm, by simp [GuardedAs, b1, h.2.2.1], rfl⟩]
  simp [Member.commit, Member.fresh, Member.words, asks, worded, committed, b5, b1, b6, wholeOf, Vec.scale, wholeBytes, h.1, h.on.2.2, st, nothing]
  exact fun e => by simpa [kBytes] using congrArg List.length e
theorem take_root (h : Mine k j) {label e root} (l : root.length = 64) :
    (st j k c id key id .Joined 0 nothing [] .Joining [id] [[]] (some ⟨label, id, e, none, false⟩)).take aes k root =
      .ok (.ok (), st j k c id key id .Joined 0 nothing [] .Joining [id] [[]] (some ⟨label, id, e, some root, false⟩)) := by
  simp [Member.take, st, Party.On, h.on, Member.now, Member.joining, Member.takeRoot, l, Member.ends, pure, Except.pure, Functor.map, Except.map]
theorem send_entry (h : Mine k j) {label e root} :
    (st j k c id key id .Joined 0 nothing [] .Joining [id] [[]] (some ⟨label, id, e, some root, false⟩)).send aes k =
      .ok (.ok e, st j k c id key id .Joined 0 nothing [] .Joining [id] [e] (some ⟨label, id, e, some root, true⟩)) := by
  simp [Member.send, st, Party.On, h.on, Member.now, Member.reveal, Member.ends, pure, Except.pure]
/-- The points after Join. -/
def drawn1 (aes : Cipher) (k : keys.Keys) (id : Bytes) : ℕ → Vec := (Batch.drawn aes B k .Mask id (Batch.drawn aes B k .Source id nothing)).points
/-- The memory after Join: a source, a mask and the note of the lock. -/
def Joined (aes : Cipher) (k : keys.Keys) (id : Bytes) (j : ℕ) (m : Mem) : Prop :=
  m.points = drawn1 aes k id ∧ (∀ u, m.publics u = .none) ∧ (∃ l, m.handed j = .k l) ∧ m.stars = []
theorem drawn1_is : (∃ a, drawn1 aes k id 0 = .k [a]) ∧ (∃ a, drawn1 aes k id 1 = .k [a]) ∧ drawn1 aes k id 2 = .none ∧ drawn1 aes k id 3 = .none := by
  simp [drawn1, Batch.drawn, drawnOn, b7, word_val, Batch.total, nothing]
theorem take_list (h : Mine k j) {e t b} (ne : e ≠ []) (p : (st j k c id key id .Joined 0 nothing [] .Joining [id] [e] t).Passes [.K] b) : ∃ m, Joined aes k id j m ∧
    (st j k c id key id .Joined 0 nothing [] .Joining [id] [e] t).take aes k b = .ok (.ok (), st j k c id key id .Ready 0 m [] .Working [id] [e] none) := by
  refine ⟨_, ?_, by
    rw [Member.take, if_pos (by simp [st, Party.On, h.on, Member.now]), if_pos (by simp [st, Member.now]), Member.joining, if_neg (by exact ne), if_pos p]
    simp [st, b1, need, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind, l15]
    rfl⟩
  refine ⟨rfl, fun _ => rfl, ?_, rfl⟩
  have := h.2.2.2
  interval_cases j <;> simp [Batch.bitsOf]
theorem parted_nil (x : Member) (p : x.plan = B) (me : x.me < 4) (d : x.done < 3) : x.parted = [] := by
  unfold Member.parted
  rw [p]
  generalize x.me = j at me
  interval_cases x.done <;> interval_cases j <;> simp [b1, b2, Sends, IsLock, IsList, noteStep, keptStep, one_word]
theorem bits : Nat.testBit 1 1 = false ∧ Nat.testBit 1 2 = false ∧ Nat.testBit 1 3 = false ∧ Nat.testBit 2 2 = false ∧ Nat.testBit 2 3 = false ∧
    Nat.testBit 4 1 = false ∧ Nat.testBit 4 3 = false ∧ Nat.testBit 8 1 = false ∧ Nat.testBit 8 2 = false := by decide
set_option maxHeartbeats 800000 in
theorem send1 (h : Mine k j) (d : Joined aes k id j m) : ∃ out own,
    (st j k c id key g .Ready 0 m [] .Working views sent none).send aes k = .ok (.ok out, st j k c id key g .Sent 0 m own .Working views (sent ++ [out]) none) := by
  obtain ⟨pts, vals, pubs, hand, _⟩ := m
  obtain ⟨rfl, -, ⟨l, hn⟩, rfl⟩ := d
  obtain ⟨⟨a, h0⟩, ⟨b, h1⟩, -⟩ := drawn1_is (aes := aes) (k := k) (id := id)
  dsimp only at hn
  have fit := h.on
  have := h.2.2.2
  interval_cases j <;> simp [Member.send, st, Party.On, fit, Member.now, Member.round, b1, b2, b3, b4, b5, Member.prepare, Party.prepare, Party.form,
    Party.Prepares, Party.linkStep, Party.Complete, Party.weighRows, need, Member.weigh, T, word_val, vec_val, Member.vectors, Sends, IsLock, noteStep,
    keptStep, one_word, square, reads, formWires, starWires, dotWires, nats, h0, h1, hn, Vec.There, Member.Owed, parted_nil, keptStar, Member.tail,
    Member.ends, bits, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
theorem take1 (h : Mine k j) {own b} (l : b.length = repliedFirm B 1 j) {e : ℕ → Vec}
    (o : ∀ i < 5, (st j k c id key g .Sent 0 m own .Working views sent none).openedAt b i = some (e i, .none)) : ∃ g',
    (st j k c id key g .Sent 0 m own .Working views sent none).take aes k b = .ok (.ok (), st j k c id key g' .Ready 1
      (shows B 4 (e 4) (shows B 3 (e 3) (shows B 2 (e 2) (shows B 1 (e 1) (shows B 0 (e 0) m))))) own .Working (views ++ [g']) sent none) := by
  set x := st j k c id key g .Sent 0 m own .Working views sent none with hx
  have : x.afterPlaces b = shows B 4 (e 4) (shows B 3 (e 3) (shows B 2 (e 2) (shows B 1 (e 1) (shows B 0 (e 0) m)))) := by
    simp only [Member.afterPlaces, show places x.plan (x.done + 1) = [0, 1, 2, 3, 4] from b1.2.1]
    simp [List.range_succ, o, List.takeWhile]
    rfl
  rw [Member.take, if_pos (by simp [x, st, Party.On, h.on, Member.now]), if_neg (by simp [x, st, Member.now]), Member.taken, if_neg (by simp [x, st]),
    if_neg (by exact not_not.2 l), if_neg (by
      simp [show places x.plan (x.done + 1) = [0, 1, 2, 3, 4] from b1.2.1, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one, o]), this]
  simp [x, st, b4, b5, piece, Party.weigh, Member.takeTail, Member.fold, Member.ends, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
set_option maxHeartbeats 400000 in
theorem send2 (h : Mine k j) (d : Opened m) {own} : ∃ out e hd,
    (st j k c id key g .Ready 1 m own .Working views sent none).send aes k = .ok (.ok out, st j k c id key g .Sent 1
      { Batch.drawn aes B k .Blind id m with handed := hd } [] .Working views (sent ++ [out]) (some ⟨tallyName id 0 0, g, e, none, false⟩)) := by
  obtain ⟨pts, vals, pubs, hand, _⟩ := m
  obtain ⟨h0, h2, hp, rfl⟩ := d
  simp only [Vec.There] at h0 h2
  simp [Member.send, st, Party.On, h.on, h.2.2.2, Member.now, Member.round, b1, b3, b4, b5, b7, Member.prepare, Party.prepare, Party.form, Party.Prepares,
    Party.linkStep, Party.Complete, Party.weighRows, need, Member.weigh, T, word_val, vec_val, Member.vectors, Slots.RowsThere, Slots.order, Check.Fresh,
    square, reads, formWires, starWires, nats, h0, h2, Vec.There, parted_nil, cap, draws, Spread.first, Slots.first, Slots.weights, fieldK, Check.checkK,
    Member.handIn, Member.tail, Member.sums, Slots.BlindsThere, Batch.drawn, drawnOn, Batch.total, Member.commit, Spread.total, wholeBytes, Member.ends,
    pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
theorem take2 (h : Mine k j) {label e root} (l : root.length = 64) : ∃ g',
    (st j k c id key g .Sent 1 m [] .Working views sent (some ⟨label, g, e, none, false⟩)).take aes k root =
      .ok (.ok (), st j k c id key g' .Ready 2 m [] .Working (views ++ [g']) sent (some ⟨label, g, e, some root, false⟩)) := by
  simp [Member.take, st, Party.On, h.on, Member.now, Member.taken, repliedFirm, repliedTo, b1, b4, b5, b6, l, Member.afterPlaces, rebuilt, rebuild, piece,
    Party.weigh, Member.takeTail, Member.takeRoot, Member.fold, Member.ends, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
theorem send3 (h : Mine k j) (d : m.stars = []) {label g' e root} :
    (st j k c id key g .Ready 2 m [] .Working views sent (some ⟨label, g', e, some root, false⟩)).send aes k =
      .ok (.ok e, st j k c id key g .Sent 2 m [] .Working views (sent ++ [e]) (some ⟨label, g', e, some root, true⟩)) := by
  obtain ⟨pts, vals, pubs, hand, _⟩ := m
  cases d
  simp [Member.send, st, Party.On, h.on, h.2.2.2, Member.now, Member.round, b1, b3, b4, b5, Member.prepare, Party.prepare, Party.form, Party.Prepares,
    Party.linkStep, Party.Complete, Party.weighRows, need, Member.weigh, T, word_val, Member.vectors, parted_nil, Member.tail, Member.reveal, Member.ends,
    pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]

end Refine.SeedEngineFirm.Met.Whole
