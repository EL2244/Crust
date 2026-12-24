import Refine.SeedEngineFirm.Witness.Run.Plan
import Refine.SeedEngineFirm.Witness.Whole
import Refine.SeedEngineFirm.Witness.Audits.Play
/-! # Each holder plays this run -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Run
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit members
open Build (word vec vec_val word_val)
open Full (lone)
open Common (Bytes)
open Met.Plans Honest
open Met.Whole (Mine)
open Met.Audits (zeros oneName nought zeros_bytes)
open Honest.Whole (drawnFor)
variable {aes : Cipher} {k : keys.Keys} {g : Bytes} {m : Mem} {views sent : List Bytes} {j : ℕ} {r : Vec} {u : ℕ → Vec}

/-- The state of holder j. -/
def st (j : ℕ) (k : keys.Keys) (g : Bytes) (stage : run.Stage) (done : ℕ) (mem : Mem) (views sent : List Bytes) (t : Option Tally) : Member :=
  ⟨⟨⟨N, j, bytes k.«name».val, nought, g, stage, done, mem, none, [], none, [], [], [[], [], [], []], none, .replicate 32 0⟩, [nought], []⟩,
    none, .Working, views, sent, [], (nought.take 32, nought.drop 32), t, [], [], none⟩
theorem on (h : Mine k j) : k.me.val = j ∧ k.terms = four ∧ printOf k = none ∧ Nat.testBit 15 j := h.on
/-- All points of a holder, where r is the reply to the place. The given bit is one. -/
def pts (aes : Cipher) (k : keys.Keys) (r : Vec) (w : ℕ) : Vec :=
  if w = 0 then .k [1] else if w = 2 then (drawnFor aes k nought N 1).add r else drawnFor aes k nought N w
/-- m holds these points but for the wires in gone, and the public vectors u. -/
structure At (aes : Cipher) (k : keys.Keys) (r : Vec) (gone : List ℕ) (u : ℕ → Vec) (m : Mem) : Prop where
  points : m.points = fun w => if w ∈ gone then .none else pts aes k r w
  publics : m.publics = u
  stars : m.stars = []
theorem mask_is : ∃ a, drawnFor aes k nought N 1 = .k [a] := by simp [drawnFor, drawnOn, c5, Batch.total]
theorem opens (h : Mine k j) : ∃ m, (∀ r, At aes k r [0, 2, 3] noVecs m) ∧
    Member.open aes k (bytes zeros.val) (oneName.val.map (bytes ·.val)) N (bytes zeros.val) = .ok (st j k nought .Ready 0 m [nought] [[]] none) := by
  have n : oneName.val.map (bytes ·.val) = [nought] := by simp [oneName, zeros_bytes]
  refine ⟨_, ?_, by
    rw [n, zeros_bytes, Member.open, Online.start, if_pos ⟨by simp, c1.2.2.2.2.2.1, h.2.1.symm, by rw [h.1]; exact (on h).2.2.2, by simp [GuardedAs, c1, h.2.2.1]⟩]
    simp [Online.masks, Online.room, c1, c5, Local, Nat.le_one_iff_eq_zero_or_eq_one, List.range_succ, List.range', Member.fresh, st, on h, Except.map]
    rfl⟩
  refine fun r => ⟨funext fun w => ?_, rfl, rfl⟩
  by_cases lt : w < 4
  · interval_cases w <;> simp [drawnOn, drawnFor, c5, word_val, pts, Batch.Among]
  · simp [drawnOn, drawnFor, far lt, c5, pts, Batch.Among, show w ≠ 0 by omega, show w ≠ 2 by omega, show w ≠ 3 by omega]
theorem At.give (h : At aes k r [0, 2, 3] u m) : At aes k r [2, 3] u { m with points := Function.update m.points 0 (.k [1]) } := by
  refine ⟨funext fun w => ?_, h.2, h.3⟩
  by_cases c : w = 0 <;> simp [h.1, c, pts]
theorem At.after (h : At aes k r [2, 3] noVecs m) : At aes k r [3] (Function.update noVecs 0 r) (shows N 0 r m) := by
  obtain ⟨a, b, s⟩ := h
  refine ⟨funext fun w => ?_, ?_, ?_⟩
  · by_cases c : w = 2 <;> simp [shows, c1, kept, word_val, vec_val, a, c, pts]
  all_goals simp [shows, c1, kept, word_val, vec_val, b, s, put]
/-- The memory with the blind. -/
def blinded (aes : Cipher) (k : keys.Keys) (m : Mem) : Mem := drawnOn aes N k nought (Batch.Among N .RunBlind 0 1 2) m
theorem At.blind (h : At aes k r [3] u m) (hd) : At aes k r [] u { blinded aes k m with handed := hd } := by
  refine ⟨funext fun w => ?_, h.2, h.3⟩
  by_cases lt : w < 4
  · interval_cases w <;> simp [blinded, drawnOn, drawnFor, c5, word_val, h.1, pts, Batch.Among]
  · simp [blinded, drawnOn, far lt, h.1, Batch.Among, show w ≠ 3 by omega]
theorem one_typed : IsVec 4 4 .Bit 1 (.Words (vec [1#u64, 0#u64, 0#u64, 0#u64])) (.k [1]) := by
  refine ⟨rfl, by simp [vec_val], ?_, ?_⟩ <;> rw [vec_val (by simp)]
  · intro c hc i a b
    interval_cases c <;> interval_cases i <;> decide
  · simp [Finset.sum_range_succ, bitK, show let l := [1#u64, 0#u64, 0#u64, 0#u64]
      bit l 0 = true ∧ bit l 64 = false ∧ bit l 128 = false ∧ bit l 192 = false by decide]

/-! ## The rounds -/
theorem parted_nil (x : Member) (p : x.plan = N) (d : x.done < 3) : x.parted = [] := by
  unfold Member.parted
  rw [p]
  interval_cases x.done <;> simp [c1, IsList, kept]
theorem send1 (h : Mine k j) (d : At aes k r [2, 3] u m) : ∃ out,
    (st j k g .Ready 0 m views sent none).send aes k = .ok (.ok out, st j k g .Sent 0 m views (sent ++ [out]) none) := by
  obtain ⟨a, h1⟩ := mask_is (aes := aes) (k := k)
  have p0 : m.points 0 = .k [1] := by simp [d.1, pts]
  have p1 : m.points 1 = .k [a] := by simp [d.1, pts, h1]
  obtain ⟨pts, vals, pubs, hand, _⟩ := m
  obtain ⟨-, -, rfl⟩ := d
  dsimp only at p0 p1
  simp [Member.send, st, Party.On, on h, Member.now, Member.round, c1, c2, c3, c4, c5, Knows, Member.prepare, Party.prepare,
    Party.form, Party.Prepares, Party.linkStep, Party.Complete, Party.weighRows, need, Member.weigh, T, word_val, vec_val, Member.vectors, IsLock,
    kept, lone, dot, side, Batch.reads, formWires, starWires, dotWires, nats, p0, p1, Vec.There, Member.Owed, parted_nil,
    Member.tail, Member.ends, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
theorem take1 (h : Mine k j) {b} (l : b.length = repliedFirm N 1 j) (o : (st j k g .Sent 0 m views sent none).openedAt b 0 = some (r, .none)) : ∃ g',
    (st j k g .Sent 0 m views sent none).take aes k b = .ok (.ok (), st j k g' .Ready 1 (shows N 0 r m) (views ++ [g']) sent none) := by
  set x := st j k g .Sent 0 m views sent none with hx
  have : x.afterPlaces b = shows N 0 r m := by
    simp only [Member.afterPlaces, show places x.plan (x.done + 1) = [0] from c1.2.1]
    simp [List.range_succ, o, List.takeWhile]
    rfl
  rw [Member.take, if_pos (by simp [x, st, Party.On, on h, c1, Member.now]), if_neg (by simp [x, st, Member.now]), Member.taken, if_neg (by simp [x, st]),
    if_neg (by exact not_not.2 l), if_neg (by simp [show places x.plan (x.done + 1) = [0] from c1.2.1, o]), this]
  simp [x, st, c2, c3, piece, Party.weigh, Member.takeTail, Member.fold, Member.ends, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
theorem send2 (h : Mine k j) (d : At aes k r [3] u m) (hr : ∃ a, r = .k [a]) : ∃ out e hd,
    (st j k g .Ready 1 m views sent none).send aes k = .ok (.ok out, st j k g .Sent 1 { blinded aes k m with handed := hd } views (sent ++ [out])
      (some ⟨tallyName nought 0 0, g, e, none, false⟩)) := by
  obtain ⟨a, h1⟩ := mask_is (aes := aes) (k := k)
  obtain ⟨z, rfl⟩ := hr
  have p0 : m.points 0 ≠ .none := by simp [d.1, pts]
  have p2 : m.points 2 ≠ .none := by simp [d.1, pts, h1, Vec.add]
  obtain ⟨pts, vals, pubs, hand, _⟩ := m
  obtain ⟨-, -, rfl⟩ := d
  dsimp only at p0 p2
  simp [Member.send, st, Party.On, on h, Member.now, Member.round, c1, c2, c3, c4, c5, Member.prepare, Party.prepare, Party.form,
    Party.Prepares, Party.linkStep, Party.Complete, need, Member.weigh, T, word_val, vec_val, Member.vectors, Slots.RowsThere, Slots.order,
    Check.Fresh, row, lone, dot, side, Batch.reads, formWires, starWires, nats, p0, p2, Vec.There, parted_nil, cap, draws, Spread.first,
    Slots.first, Slots.weights, fieldK, Check.checkK, Member.handIn, Member.tail, Member.sums, Slots.BlindsThere, blinded, drawnOn, Batch.total, Batch.Among,
    Member.commit, Spread.total, wholeBytes, Member.ends, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
theorem take2 (h : Mine k j) {label e root} (l : root.length = 64) : ∃ g',
    (st j k g .Sent 1 m views sent (some ⟨label, g, e, none, false⟩)).take aes k root =
      .ok (.ok (), st j k g' .Ready 2 m (views ++ [g']) sent (some ⟨label, g, e, some root, false⟩)) := by
  simp [Member.take, st, Party.On, on h, Member.now, Member.taken, repliedFirm, repliedTo, c1, c2, c3, c4, l, Member.afterPlaces, rebuilt, rebuild, piece,
    Party.weigh, Member.takeTail, Member.takeRoot, Member.fold, Member.ends, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
theorem send3 (h : Mine k j) (d : m.stars = []) {label g' e root} :
    (st j k g .Ready 2 m views sent (some ⟨label, g', e, some root, false⟩)).send aes k =
      .ok (.ok e, st j k g .Sent 2 m views (sent ++ [e]) (some ⟨label, g', e, some root, true⟩)) := by
  obtain ⟨pts, vals, pubs, hand, _⟩ := m
  cases d
  simp [Member.send, st, Party.On, on h, Member.now, Member.round, c1, c2, c3, c4, c5, Member.prepare, Party.prepare, Party.form,
    Party.Prepares, Party.linkStep, Party.Complete, need, Member.weigh, T, word_val, Member.vectors, parted_nil, Member.tail, Member.reveal,
    Member.ends, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]

end Refine.SeedEngineFirm.Met.Run
