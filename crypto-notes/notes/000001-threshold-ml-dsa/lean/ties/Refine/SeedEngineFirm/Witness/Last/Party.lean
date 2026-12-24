import Refine.SeedEngineFirm.Witness.Last.Facts
import Refine.SeedEngineFirm.Witness.Whole.Party
import Refine.SeedEngineFirm.Proof.Honest.Whole.Later
/-! # Each holder plays this batch -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Last
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit members
open Build (word vec vec_val word_val most)
open Common (Bytes)
open Met.Plans Honest
open Met.Plays (noteStep bundle1 m15 nothing IsEntry entry_of)
open Met.Whole (Mine zero asked)
open Honest.Whole (drawnFor drawn_eq drawn_other)
open seed_engine.firm.crew (Crew)
open seed_engine.run.firm (Phase)
variable {aes : Cipher} {k : keys.Keys} {c : Crew} {id g : Bytes} {key : Bytes × Bytes} {m : Mem} {views sent : List Bytes} {j : ℕ} {r : Vec}
  {u : ℕ → Vec}

/-- The state of holder j in the batch with the name id. -/
def st (j : ℕ) (k : keys.Keys) (c : Crew) (id : Bytes) (key : Bytes × Bytes) (g : Bytes) (stage : run.Stage) (done : ℕ) (mem : Mem) (lists : Bytes)
    (phase : Phase) (views sent : List Bytes) (passed : List Bool) (t : Option Tally) : Member :=
  ⟨⟨⟨G, j, bytes k.«name».val, id, g, stage, done, mem, none, [], none, [], lists, [[], [], [], []], none, .replicate 32 0⟩, [], []⟩,
    some c, phase, views, sent, passed, key, t, [], [], none⟩
theorem on (h : Mine k j) : k.me.val = j ∧ k.terms = G.terms ∧ printOf k = none ∧ Nat.testBit 15 j := h.on

/-! ## Memories -/
/-- The memory after the draws of Join, and all points of a holder, where r is the reply to the packed place. The given wire copies the source. -/
def base (aes : Cipher) (k : keys.Keys) (id : Bytes) : Mem := Batch.drawn aes G k .Mask id (Batch.drawn aes G k .Source id nothing)
def pts (aes : Cipher) (k : keys.Keys) (id : Bytes) (r : Vec) (w : ℕ) : Vec :=
  if w = 1 then (base aes k id).points 0 else if w = 3 then ((base aes k id).points 2).add r else if w = 4 then drawnFor aes k id G 4
  else (base aes k id).points w
/-- m holds these points but for the wires in gone, the values of Join and the public vectors u. -/
structure At (aes : Cipher) (k : keys.Keys) (id : Bytes) (r : Vec) (gone : List ℕ) (u : ℕ → Vec) (m : Mem) : Prop where
  points : m.points = fun w => if w ∈ gone then .none else pts aes k id r w
  values : m.values = (base aes k id).values
  publics : m.publics = u
  stars : m.stars = []
theorem base_is : (∃ a, (base aes k id).points 0 = .k [a]) ∧ (base aes k id).points 1 = .none ∧ (∃ a, (base aes k id).points 2 = .k [a]) ∧
    (base aes k id).points 3 = .none ∧ (base aes k id).points 4 = .none ∧ (base aes k id).values 2 = .none := by
  simp [base, Batch.drawn, drawnOn, c7, one, word_val, Batch.total, nothing, Owns]
theorem base_eq : (base aes k id).points 0 = drawnFor aes k id G 0 ∧ (base aes k id).points 2 = drawnFor aes k id G 2 := by
  simp [base, drawnFor, Batch.drawn, drawnOn, c7, one, word_val]
theorem far {w} (h : ¬ w < 5) : (node G w).op = .Drawn default default := by
  rw [show node G w = default from getElem!_neg _ _ (by rw [sizes.2.1]; exact h)]; rfl
theorem At.give (h : At aes k id r [1, 3, 4] u m) : At aes k id r [3, 4] u { m with points := Function.update m.points 1 (m.points 0) } := by
  refine ⟨funext fun w => ?_, h.2, h.3, h.4⟩
  by_cases c : w = 1 <;> simp [h.1, c, pts]
/-- The memory after round 1. -/
def after1 (e : ℕ → Vec) (m : Mem) : Mem := shows G 4 (e 4) (shows G 3 (e 3) (shows G 2 (e 2) (shows G 1 (e 1) (shows G 0 (e 0) m))))
theorem At.after {e} (h : At aes k id (e 4) [3, 4] noVecs m) (he : ∀ u, ¬ u < 5 → e u = .none) : At aes k id (e 4) [2, 4] e (after1 e m) := by
  obtain ⟨a, v, b, s⟩ := h
  refine ⟨funext fun w => ?_, ?_, funext fun u => ?_, by simp [after1, shows, c2, noteStep, keptStep, vec_val, s]⟩
  · by_cases c : w = 3 <;> by_cases d : w = 2 <;> simp [after1, shows, c1, c2, noteStep, keptStep, word_val, vec_val, a, c, d, pts]
  · simp [after1, shows, c2, noteStep, keptStep, word_val, vec_val, v, base_is]
  by_cases lt : u < 5
  · interval_cases u <;> simp [after1, shows, c2, noteStep, keptStep, word_val, vec_val, put]
  · simp [after1, shows, c2, noteStep, keptStep, word_val, vec_val, put, he u lt, b, noVecs, show u ≠ 0 by omega, show u ≠ 1 by omega,
      show u ≠ 2 by omega, show u ≠ 3 by omega, show u ≠ 4 by omega]
theorem At.blind (h : At aes k id r [2, 4] u m) (hd) : At aes k id r [2] u { Batch.drawn aes G k .Blind id m with handed := hd } := by
  refine ⟨funext fun w => ?_, funext fun w => ?_, h.3, h.4⟩ <;> by_cases lt : w < 5
  · interval_cases w <;> simp [Batch.drawn, drawnOn, drawnFor, c7, one, word_val, h.1, pts]
  · simp [Batch.drawn, drawnOn, far lt, c7, h.1, show w ≠ 4 by omega]
  · interval_cases w <;> simp [Batch.drawn, drawnOn, c7, one, word_val, h.2, Owns]
  · simp [Batch.drawn, drawnOn, far lt, c7, h.2]

/-! ## Join -/
theorem starts (h : Mine k j) (kid : Array U8 64#usize) (C : IsCrew k (bytes kid.val) 15 c) (held coins : Bytes) :
    ∃ e, e ≠ [] ∧ let id := firmName (asked kid k.«name») held; let label := tallyName id 0 joinNo
      Member.start aes k c ⟨kid, k.«name», zero, none⟩ (asked kid k.«name») held G coins =
        .ok (st j k c id (coins.take 32, coins.drop 32) id .Joined 0 nothing [] .Joining [id] [[]] [] (some ⟨label, id, e, none, false⟩),
          commitOf label id j e) := by
  have m0 : members 0 = ∅ := by decide
  have ad : Admits (asked kid k.«name») k ⟨kid, k.«name», zero, none⟩ := by
    obtain ⟨a, b, -, lt⟩ := h
    interval_cases j <;> simp [Admits, SeedEngine.Fits, targets, place, asked, m15, m0, a, b, four, vec_val] <;> decide
  have ck : c.kid = kid := Aeneas.Std.Array.ext _ _ (by rw [← unbytes_bytes c.kid.val, C.names.2.1, unbytes_bytes])
  have cp : c.preparers = 15#u32 := UScalar.eq_of_val_eq C.names.1
  rw [Member.start, if_pos ⟨ad, rfl, cp, C.names.2.2.1, C.names.2.2.2, ck, rfl, h.2.1.symm, by simp [GuardedAs, c1, h.2.2.1], rfl⟩]
  simp [Member.commit, Member.fresh, Member.words, asks, worded, committed, c5, c1, c6, wholeOf, Vec.scale, wholeBytes, h.1, h.on.2.2, st, nothing]
  exact fun e => by simpa [kBytes] using congrArg List.length e
theorem take_root (h : Mine k j) {label e root} (l : root.length = 64) :
    (st j k c id key id .Joined 0 nothing [] .Joining [id] [[]] [] (some ⟨label, id, e, none, false⟩)).take aes k root =
      .ok (.ok (), st j k c id key id .Joined 0 nothing [] .Joining [id] [[]] [] (some ⟨label, id, e, some root, false⟩)) := by
  simp [Member.take, st, Party.On, on h, Member.now, Member.joining, Member.takeRoot, l, Member.ends, pure, Except.pure, Functor.map, Except.map]
theorem send_entry (h : Mine k j) {label e root} :
    (st j k c id key id .Joined 0 nothing [] .Joining [id] [[]] [] (some ⟨label, id, e, some root, false⟩)).send aes k =
      .ok (.ok e, st j k c id key id .Joined 0 nothing [] .Joining [id] [e] [] (some ⟨label, id, e, some root, true⟩)) := by
  simp [Member.send, st, Party.On, on h, Member.now, Member.reveal, Member.ends, pure, Except.pure]
theorem take_list (h : Mine k j) {e t b} (ne : e ≠ []) (p : (st j k c id key id .Joined 0 nothing [] .Joining [id] [e] [] t).Passes [.K] b) :
    ∃ m, ((∀ r, At aes k id r [1, 3, 4] noVecs m) ∧ ∃ l, m.handed j = .k l) ∧ (st j k c id key id .Joined 0 nothing [] .Joining [id] [e] [] t).take aes k b =
      .ok (.ok (), st j k c id key id .Ready 0 m [] .Working [id] [e] [] none) := by
  refine ⟨_, ?_, by
    rw [Member.take, if_pos (by simp [st, Party.On, on h, Member.now]), if_pos (by simp [st, Member.now]), Member.joining, if_neg (by exact ne), if_pos p]
    simp [st, c1, need, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind, l15]
    rfl⟩
  refine ⟨fun r => ⟨funext fun w => ?_, rfl, rfl, rfl⟩, ?_⟩
  · change (base aes k id).points w = _
    by_cases a : w = 1 <;> by_cases b : w = 3 <;> by_cases d : w = 4 <;> simp [a, b, d, base_is, pts]
  · have := h.2.2.2
    interval_cases j <;> simp [Batch.bitsOf]

/-! ## The rounds -/
theorem parted_nil (x : Member) (p : x.plan = G) (me : x.me < 4) (d : x.done < 3) : x.parted = [] := by
  unfold Member.parted
  rw [p]
  generalize x.me = j at me
  interval_cases x.done <;> interval_cases j <;> simp [c1, c2, Sends, IsLock, IsList, noteStep, keptStep, one_word]
set_option maxHeartbeats 800000 in
theorem send1 (h : Mine k j) (d : At aes k id r [3, 4] u m) (hn : ∃ l, m.handed j = .k l) : ∃ out own,
    (st j k c id key g .Ready 0 m [] .Working views sent [] none).send aes k =
      .ok (.ok out, st j k c id key g .Sent 0 m own .Working views (sent ++ [out]) [] none) := by
  obtain ⟨⟨a, h0⟩, -, ⟨b, h2⟩, -⟩ := base_is (aes := aes) (k := k) (id := id)
  have p0 : m.points 0 = .k [a] := by simp [d.1, pts, h0]
  have p1 : m.points 1 = .k [a] := by simp [d.1, pts, h0]
  have p2 : m.points 2 = .k [b] := by simp [d.1, pts, h2]
  obtain ⟨pts, vals, pubs, hand, _⟩ := m
  obtain ⟨-, -, -, rfl⟩ := d
  obtain ⟨l, hn⟩ := hn
  dsimp only at hn p0 p1 p2
  have fit := on h
  have := h.2.2.2
  interval_cases j <;> simp [Member.send, st, Party.On, fit, Member.now, Member.round, c1, c2, c3, c4, c5, c7, one, Knows, Member.prepare, Party.prepare,
    Party.form, Party.Prepares, Party.linkStep, Party.Complete, Party.weighRows, need, Member.weigh, T, word_val, vec_val, Member.vectors, Sends, IsLock,
    noteStep, keptStep, one_word, times, Batch.reads, formWires, starWires, dotWires, nats, p0, p1, p2, hn, Vec.There, Member.Owed, parted_nil, keptStar,
    Member.tail, Member.ends, Whole.bits, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
theorem take1 (h : Mine k j) {own b} (l : b.length = repliedFirm G 1 j) {e : ℕ → Vec}
    (o : ∀ i < 5, (st j k c id key g .Sent 0 m own .Working views sent [] none).openedAt b i = some (e i, .none)) : ∃ g', g'.length = 64 ∧
    (st j k c id key g .Sent 0 m own .Working views sent [] none).take aes k b =
      .ok (.ok (), st j k c id key g' .Ready 1 (after1 e m) own .Working (views ++ [g']) sent [] none) := by
  set x := st j k c id key g .Sent 0 m own .Working views sent [] none with hx
  have : x.afterPlaces b = after1 e m := by
    simp only [Member.afterPlaces, show places x.plan (x.done + 1) = [0, 1, 2, 3, 4] from c1.2.1]
    simp [List.range_succ, o, List.takeWhile]
    rfl
  rw [Member.take, if_pos (by simp [x, st, Party.On, on h, Member.now]), if_neg (by simp [x, st, Member.now]), Member.taken, if_neg (by simp [x, st]),
    if_neg (by exact not_not.2 l), if_neg (by
      simp [show places x.plan (x.done + 1) = [0, 1, 2, 3, 4] from c1.2.1, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one, o]), this]
  simp [x, st, c4, c5, piece, Party.weigh, Member.takeTail, Member.fold, Member.ends, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
set_option maxHeartbeats 400000 in
theorem send2 (h : Mine k j) (d : At aes k id r [2, 4] u m) (hr : ∃ a, r = .k [a]) {own} : ∃ e hd, (∃ a, IsEntry a e) ∧
    let label := tallyName id 0 0; let out := commitOf label g j e
    (st j k c id key g .Ready 1 m own .Working views sent [] none).send aes k = .ok (.ok out, st j k c id key g .Sent 1
      { Batch.drawn aes G k .Blind id m with handed := hd } [] .Working views (sent ++ [out]) [] (some ⟨label, g, e, none, false⟩)) := by
  obtain ⟨⟨a, h0⟩, -, ⟨b, h2⟩, -⟩ := base_is (aes := aes) (k := k) (id := id)
  obtain ⟨z, rfl⟩ := hr
  have p0 : m.points 0 ≠ .none := by simp [d.1, pts, h0]
  have p1 : m.points 1 ≠ .none := by simp [d.1, pts, h0]
  have p3 : m.points 3 ≠ .none := by simp [d.1, pts, h2, Vec.add]
  obtain ⟨pts, vals, pubs, hand, _⟩ := m
  obtain ⟨-, -, -, rfl⟩ := d
  dsimp only at p0 p1 p3
  simp [Member.send, st, Party.On, on h, h.2.2.2, Member.now, Member.round, c1, c3, c4, c5, c7, one, Member.prepare, Party.prepare, Party.form,
    Party.Prepares, Party.linkStep, Party.Complete, Party.weighRows, need, Member.weigh, T, word_val, vec_val, Member.vectors, Slots.RowsThere, Slots.order,
    Check.Fresh, keptLine, claimLine, times, bitForm, Batch.reads, formWires, starWires, nats, p0, p1, p3, Vec.There, parted_nil, cap, draws, Spread.first,
    Slots.first, Slots.weights, fieldK, Check.checkK, Member.handIn, Member.tail, Member.sums, Slots.BlindsThere, Batch.drawn, drawnOn, Batch.total,
    Member.commit, Spread.total, wholeBytes, Member.ends, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
  exact ⟨_, entry_of ..⟩
theorem take2 (h : Mine k j) {label e root} (l : root.length = 64) : let g' := digest "seed-engine/chain" (le 2 2 ++ g)
    (st j k c id key g .Sent 1 m [] .Working views sent [] (some ⟨label, g, e, none, false⟩)).take aes k root =
      .ok (.ok (), st j k c id key g' .Ready 2 m [] .Working (views ++ [g']) sent [] (some ⟨label, g, e, some root, false⟩)) := by
  simp [Member.take, st, Party.On, on h, Member.now, Member.taken, repliedFirm, repliedTo, c1, c4, c5, c6, l, Member.afterPlaces, rebuilt, rebuild, piece,
    Party.weigh, Member.takeTail, Member.takeRoot, Member.fold, Member.ends, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
theorem send3 (h : Mine k j) (d : m.stars = []) {label g' e root} :
    (st j k c id key g .Ready 2 m [] .Working views sent [] (some ⟨label, g', e, some root, false⟩)).send aes k =
      .ok (.ok e, st j k c id key g .Sent 2 m [] .Working views (sent ++ [e]) [] (some ⟨label, g', e, some root, true⟩)) := by
  obtain ⟨pts, vals, pubs, hand, _⟩ := m
  cases d
  simp [Member.send, st, Party.On, on h, h.2.2.2, Member.now, Member.round, c1, c3, c4, c5, c7, one, Member.prepare, Party.prepare, Party.form,
    Party.Prepares, Party.linkStep, Party.Complete, Party.weighRows, need, Member.weigh, T, word_val, Member.vectors, parted_nil, Member.tail, Member.reveal,
    Member.ends, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
theorem take3 (h : Mine k j) {t b} (l : b.length = 192) : let g' := digest "seed-engine/chain" (le 2 3 ++ g)
    ∃ o, ∃ good : Bool, (st j k c id key g .Sent 2 m [] .Working views sent [] t).take aes k b =
      .ok (o, st j k c id key g' .Ready 3 m [] (if good then .Locked else .Closed) (views ++ [g']) sent [good] none) := by
  intro g'
  by_cases p : (st j k c id key g' .Ready 3 m [] .Working (views ++ [g']) sent [] t).Passes [.K] b <;> simp [st, g'] at p <;>
    simp [Member.take, st, g', Party.On, on h, Member.now, Member.taken, repliedFirm, repliedTo, c1, c4, c5, c6, l, Member.afterPlaces, rebuilt,
      rebuild, piece, Party.weigh, Member.takeTail, Member.tallied, Member.fold, p, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]

end Refine.SeedEngineFirm.Met.Last
