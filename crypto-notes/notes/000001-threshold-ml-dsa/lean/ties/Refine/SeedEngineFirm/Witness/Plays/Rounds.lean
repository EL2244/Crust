import Refine.SeedEngineFirm.Witness.Plays.Join
/-! # Holder 0 plays the three rounds -/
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
variable {aes : Cipher} {k : keys.Keys} {c : Crew} {id g : Bytes} {key : Bytes × Bytes} {m : Mem} {views sent : List Bytes}

theorem parted_nil (x : Member) (p : x.plan = B) (me : x.me = 0) (d : x.done < 3) : x.parted = [] := by
  unfold Member.parted
  rw [p, me]
  interval_cases x.done <;> simp [b1, b2, Sends, IsLock, IsList, noteStep, keptStep, one_word]
set_option maxHeartbeats 400000 in
theorem send1 (h : Mine k) (d : Drawn m) : ∃ a own, own.length = 64 ∧ let out := putPoints 4 .Bit (.k [a]) ++ own
    (st k c id key g .Ready 0 m [] .Working views sent [] none []).send aes k =
      .ok (.ok out, st k c id key g .Sent 0 m own .Working views (sent ++ [out]) [] none []) := by
  obtain ⟨pts, vals, pubs, hand, _⟩ := m
  obtain ⟨⟨a, h0⟩, ⟨b, h1⟩, ⟨l, ll, hn⟩, rfl⟩ := d
  dsimp only at h0 h1 hn
  simp [Member.send, st, Party.On, h.on, Member.now, Member.round, b1, b2, b3, b4, b5, Member.prepare, Party.prepare, Party.form, Party.Prepares,
    Party.linkStep, Party.Complete, Party.weighRows, need, Member.weigh, T, word_val, vec_val, Member.vectors, Sends, IsLock, noteStep, keptStep,
    one_word, square, reads, formWires, starWires, dotWires, nats, h0, h1, hn, Vec.There, Member.Owed, parted_nil, List.range_succ,
    Member.vector, bundle1, note, Party.part, Member.hidden, keptStar, Member.tail, Member.ends, termOf, coverOf, combine, Vec.add,
    pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
  exact ⟨by simp [encode, pack, Vec.ks, ll], _, rfl⟩
set_option exponentiation.threshold 512 in
theorem bits512 {b : Bytes} (h : b.length = 64) : ∃ l, decode .Bit 512 b = some (.k l) := by
  have := number_lt b
  rw [h, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul] at this
  exact ⟨_, by rw [decode, unpackBits, if_pos ⟨h, this⟩]; rfl⟩
/-- The memory after round 1. -/
def Opened (m : Mem) : Prop := (m.points 0).There ∧ (m.points 2).There ∧ (∀ u < 5, (m.publics u).There) ∧ m.stars = []
theorem take1 (h : Mine k) (d : Drawn m) {own r1 r2 r3 r4 : Bytes} (l0 : own.length = 64) (l1 : r1.length = 64) (l2 : r2.length = 64) (l3 : r3.length = 64)
    (l4 : (decode .Bit 1 r4).isSome) : let b := r1 ++ (r2 ++ (r3 ++ r4)); let g' := digest "seed-engine/chain" (le 2 1 ++ g ++ rebuilt B 1 0 b own)
    ∃ m', Opened m' ∧ (st k c id key g .Sent 0 m own .Working views sent [] none []).take aes k b =
      .ok (.ok (), st k c id key g' .Ready 1 m' own .Working (views ++ [g']) sent [] none []) := by
  intro b g'
  obtain ⟨⟨a, h0⟩, ⟨u, h1⟩, -, hs⟩ := d
  obtain ⟨v0, e0⟩ := bits512 l0
  obtain ⟨v1, e1⟩ := bits512 l1
  obtain ⟨v2, e2⟩ := bits512 l2
  obtain ⟨v3, e3⟩ := bits512 l3
  obtain ⟨n, e4⟩ : ∃ n, unpackBits 1 r4 = some n := Option.isSome_iff_exists.1 (by simpa [decode] using l4)
  have l4 : r4.length = 1 := by unfold unpackBits at e4; split at e4 <;> simp_all
  set x := st k c id key g .Sent 0 m own .Working views sent [] none [] with hx
  have o : x.openedAt b 0 = some (.k v0, .none) ∧ x.openedAt b 1 = some (.k v1, .none) ∧ x.openedAt b 2 = some (.k v2, .none) ∧
      x.openedAt b 3 = some (.k v3, .none) ∧ x.openedAt b 4 = some (.k [bitK (n.testBit 0)], .none) := by
    simp [x, st, b, Party.openedAt, Party.opened, Party.entry, b1, b2, noteStep, keptStep, IsLoose, portions, rebuild, replied, ownBytes, Batch.sent, Batch.size,
      ringBytes, word_val, Sends, one_word, List.drop_append, List.take_of_length_le, l0, l1, l2, l3, l4, e0, e1, e2, e3]
    simp [decode, e4, Batch.bitsOf]
  have lb : b.length = repliedFirm B 1 0 := by
    simp [b, repliedFirm, repliedTo, b1, b2, b4, b6, replied, noteStep, keptStep, Batch.sent, Batch.size, ringBytes, word_val, l1, l2, l3, l4]
  refine ⟨x.afterPlaces b, ?_, ?_⟩
  · have : x.afterPlaces b = shows B 4 (.k [bitK (n.testBit 0)]) (shows B 3 (.k v3) (shows B 2 (.k v2) (shows B 1 (.k v1) (shows B 0 (.k v0) m)))) := by
      simp only [Member.afterPlaces, show places x.plan (x.done + 1) = [0, 1, 2, 3, 4] from b1.2.1]
      simp [List.range_succ, o, List.takeWhile]
      rfl
    rw [this]
    simp [Opened, shows, b1, b2, noteStep, keptStep, word_val, vec_val, put, h0, h1, hs, Vec.add, Vec.There, Nat.forall_lt_succ_right,
      Nat.le_one_iff_eq_zero_or_eq_one]
  rw [Member.take, if_pos (by simp [x, st, Party.On, h.on, Member.now]), if_neg (by simp [x, st, Member.now]), Member.taken, if_neg (by simp [x, st]),
    if_neg (by exact not_not.2 lb), if_neg (by
      simp [show places x.plan (x.done + 1) = [0, 1, 2, 3, 4] from b1.2.1, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one, o])]
  generalize x.afterPlaces b = m'
  simp [x, st, g', b4, b5, piece, Party.weigh, Member.takeTail, Member.fold, Member.ends, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
set_option maxHeartbeats 400000 in
theorem send2 (h : Mine k) (d : Opened m) {own} : ∃ a e m', IsEntry a e ∧ Opened m' ∧ let label := tallyName id 0 0; let out := commitOf label g 0 e
    (st k c id key g .Ready 1 m own .Working views sent [] none []).send aes k =
      .ok (.ok out, st k c id key g .Sent 1 m' [] .Working views (sent ++ [out]) [] (some ⟨label, g, e, none, false⟩) []) := by
  obtain ⟨pts, vals, pubs, hand, _⟩ := m
  obtain ⟨h0, h2, hp, rfl⟩ := d
  simp only [Vec.There] at h0 h2
  simp [Member.send, st, Party.On, h.on, Member.now, Member.round, b1, b3, b4, b5, b7, Member.prepare, Party.prepare, Party.form, Party.Prepares,
    Party.linkStep, Party.Complete, Party.weighRows, need, Member.weigh, T, word_val, vec_val, Member.vectors, Slots.RowsThere, Slots.order, Check.Fresh,
    square, reads, formWires, starWires, nats, h0, h2, Vec.There, parted_nil, cap, draws, Spread.first, Slots.first, Slots.weights, fieldK, Check.checkK,
    Member.handIn, Member.tail, Member.sums, Slots.BlindsThere, Batch.drawn, drawnOn, Batch.total, Member.commit, Spread.total, wholeBytes, Member.ends,
    pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
  refine ⟨⟨_, entry_of ..⟩, ?_⟩
  simpa [Opened, b7, Vec.There, word_val, h0, h2] using hp
theorem take2 (h : Mine k) {label e root} (l : root.length = 64) : let g' := digest "seed-engine/chain" (le 2 2 ++ g)
    (st k c id key g .Sent 1 m [] .Working views sent [] (some ⟨label, g, e, none, false⟩) []).take aes k root =
      .ok (.ok (), st k c id key g' .Ready 2 m [] .Working (views ++ [g']) sent [] (some ⟨label, g, e, some root, false⟩) []) := by
  simp [Member.take, st, Party.On, h.on, Member.now, Member.taken, repliedFirm, repliedTo, b1, b4, b5, b6, l, Member.afterPlaces, rebuilt, rebuild, piece,
    Party.weigh, Member.takeTail, Member.takeRoot, Member.fold, Member.ends, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
theorem send3 (h : Mine k) (d : Opened m) {label g' e root} :
    (st k c id key g .Ready 2 m [] .Working views sent [] (some ⟨label, g', e, some root, false⟩) []).send aes k =
      .ok (.ok e, st k c id key g .Sent 2 m [] .Working views (sent ++ [e]) [] (some ⟨label, g', e, some root, true⟩) []) := by
  obtain ⟨pts, vals, pubs, hand, _⟩ := m
  obtain ⟨-, -, -, rfl⟩ := d
  simp [Member.send, st, Party.On, h.on, Member.now, Member.round, b1, b3, b4, b5, Member.prepare, Party.prepare, Party.form, Party.Prepares,
    Party.linkStep, Party.Complete, Party.weighRows, need, Member.weigh, T, word_val, Member.vectors, parted_nil, Member.tail, Member.reveal, Member.ends,
    pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]
theorem take3 (h : Mine k) {label g' e d a b} (he : IsEntry a e) (hd : IsEntry b d) (ne : a ≠ b) : let g'' := digest "seed-engine/chain" (le 2 3 ++ g)
    (st k c id key g .Sent 2 m [] .Working views sent [] (some ⟨label, g', e, some (rootOf label g' (commits label g' e d)), true⟩) []).take aes k
      (d ++ (d ++ d)) = .ok (.error .Test, st k c id key g'' .Ready 3 m [] .Closed (views ++ [g'']) sent [false] none []) := by
  intro g''
  have no : ¬ (st k c id key g'' .Ready 3 m [] .Working (views ++ [g'']) sent []
    (some ⟨label, g', e, some (rootOf label g' (commits label g' e d)), true⟩) []).Passes [.K] (d ++ (d ++ d)) := fun p => ne ((passes_iff rfl rfl he hd rfl).1 p)
  simp [st, g''] at no
  simp [Member.take, st, g'', Party.On, h.on, Member.now, Member.taken, repliedFirm, repliedTo, b1, b4, b5, b6, hd.reads.1, Member.afterPlaces, rebuilt,
    rebuild, piece, Party.weigh, Member.takeTail, Member.tallied, no, pure, Except.pure, Functor.map, Except.map, Bind.bind, Except.bind]

end Refine.SeedEngineFirm.Met.Plays
