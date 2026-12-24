import Refine.SeedEngineFirm.Witness.Plays.Join
/-! # The first answers after a failed tally lead to a question on a row -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Search
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word vec vec_val word_val most)
open Common (Bytes)
open Met.Plans Honest
open Met.Plays Dispute
set_option maxRecDepth 4000

/-- An entry with the element a, the messages of the four rounds, and the answer with the term a. -/
def entry (a : K) : Bytes := kBytes a ++ .replicate 32 0
def messages : List (List Bytes) := [.replicate 4 [], .replicate 4 (.replicate 65 0), .replicate 4 (.replicate 64 0), [entry 1, entry 0, entry 0, entry 0]]
def said (a : K) : Option Bytes := some (kBytes 0 ++ (kBytes a ++ kBytes 0))
def rows (l : List (List Bytes)) : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U8)) := vec (l.map fun m => vec (m.map fun b => vec (unbytes b)))
def zeros (c : ℕ) : List U64 := .replicate ((c + 63) / 64) 0#u64
def z : Array U8 64#usize := Array.repeat 64#usize 0#u8
/-- The coordinator after the tally, where all replies are zero. -/
def y : relay.Relay := ⟨B, vec [], z, 0#usize, vec ((List.range 5).map fun u => .Words (vec (zeros (shown B u).count.val))),
  ⟨vec [z, z, z, z], rows messages, vec [], some false, vec []⟩, false⟩
def seen : Seen := ⟨B, { nothing with publics := fun u => .k (Batch.lanesOf 4 1 (shown B u).count.val (zeros (shown B u).count.val)) },
  Slots.view y.desk.views.deref 0, Slots.view y.desk.views.deref, fun _ _ => ([], 0), none⟩
theorem entry_is (a : K) : IsEntry a (entry a) := ⟨_, List.length_replicate, rfl⟩
theorem log_eq : Dispute.logOf y.desk.log = fun r j => (messages.getD r []).getD j [] := by
  have : y.desk.log.val.map (fun m => m.val.map (bytes ·.val)) = messages := by
    simp [y, rows, messages, vec_val, (entry_is _).reads.1, -List.reduceReplicate, List.replicate_succ (n := 3), List.replicate_succ (n := 2),
      List.replicate_succ (n := 1)]
  unfold Dispute.logOf
  rw [this]
theorem counts : ∀ u < 5, (shown B u).ring = .Bit ∧ (shown B u).count.val ≤ 512 ∧ (shown B u).given = false := by
  simp [B, A6, shown, vec_val, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one]
theorem shows : Shows B y.publics.val seen.x.publics := by
  have e : y.publics.val = (List.range 5).map fun u => .Words (vec (zeros (shown B u).count.val)) := vec_val (by simp)
  rw [e]
  refine ⟨by simp [b1], fun u hu => .inl ?_⟩
  obtain ⟨r, c, -⟩ := counts u (by simpa using hu)
  have v : (vec (zeros (shown B u).count.val)).val = _ := vec_val (by simp [zeros]; omega)
  rw [List.getElem_map, List.getElem_range]
  refine ⟨r, by rw [v]; simp [zeros], fun _ _ i _ _ => ?_, by rw [v]; rfl⟩
  rw [v, bit, show wide (zeros (shown B u).count.val) = 0 from ?_, Nat.zero_testBit]
  simp [zeros, wide, nats]
theorem rules (b : Seen) (p : b.P = B) (l : b.link = none) {n} (h : 3 ≤ n) : Rules b n := by
  refine ⟨⟨p ▸ firmB, p ▸ rfl, by rwa [p, b1.1], ?_⟩, ?_, by simp [p, b1, l], ?_⟩ <;> rw [p]
  · simp [B, A6, vec_val]
  · simp [B, A6, vec_val]
  · simp [B, A6, vec_val, word_val, node, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one]
theorem tested (b : Seen) (p : b.P = B) : Tested (deadK 4) (viewIn (deadK 4) b 0) := by
  have t : (viewIn (deadK 4) b 0).t = T := by simp [View.t, viewIn, p, b4]
  refine ⟨by simp [viewIn, p, b4], by rw [t]; rfl, ?_, by simp [t, T]⟩
  rw [t]
  simp [viewIn, p, b5, Slots.weights, deadK, fieldK, Check.checkK]
theorem full : Full B y.desk.log := by
  refine ⟨by simp [y, rows, messages, vec_val, b1], by simp [y, rows, messages, vec_val, b1, m15], ?_⟩
  have r : Dispute.rank B 0 = 0 ∧ Dispute.rank B 1 = 1 ∧ Dispute.rank B 2 = 2 ∧ Dispute.rank B 3 = 3 := by simp only [Dispute.rank, b1]; decide
  rw [log_eq]
  have c : ∀ p < 5, ∀ c ∈ carrier B p, p = 4 ∧ c = ⟨loads B 1, 0, 0⟩ := by
    simp [carrier, b2, b3, noteStep, keptStep, word_val, bundle1, note, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one, List.zipIdx]
  have s : ∀ j < 4, Dispute.rank B j = j ∧ sentFirm B 1 j = 65 ∧ (messages.getD 1 []).getD j [] = .replicate 65 0 ∧
      ((messages.getD 2 []).getD j []).length = 64 ∧ ((messages.getD 3 []).getD j []).length = 64 := fun j hj => by
    interval_cases j <;> simp [r, sentFirm, loadAt, b3, b6, bundle1, note, Nat.testBit, messages, (entry_is _).reads.1]
  intro j hj
  obtain ⟨s0, s1, s2, s3, s4⟩ := s j (by simp [b1, l15] at hj; omega)
  rw [s0, b1.1]
  refine ⟨fun r h1 h3 => ?_, fun p hp u hu _ => ?_⟩
  · interval_cases r
    exacts [by simp only [s1, s2]; rfl, s3.trans (by simp [sentFirm, loadAt, b3, b6]), s4.trans (by simp [sentFirm, loadAt, b3, b6])]
  · obtain ⟨rfl, rfl⟩ := c p (by simpa [b1] using hp) u hu
    simp only [vectorOf, b2, keptStep, word_val (n := 1) (by norm_num), s0, s2]
    simp [Carrier.load, b3, bundle1, Load.Packed, loadAt, takeBundle, b1, unpackBits, number]
theorem fails : failed B (Dispute.logOf y.desk.log) = some 0 := by
  have e (a : K) : eachOf [.K] (entry a) = some [.k [a]] := by
    simpa [wholeBytes, entry] using (Pair.each_opens (rings := [.K]) (v := [.k [a]]) (.cons ⟨by simp [Pair.Free], rfl, rfl⟩ .nil) (.replicate 32 0)).2
  simp [failed, log_eq, firstOf, b1, b5, b6, m15, List.range_succ, messages, (entry_is _).reads.1, eachBytes, e, cancel_iff, -List.reduceReplicate]
theorem take_whole (a : K) (b : Bytes) : (deadK 4).take True ((kBytes a ++ b).take 32) = some a ∧ (kBytes a ++ b).drop 32 = b := by
  have l : (kBytes a).length = 32 := by simp [kBytes]
  rw [List.take_left' l, List.drop_left' l]
  simp [Dead.take, deadK, fieldK, Check.checkK, decode, l, List.take_of_length_le, Vec.ks, Proof.Terms.kOf_kBytes]
theorem steps (b : Seen) (p : b.P = B) (board setup) : let v := viewIn (deadK 4) b 0
    ∃ q, (take (deadK 4) v (begin (deadK 4) v).2 (Dispute.logOf y.desk.log) board setup 15 [said 1, said 0, said 0, said 0]).1 = .ask 15 q := by
  intro v
  have t : v.t = T := by simp [v, View.t, viewIn, p, b4]
  have e : v.P = B := p
  have z : (deadK 4).size True = 32 := by simp [Dead.size, deadK, fieldK, Check.checkK, ringBytes]
  have a (u : K) : (deadK 4).takeAll [True, True, True] (kBytes 0 ++ (kBytes u ++ kBytes 0)) = some [0, u, 0] := by
    have := take_whole 0 []
    rw [List.append_nil] at this
    simp [Dead.takeAll, z, take_whole, this]
  have r : ∀ j < 4, revealed (deadK 4) v (Dispute.logOf y.desk.log) j = some (if j = 0 then 1 else 0) := fun j hj => by
    have (u : K) := (take_whole u (.replicate 32 0)).1
    interval_cases j <;>
      simp [revealed, log_eq, e, b1, b6, messages, (entry_is _).reads.1, show v.test = 0 from rfl, eachBytes, z, -List.reduceReplicate] <;> exact this _
  have bl : blinds T = [⟨3, 0, 0, 2, none⟩] := by simp [blinds, T, Dispute.tested, vec_val, word_val, List.zipIdx]
  have rw : Dispute.rows v = [(0, 0)] := by simp [Dispute.rows, t, T, Slots.order, vec_val, nats, word_val, e, b7]
  have f : Dispute.tested T = 1 ∧ T.levels.val = [] ∧ T.rows.val ≠ [] ∧ T.gap.val = [] := by simp [Dispute.tested, T, vec_val]
  simp [take, begin, Dispute.put, e, b1, m15, four, said, Dispute.start, t, bl, f, reading, names, l15, List.zipIdx, a, naming,
    r, column, Dispute.cell, firstOf, Dispute.Fits, Dead.Fit, Dead.through, onRows, rw, List.reduceOption]

end Refine.SeedEngineFirm.Met.Search
