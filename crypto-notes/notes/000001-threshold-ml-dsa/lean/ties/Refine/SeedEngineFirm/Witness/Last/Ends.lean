import Refine.SeedEngineFirm.Witness.Last.Facts
import Refine.SeedEngineFirm.Witness.Search.Step
import Refine.SeedEngineFirm.Proof.Honest.Whole.Turn
/-! # A search asks three questions and names the holder whose entry is false -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Last
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit members
open Build (word vec vec_val word_val most)
open Common (Bytes)
open Met.Plans Honest Dispute
open Met.Plays (noteStep bundle1 m15 nothing cancel_iff)
open Met.Search (entry messages said entry_is take_whole)
set_option maxRecDepth 4000

/-! ## Views -/
/-- The given wire is read as the source plus a carried value plus one. -/
def reading (w _i : ℕ) : List (At × ℕ) × ℕ := if w = 1 then ([(.lane 0 0, 1), (.carried 0, 1)], 1) else ([], 0)
theorem only_given {w} (h : w < G.own_wires.val) (e : (node G w).op = .Given) : w = 1 := by
  rw [sizes.2.2.2.2.1] at h
  interval_cases w <;> simp [c7, one] at e ⊢
theorem readsBoth {b : Seen} (p : b.P = G) (e : b.reads = reading) : ReadsBoth b := ⟨1, by simp [p, c1], by simp [p, sizes], _, _, _, _, _, by rw [e]; rfl⟩
theorem rules {b : Seen} (p : b.P = G) (l : b.link = none) (e : b.reads = reading) {n} (h : 3 ≤ n) : Rules b n := by
  refine ⟨⟨p ▸ firmG, p ▸ rfl, by rwa [p, c1.1], ?_⟩, ?_, by simp [p, c1, l], ?_⟩ <;> rw [p]
  · simp [G, G8, vec_val]
  · simp [steps, keptLine, claimLine]
  · intro w hw i _ g _
    obtain rfl := only_given hw g
    simp [e, reading, ReadOk, cap, c7, one, sizes, classOf]
theorem tested (b : Seen) (p : b.P = G) : Tested (deadK 4) (viewIn (deadK 4) b 0) := by
  have t : (viewIn (deadK 4) b 0).t = T := by simp [View.t, viewIn, p, c4]
  refine ⟨by simp [viewIn, p, c4], by rw [t]; rfl, ?_, by simp [t, T]⟩
  rw [t]
  simp [viewIn, p, c5, Slots.weights, deadK, fieldK, Check.checkK]
theorem ranked : ∀ j < 4, Dispute.rank G j = j := by simp only [Dispute.rank, c1]; decide

/-! ## Messages -/
/-- All vectors are zero, and holder 0 reveals the entry 1. The public vectors are the replies. -/
def logged (r j : ℕ) : Bytes := (messages.getD r []).getD j []
def replies (u : ℕ) : Vec := (decode (step G u).ring (step G u).count.val (Desk.shownAt G ((List.range 4).map (logged 1)) 1 u)).getD .none
def seen : Seen := ⟨G, { nothing with publics := replies }, [], fun _ => [], reading, none⟩
theorem shown_all : Dispute.Shown seen := fun u hu => by
  have hu : u < 5 := sizes.1 ▸ hu
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (Pair.shown_reads (m := (List.range 4).map (logged 1)) (p := u) firmG le_rfl (by simp [c1])
    (by simp [c1]; omega))
  have := Whole.decode_there firmG (sizes.2.2.1 ▸ hu) he
  simpa [seen, replies, he] using this
theorem replied : Replied G seen.x logged := fun p hp => by
  rw [sizes.2.2.1] at hp
  have : (step G p).round.val = 1 ∧ (step G p).public = some (word p) := by interval_cases p <;> simp [c2, noteStep, keptStep, word_val]
  simp +contextual [this, c1, m15, seen, replies, word_val (show p < 2 ^ 32 by omega)]
theorem logs : Logged G logged := by
  have c : ∀ p < 5, ∀ c ∈ carrier G p, p = 4 ∧ c = ⟨loads G 1, 0, 0⟩ := by
    simp [carrier, c2, c3, noteStep, keptStep, word_val, bundle1, note, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one, List.zipIdx]
  have s : ∀ j < 4, sentFirm G 1 j = 65 ∧ logged 1 j = .replicate 65 0 ∧ (logged 2 j).length = 64 ∧ (logged 3 j).length = 64 := fun j hj => by
    interval_cases j <;> simp [logged, sentFirm, loadAt, c3, c6, bundle1, note, Nat.testBit, messages, (entry_is _).reads.1]
  intro j hj
  have hj : j < 4 := by simp [c1, l15] at hj; omega
  obtain ⟨s1, s2, s3, s4⟩ := s j hj
  rw [ranked j hj, c1.1]
  refine ⟨fun r h1 h3 => ?_, fun p hp u hu _ => ?_⟩
  · interval_cases r
    exacts [by simp only [s1, s2]; rfl, s3.trans (by simp [sentFirm, loadAt, c3, c6]), s4.trans (by simp [sentFirm, loadAt, c3, c6])]
  · obtain ⟨rfl, rfl⟩ := c p (by simpa [sizes] using hp) u hu
    simp only [vectorOf, c2, keptStep, word_val (n := 1) (by norm_num), ranked j hj, s2]
    simp [Carrier.load, c3, bundle1, Load.Packed, loadAt, takeBundle, c1, unpackBits, number]
theorem fails : failed G logged = some 0 := by
  have e (a : K) : eachOf [.K] (entry a) = some [.k [a]] := by
    simpa [wholeBytes, entry] using (Pair.each_opens (rings := [.K]) (v := [.k [a]]) (.cons ⟨by simp [Pair.Free], rfl, rfl⟩ .nil) (.replicate 32 0)).2
  simp [failed, logged, firstOf, c1, c5, c6, m15, List.range_succ, messages, (entry_is _).reads.1, eachBytes, e, cancel_iff, -List.reduceReplicate]

/-! ## Steps -/
abbrev view : View K := viewIn (deadK 4) seen 0
/-- A state in which all are asked, and the blinds are claimed to be zero. -/
def walk (kind : ℕ) (n : List ℕ) (wait : Wait K) : Walk K := ⟨[[0, 0], [0, 0], [0, 0], [0, 0]], ⟨kind, 0, n⟩, 15, wait⟩
def two (a : K) : Option Bytes := some (kBytes a ++ kBytes 0)
theorem facts : view.t = T ∧ view.P = G ∧ view.test = 0 ∧ (deadK 4).size True = 32 ∧ (deadK 4).size False = 1 ∧
    blinds T = [⟨4, 0, 0, 2, none⟩] ∧ Dispute.rows view = [(0, 0), (1, 0)] ∧ Dispute.tested T = 1 ∧ T.levels.val = [] ∧ T.rows.val ≠ [] ∧ T.gap.val = [] := by
  have t : view.t = T := by simp [View.t, viewIn, seen, c4]
  refine ⟨t, rfl, rfl, by simp [Dead.size, deadK, fieldK, Check.checkK, ringBytes], by simp [Dead.size, deadK], ?_, ?_, ?_⟩
  · simp [blinds, T, Dispute.tested, vec_val, word_val, List.zipIdx]
  · simp [Dispute.rows, t, order, show view.P = G from rfl, c7, keptLine, claimLine, List.zipIdx]
  · simp [Dispute.tested, T, vec_val]
theorem last_whole (a : K) : (deadK 4).take True ((kBytes a).take 32) = some a ∧ (kBytes a).drop 32 = [] := by simpa using take_whole a []
variable (board : Board) (setup : Bytes)
theorem step1 : take (deadK 4) view (begin (deadK 4) view).2 logged board setup 15 [said 1, said 0, said 0, said 0] =
    (.ask 15 (Ask.encode ⟨3, 0, [0, 2, 0, 0, 0]⟩), walk 3 [0, 2, 0, 0, 0] (.sum [1, 0, 0, 0])) := by
  have a (u : K) : (deadK 4).takeAll [True, True, True] (kBytes 0 ++ (kBytes u ++ kBytes 0)) = some [0, u, 0] := by
    simp [Dead.takeAll, facts, take_whole, last_whole]
  have r : ∀ j < 4, revealed (deadK 4) view logged j = some (if j = 0 then 1 else 0) := fun j hj => by
    have (u : K) := (take_whole u (.replicate 32 0)).1
    interval_cases j <;> simp [revealed, logged, facts, c1, c6, messages, (entry_is _).reads.1, eachBytes, -List.reduceReplicate] <;> exact this _
  simp [take, begin, Dispute.put, facts, c1, m15, four, said, Dispute.start, Dispute.reading, names, l15, List.zipIdx, a, naming,
    r, column, Dispute.cell, firstOf, Dispute.Fits, Dead.Fit, Dead.through, onRows, List.reduceOption, walk, List.range_succ]
theorem step2 : take (deadK 4) view (walk 3 [0, 2, 0, 0, 0] (.sum [1, 0, 0, 0])) logged board setup 15 [two 1, two 0, two 0, two 0] =
    (.ask 15 (Ask.encode ⟨4, 0, [0, 0, 0, 0, 0]⟩), walk 4 [0, 0, 0, 0, 0] (.term [1, 0, 0, 0])) := by
  have a (u : K) : (deadK 4).takeAll [True, True] (kBytes u ++ kBytes 0) = some [u, 0] := by simp [Dead.takeAll, facts, take_whole, last_whole]
  simp [take, Dispute.put, facts, c1, m15, four, two, onParts, cuts, Dispute.reading, names, l15, List.zipIdx, a, naming, column, firstOf, onRows,
    List.reduceOption, walk, List.range_succ, dot, order]
theorem small_zero : (deadK 4).take False [0] = some 0 := by simp [Dead.take, Dead.size, deadK, number, inE]
theorem lanes : Dispute.reads G keptLine 0 = [(0, 0), (1, 0), (3, 0)] := by simp [Dispute.reads, pairs, Dispute.linear, keptLine, times, vec_val, word_val]
theorem step3 : take (deadK 4) view (walk 4 [0, 0, 0, 0, 0] (.term [1, 0, 0, 0])) logged board setup 15 (.replicate 4 (some [0, 0, 0])) =
    (.named 1, walk 4 [0, 0, 0, 0, 0] .over) := by
  have a : (deadK 4).takeAll [False, False, False] [0, 0, 0] = some [0, 0, 0] := by simp [Dead.takeAll, facts, small_zero]
  have w : ¬ IsWhole keptLine.ring := id
  simp [take, facts, c1, c7, m15, four, onRow, lanes, w, Dispute.reading, names, l15, List.zipIdx, a, naming, List.reduceOption, walk, rowTerm, stop]

theorem endsMet : EndsMet := by
  have m14 : members 14 = {1, 2, 3} := by decide
  have l (a : K) : (kBytes a).length = 32 := by simp [kBytes]
  have zero {s e} {y : ℕ → K} (h : ∀ j ∈ members 14, y j = 0) : Share (deadK 4) view 14 s e y 0 :=
    ⟨fun _ => 0, .const .., fun j hj => by rw [h j hj]⟩
  have p1 := Path.next (C := deadK 4) (v := view) (A := 14) (log := logged) (board := ⟨[], [], []⟩) (setup := []) _ _ 15 _ _ .first (.inl ⟨_, rfl⟩)
    (by simp [m15]) (fun i => ⟨0, by
      simp only [facts, List.mem_singleton, forall_eq]
      exact fun _ => zero (by simp [m14, claimAt, facts, ranked, said, List.drop_append, l, last_whole])⟩) (step1 ..).symm
  have p2 := Path.next _ _ 15 _ _ p1 (.inl ⟨_, rfl⟩) (by simp [m15]) trivial (step2 ..).symm
  have p3 := Path.next _ _ 15 _ _ p2 (.inl ⟨_, rfl⟩) (by simp [m15]) (fun _ a ha => ⟨0, by
    simp [walk, facts, c7, lanes, List.zipIdx] at ha
    rw [Nat.cast_zero]
    rcases ha with rfl | rfl | rfl <;> exact zero (by simp [m14, claimAt, facts, ranked, small_zero])⟩) (step3 ..).symm
  refine ⟨view, 0, 3, logged, _, _, 14, 1, _, mixed, readsBoth rfl rfl, rules rfl rfl rfl le_rfl, shown_all, tested seen rfl, ordered, ?_, logs, replied,
    fails, by simp [facts, c1], by simp [facts, c1, four, m14], by simpa [facts, c1] using p3⟩
  intro w _ i a ha u k e
  by_cases c : w = 1 <;> simp [viewIn, seen, reading, c] at ha
  rcases ha with rfl | rfl <;> cases e
  simp [viewIn, seen, Basic, c7, one]

end Refine.SeedEngineFirm.Met.Last
