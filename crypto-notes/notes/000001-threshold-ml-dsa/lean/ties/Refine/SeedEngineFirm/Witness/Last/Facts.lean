import Refine.SeedEngineFirm.Witness.Last.Plan
import Refine.SeedEngineFirm.Witness.Plays.Join
/-! # The fields of this batch, and the rules that it keeps -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Last
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit members
open Build (word vec vec_val word_val most)
open Common (Bytes)
open Met.Plans Honest Dispute
open Met.Plays (noteStep bundle1 m15)

/-- The plan, its test and tally, the packed place, its row and the own claim. -/
def G : Plan := G8.1
def T : program.firm.Test := ⟨.K, vec [word 0, word 1], vec [], word 1, vec [], false, vec [], vec [], vec [some (word 4), none], vec []⟩
def tally : program.firm.Tallied := ⟨0#usize, vec [T], word 2, (word 2, word 3), (word 4, word 5), Build.ruled 36⟩
def keptStep : Step := ⟨word 1, .Kept, .Bit, 1#usize, 15#u32, some times, some (word 2), some (word 3), some (word 4), none, some 0#usize, false, 0#usize,
  none, none, vec [], vec [], 0#u32, 0#usize⟩
def keptLine : Line := ⟨.Bit, 1#usize, times, some (word 3), none, some 0#usize, Build.ruled 0, none, vec [], 0#usize⟩
def claimLine : Line := ⟨.Bit, 1#usize, bitForm, none, none, some 0#usize, Build.ruled 2, none, vec [], 0#usize⟩
theorem firmG : FirmOk G := finished.1
theorem c1 : rounds G = 3 ∧ places G 1 = [0, 1, 2, 3, 4] ∧ places G 2 = [] ∧ places G 3 = [] ∧ givens G = [1] ∧ G.link = none ∧
    G.run = false ∧ G.terms = four ∧ G.seals = none ∧ G.folds.val = [] ∧ locks G = [0, 1, 2, 3] ∧ deg G = 4 ∧ G.parties.preparers = 15#u32 ∧
    G.parties.outsiders = 0#u32 ∧ ¬ IsAudit G ∧ preparers G = 15 := by
  refine ⟨roundsG, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, deg4, rfl, rfl, ?_, rfl⟩ <;>
    simp [G, G8, places, givens, locks, IsAudit, vec_val, nats, word_val, node, List.range_succ]
theorem sizes : G.publics.val.length = 5 ∧ G.nodes.val.length = 5 ∧ G.steps.val.length = 5 ∧ G.lines.val.length = 2 ∧ G.own_wires.val = 4 ∧
    G.ties.val = [] ∧ dealers G = [] ∧ summed G = [] ∧ owned G = [(1, 0)] := by
  simp [G, G8, vec_val, word_val, dealers, summed, owned]
theorem steps : G.steps.val = [noteStep 0, noteStep 1, noteStep 2, noteStep 3, keptStep] ∧ G.lines.val = [keptLine, claimLine] := by
  simp [G, G8, vec_val, noteStep, keptStep, keptLine, claimLine, times, bitForm]
theorem c2 : step G 0 = noteStep 0 ∧ step G 1 = noteStep 1 ∧ step G 2 = noteStep 2 ∧ step G 3 = noteStep 3 ∧ step G 4 = keptStep := by
  simp [step, steps]
theorem c3 : loads G 1 = [bundle1, note 0, note 1, note 2, note 3] ∧ loads G 2 = [] ∧ loads G 3 = [] := loadsG
theorem c4 : tallies G = [tally] ∧ tally.tests.val = [T] ∧ tally.«name».val = 0 ∧ tally.commit.val = 2 ∧ ∀ r, appended G r = 0 := by
  simp [G, G8, tallies, T, tally, vec_val, word_val, appended]
theorem c5 : ringsOf G 0 = [.K] ∧ testAt G 0 0 = T ∧ (∀ r, commitIn G r = if r = 2 then some 0 else none) ∧
    ∀ r, revealIn G r = if r = 3 then some 0 else none := by
  have c (r) : commitIn G r = if r = 2 then some 0 else none := by
    simp only [commitIn, c4.1, List.length_singleton, List.range_one, List.filter_cons, List.getElem!_cons_zero, c4.2.2.2.1]
    split_ifs <;> simp_all
  refine ⟨by simp [ringsOf, c4, T], by simp [testAt, c4], c, fun r => ?_⟩
  simp only [revealIn, c]
  split_ifs <;> first | rfl | omega
theorem c6 : tails G 1 = (0, 0) ∧ tails G 2 = (64, 64) ∧ tails G 3 = (64, 192) ∧ ranks G = [0, 1, 2, 3] ∧ allTargets G = [0, 1, 2, 3] ∧
    (List.range 4).map (waitsAt G) = [[], [], [], []] := by
  have a : allTargets G = [0, 1, 2, 3] := by simp [allTargets, c1, l15]
  refine ⟨?_, ?_, ?_, by simp [ranks, a, List.range_succ], a, ?_⟩
  iterate 3 simp [tails, c5, c1, m15, eachBytes, ringBytes]
  simp [waitsAt, G, G8, vec_val, node, Local, List.range_succ]
/-- A wire with one lane in slot 0. -/
def one (ring : Batch.Ring) (ready : Usize) (known : U32) (slot : Usize) (op : Op) : Node := ⟨ring, 1#usize, ready, known, false, slot, false, op⟩
theorem c7 : line G 0 = keptLine ∧ line G 1 = claimLine ∧ node G 0 = one .Bit 0#usize (Build.one (word 0)) 0#usize (.Drawn (word 0) 0#usize) ∧
    node G 1 = one .Bit 0#usize 0#u32 0#usize .Given ∧ node G 2 = one .Bit 0#usize 0#u32 0#usize (.Drawn (word 1) 0#usize) ∧
    node G 3 = one .Bit (word 1) 0#u32 0#usize .Shown ∧ node G 4 = one .K 0#usize 0#u32 (word 0) (.Drawn (word 2) 0#usize) ∧
    (region G 0).stream = .Source ∧ (region G 1).stream = .Mask ∧ (region G 2).stream = .Blind ∧
    (region G 0).family = .Known (word 0) 0#u32 ∧ (region G 1).family = .All ∧ (region G 2).family = .All := by
  simp [G, G8, line, node, region, vec_val, one, keptLine, claimLine, times, bitForm]
theorem order : Slots.order T = [0, 1] := by simp [Slots.order, T, nats, vec_val, word_val]
theorem mem15 {j : ℕ} : j ∈ members (preparers G) ↔ j < 4 := by rw [c1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, m15]; simp; omega
theorem notLast (w) : ¬ IsLast G w := by simp [IsLast, sizes]

/-! ## Rules -/
theorem mixed : Mixed G 0 := by
  refine ⟨finished, ?_, 1, by simp [under, c4, order], ?_⟩ <;>
    simp [c1, c7, sizes, steps, noteStep, keptStep, claimLine, times, bitForm, Batch.reads, formWires, starWires, vec_val, word_val, IsClaim,
      Slots.Multiplies, Honest.Repeats]
theorem sited : Sited G := by
  refine ⟨by simp [steps, noteStep, keptStep, vec_val], by simp [c4, T, nats, vec_val], ?_⟩
  simp only [c4, List.mem_singleton, forall_eq, T]
  refine ⟨by simp [vec_val], fun l hl a b G H i n ha hb ea eb => ?_⟩
  have one {a} (h : some a ∈ l) : a = word 4 := by rcases List.mem_pair.1 hl with rfl | rfl <;> simp [vec_val] at h; exact h
  rw [one ha] at ea
  rw [one hb, ea] at eb
  cases eb
  exact ⟨rfl, rfl⟩
theorem slot0 : ∀ w < 4, (node G w).slot = 0#usize := fun w h => by interval_cases w <;> simp [c7, one]
theorem slotted : Slotted G := by
  refine ⟨by simp [RowsApart, Entered, sizes], by simp [c1, sizes], by simp [G, G8, vec_val, operands], ?_, ?_, ?_, by simp [c4, T, vec_val]⟩
  · simp [steps, noteStep, keptStep, vec_val, word_val, slot0]
  · simp [steps, noteStep, keptStep, times, vec_val, word_val, nats, Batch.reads, formWires, starWires, dotWires, notLast, slot0, decoded]
  · simp only [steps, List.forall_mem_cons, keptLine, claimLine]
    simp [times, bitForm, vec_val, word_val, nats, Batch.reads, formWires, starWires, rowWires, notLast, slot0]
theorem linesAt : LinesAt G := by
  have p : placeOf G 0 = some 4 ∧ placeOf G 1 = none := by
    simp [placeOf, sizes, c2, c7, Dispute.masked, noteStep, keptStep, keptLine, claimLine, List.range_succ]
  have l : ∀ q, lineOf G q = if q = 4 then some 0 else none := fun q => by
    simp only [lineOf, sizes, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.filter_cons, p]
    split_ifs <;> simp_all
  refine ⟨?_, ?_, ?_⟩
  · simp [sizes, Nat.le_one_iff_eq_zero_or_eq_one, c7, p, l, c2, keptStep, keptLine, Build.Rowed]
  · simp [sizes, c2, l, noteStep, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one]
  · simp +contextual [c4, order, sizes, Nat.le_one_iff_eq_zero_or_eq_one]
theorem given_is : Dispute.given G = [(2, 3, 4)] := by simp [Dispute.given, Dispute.masked, steps, noteStep, keptStep, vec_val, word_val]
theorem ownWires : OwnWires G := by simp [OwnWires, given_is]
theorem ordered : Ordered G := by
  refine ⟨⟨ownWires, linesAt, G.lines.val, by simp [sizes], ?_⟩, slotted, ?_, by simp [sizes]⟩
  · simp [steps, IsClaim, Builder.RowOf, Honest.Repeats, noteStep, keptStep, keptLine, claimLine, Build.Rowed]
  · simp [sizes, c7, one, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one]

end Refine.SeedEngineFirm.Met.Last
