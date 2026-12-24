import Refine.Frazil.Witness.Options.Rows
/-! # A layout, a plan and a run with adders

One attempt among four holders. Each part has a sum and two carries under lifts, and the pieces and opened bits of its columns. -/
noncomputable section
namespace Refine.Frazil.Honest.Witness.Adders
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.Frazil.Batch
open Refine.Frazil.Batch.Witness (lifts wire zeros short larger_zero)
open seed_engine.run (Run)
open Script (word)
set_option maxRecDepth 100000

abbrev vec {α : Type} (l : List α) := Script.vec l
def order : items.Order := ⟨1#usize, 0#usize, 0#usize, false, 0#usize⟩
def added (n : ℕ) : batch.levers.Added := ⟨vec (List.replicate (n * 4) 5#usize), vec (List.replicate n 2#usize)⟩
def nonces : batch.Nonces := ⟨.make 2#usize [lifts 3 0#usize, lifts 3 1#usize], 2#usize, 3#usize, 4#usize, 3#usize, .make 2#usize [added 5, added 6]⟩
def layout : batch.Layout := ⟨vec [nonces], vec [], vec []⟩
def run : Run := { Batch.Witness.run with
  plan.nodes := vec [wire 12 1280 .Zero, wire 10 1536 .Zero, wire 18 2816 .Given, wire 18 2816 .Given, wire 18 256 .Given,
    { wire 1 1536 .Zero with ring := .Bit }]
  plan.publics := vec (List.replicate 4 ⟨.Bit, 1#usize, 1#usize, false⟩)
  store.points := vec [.Wide (zeros 5120), .Wide (zeros 6144), .None, .None, .None, .None]
  store.values := vec [.None, .None, .None, .None, .None, .Words (zeros 24)]
  store.publics := vec [.Wide (zeros 1280), .Wide (zeros 1536), .Words (zeros 24), .None] }

theorem met : ¬ order.short ∧ Admits pulled order ∧ Laid pulled order layout run.plan ∧ Took pulled order layout run ∧ dueNonces layout run ≠ [] := by
  have three : Three pulled := rfl
  have d : deg pulled = 4 := by decide
  have rb : ringBits pulled 0 = 18 := by rw [ringBits, half, if_pos (pulls 1 (by omega))]; rfl
  have tr : tries pulled order 0 = 1 := by decide
  have mk : madeKits pulled order = 0 := if_pos three
  have on : Pulls pulled 2 ∧ ¬ order.short := ⟨pulls 2 (by omega), by decide⟩
  have l0 : layout.nonces.val = [nonces] := toVec_val (by simp)
  have l1 : layout.kits.val = [] := toVec_val (by simp)
  have l2 : layout.gammas.val = [] := toVec_val (by simp)
  have p0 : ofNonces nonces 0 = List.replicate 3 ⟨0#usize, some 0#usize, none⟩ := short _ _
  have p1 : ofNonces nonces 1 = List.replicate 3 ⟨1#usize, some 1#usize, none⟩ := short _ _
  have parts (a : ℕ) (ha : a < 2) : shownOf nonces a = List.replicate (5 + a) 2#usize ∧ piecesOf nonces a = List.replicate ((5 + a) * 4) 5#usize := by
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    all_goals exact ⟨short _ _, short _ _⟩
  have nodes : run.plan.nodes.val = _ := toVec_val (by simp)
  have pubs : run.plan.publics.val = _ := short _ _
  have pts : run.store.points.val = _ := toVec_val (by simp)
  have vals : run.store.values.val = _ := toVec_val (by simp)
  have shown : run.store.publics.val = _ := toVec_val (by simp)
  have y n (h : n < 2 ^ 32 := by norm_num) : (Batch.Witness.zeros n).val.length = n := by
    rw [Batch.Witness.zeros, short _ _ h, List.length_replicate]
  have w n (h : n < 2 ^ 32 := by norm_num) : (word n).val = n := word_val h
  have dn : dueNonces layout run = [(nonces, 0)] := by simp [dueNonces, l0, node, nodes, nonces, wire]; rfl
  refine ⟨on.2, by unfold Admits; rw [if_pos three, if_neg (show ¬ Spreads pulled from listed.flat)]; decide,
    ⟨⟨by rw [l0, l1, l2, mk, ifTwo, if_pos three]; exact ⟨rfl, rfl, rfl⟩, fun _ _ c => absurd on c, fun l hl a ha => ?_, by simp [l1]⟩, ?_, by simp [l1],
      by simp [l2], ?_, fun l hl a ha => ?_, by simp [l0], fun n => ?_⟩,
    ⟨⟨rfl, d.symm⟩, rfl, by simp [nodes, pubs, pts, shown], ?_, by simp [dueKits, l1], ?_⟩, by simp [dn]⟩
  · rw [if_pos on, show l = nonces by simpa [l0] using hl, (parts a ha).1, (parts a ha).2, List.length_replicate, List.length_replicate]
    exact ⟨rfl, rfl⟩
  · simp [l0, Given, nodes, nonces, wire, rb, tr, w 2816, w 256]
  · simp [allLifts, l0, l1, p0, p1, nodes, pubs, wire]
  · simp [show l = nonces by simpa [l0] using hl, (parts a ha).1, pubs]
  · rw [heldAt, if_neg (by unfold Folds; decide)]
    unfold seed_engine.program.Plan.held seed_engine.program.Plan.held_loop
    rw [show seed_engine.program.firm.Plan.folded_bits run.plan = ok 0#usize from rfl, bind_tc_ok, larger_zero, bind_tc_ok]
    refine index_loop _ (fun _ x => x = n) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => ?_) fun it it' s e h => ?_
    · have : run.plan.folds.val = [] := toVec_val (by simp)
      simp [this] at hi
    · simp [seed_engine.program.Plan.held_loop.body, e, h]
  · intro x hx a ha l hl
    obtain rfl : x = (nonces, 0) := by simpa [dn] using hx
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · rw [p0] at hl; simp [List.eq_of_mem_replicate hl, Batch.Holds, numbers, pts, shown, y 5120, y 1280, d, tr, places]
    · rw [p1] at hl; simp [List.eq_of_mem_replicate hl, Batch.Holds, numbers, pts, shown, y 6144, y 1536, d, tr, places]
  · intro x hx a ha
    obtain rfl : x = (nonces, 0) := by simpa [dn] using hx
    have le : places a ≤ 64 * 24 := by unfold places; split <;> omega
    rw [(parts a ha).1, (parts a ha).2, tr, Nat.mul_one]
    refine ⟨fun e he => ?_, fun u hu _ => ?_⟩
    · simpa [List.eq_of_mem_replicate he, packedBits, shown, y 24] using le
    · simpa [List.eq_of_mem_replicate (List.fst_mem_of_mem_zipIdx hu), packedBits, vals, y 24] using le

end Refine.Frazil.Honest.Witness.Adders
