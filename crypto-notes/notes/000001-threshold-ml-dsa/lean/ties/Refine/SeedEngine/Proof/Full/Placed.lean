import Refine.SeedEngine.Proof.Full.Inv
/-! # The places of regions in batches -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word)

variable (b : program.Unit → ℕ → ℕ)
def endedBy (l : List Region) (u : Use) : ℕ := ((l.filter fun H => H.copy = none ∧ H.stream = u).map fun H => b H.unit H.len.val).sum
def startBy (done : List Region) (G : Region) : Usize := G.copy.elim (word (endedBy b done G.stream)) fun i => done[i.val]!.start
/-- Regions follow each other in their stream, where b gives the blocks of a region. -/
def placedBy (l : List Region) : List Region := l.foldl (init := []) fun done G => done ++ [{ G with start := startBy b done G }]
theorem placed_by (l : List Region) : placed l = placedBy blocks l := rfl
theorem placed_of (l : List Region) : Build.placed l = placedBy blocksOf l := rfl
theorem placedBy_snoc (l : List Region) (G : Region) : placedBy b (l ++ [G]) = placedBy b l ++ [{ G with start := startBy b (placedBy b l) G }] := by
  unfold placedBy; rw [List.foldl_append]; rfl
theorem placedBy_length (l : List Region) : (placedBy b l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l G ih => rw [placedBy_snoc]; simp [ih]
theorem endedBy_le (l : List Region) (hb : ∀ G ∈ l, b G.unit G.len.val ≤ G.len.val) (u : Use) :
    endedBy b (placedBy b l) u ≤ (l.map fun G => G.len.val + 1).sum := by
  induction l using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton l G ih =>
    have := ih fun H h => hb H (List.mem_append_left _ h)
    have := hb G (by simp)
    unfold endedBy at *
    rw [placedBy_snoc, List.filter_append]
    by_cases h : G.copy = none ∧ G.stream = u <;> simp [h] at * <;> omega
theorem placedBy_spec (l : List Region) (hb : ∀ G ∈ l, b G.unit G.len.val ≤ G.len.val) (hc : ∀ r < l.length, ∀ i ∈ l[r]!.copy, i.val < r) :
    ∀ r < l.length, (placedBy b l)[r]! = { l[r]! with start := (placedBy b l)[r]!.start } ∧
      (placedBy b l)[r]!.start.val ≤ ((l.take r).map fun G => G.len.val + 1).sum ∧
      ∀ i ∈ l[r]!.copy, (placedBy b l)[r]!.start = (placedBy b l)[i.val]!.start := by
  induction l using List.reverseRecOn with
  | nil => nofun
  | append_singleton l G ih =>
    have hb' : ∀ H ∈ l, b H.unit H.len.val ≤ H.len.val := fun H h => hb H (List.mem_append_left _ h)
    have hc' : ∀ r < l.length, ∀ i ∈ l[r]!.copy, i.val < r := fun r hr => by have := hc r (by simp; omega); rwa [get_left _ hr] at this
    have ih := ih hb' hc'
    have pl := placedBy_length b l
    intro r hr
    rw [placedBy_snoc]
    by_cases o : r < l.length
    · rw [get_left _ (pl ▸ o), get_left _ o, List.take_append_of_le_length o.le]
      exact ⟨(ih r o).1, (ih r o).2.1, fun i hi => by rw [get_left _ (pl ▸ (hc' r o i hi).trans o)]; exact (ih r o).2.2 i hi⟩
    · obtain rfl : r = l.length := by simp at hr; omega
      have k := hc _ hr
      rw [Build.getElem!_snoc] at k ⊢
      rw [List.take_left' rfl, ← pl, Build.getElem!_snoc]
      refine ⟨rfl, ?_, fun i hi => by rw [get_left _ (pl ▸ k i hi)]; simp [startBy, show G.copy = some i from hi]⟩
      show (startBy b (placedBy b l) G).val ≤ _
      unfold startBy
      cases e : G.copy with
      | none => exact (word_le _).trans (endedBy_le b l hb' _)
      | some i => exact (ih _ (k i e)).2.1.trans (((List.take_sublist ..).map _).sum_le_sum (by simp))

end Refine.SeedEngine.Batch.Full
