import SeedEngine.Specified.Witness.CipherSizeCut
import SeedEngine.Specified.Witness.SizeForms

/-! # The engine as specified at its sizes: the form with AES, read block by block

Here time shows the strings of an entry that are refused before the first that fits, as a sampler tests them. The rules for blocks are those of
the specification. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common Setting SeedEngine.Witness
open Keyed (Parts Counter expanded)
open GyreHelped.Links (Key)

/-- The marks before the first place with no mark. -/
def leading {n : ℕ} (m : Finset (Fin n)) : Finset (Fin n) :=
  {s | s.val < ((List.ofFn fun s => decide (s ∈ m)).takeWhile id).length}

theorem leading_refusedAt (M : ℕ) {b n : ℕ} (x : Fin n → Fin (2 ^ b)) : 
    leading (refusedAt M x) = univ.filter fun s : Fin n => s.val < lead M x := by
  have e : (List.ofFn fun s => decide (s ∈ refusedAt M x)) = (List.ofFn x).map fun y => decide (M ≤ y.val) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun s => by simp [refusedAt])
  rw [leading, e, List.takeWhile_map, List.length_map]
  rfl

variable (Z : SeedEngine.Witness.Sizes) (pick : Fin Z.N → Bool) [Fact (Z.N ≤ 31)]

/-- Streams of blocks, where time shows the strings that a sampler refuses. -/
@[reducible] def tested : Long Z where
  reach _ := idle Z
  Plain n := Fin n → Fin blockCount → Block
  read := (blocked Z pick).read
  refused t i := leading ((blocked Z pick).refused t i)

/-- The streams in this form. -/
abbrev aesTested : Streaming (hashing Z) := (tested Z pick).streaming

theorem tested_reads (X) : (aesTested Z pick).long.Reads X (1 / 2 ^ 263) 1 := (tested Z pick).reads (near_any (blocked_near Z pick)) X

theorem tested_timed (X) : (aesTested Z pick).Timed X (1 / 2 ^ 263) 1 := (tested Z pick).timed (tested_reads Z pick X) (leak_any
  ((Proof.coded _ _ _ _ _ _ fun (m : (seedCode Z).Marks) i => leading (m i)).trans
    (seedRead_timed Z pick (M := 2 ^ 15 * 4) (n := blockCount) (w := 4) (by norm_num) blockPlace
      (Raw := ((blocked Z pick).reach 3).Pages Page × (blocked Z pick).Plain 3) (Equiv.uniqueProd _ _))))

variable (P : Setup.Setting) (enc : Key → Equiv.Perm Block) (F₀ : Key → (b : (aesParts Z pick P).B) → Given Z pick b.1.2)

/-- The form with AES for these streams. -/
def testedForm : Form (aesTested Z pick) P where
  π := aesParts Z pick P
  Y₀ b := Given Z pick b.1.2
  F₀ := F₀
  gen b := stretch Z pick enc b.1.2
  long b := Ciphered Z pick b.1.2
  Blk := Block
  κ := Key
  enc := enc
  counter := ⟨fun _ => blockCount, fun _ => counters, fun l => blocksAt Z pick _ l.2⟩
  parts := 3
  blocks := blockCount
  seeds := (aesForm Z pick P enc F₀).seeds
  count := (aesForm Z pick P enc F₀).count
  len _ := le_rfl
  plain := (aesForm Z pick P enc F₀).plain
  cipher := (aesForm Z pick P enc F₀).cipher

/-- The rule for stream `k` of a seed: its main blocks, and spare blocks after refusals. -/
def seedRule (k : Fin 3) : Probe (Fin blockCount) Block := (strung Z pick k).probe fun i => 1 * ((seedCode Z).kind i).m
/-- The rule for the long stream of another step: the `2¹⁵` main blocks, and no spare block. -/
def mainRule : Probe (Fin blockCount) Block := .spares (firstBlocks (2 ^ 15)).toList []

/-- The rules and the caps. Each use of a seed has a cap of its own. -/
def testedRules : Probes (testedForm Z pick P enc F₀).counter where
  probe l := match l.1.1.2 with
    | .inl _ => seedRule Z pick l.1.2
    | .inr _ => mainRule
  cap b := match b.1.2 with
    | .inl _ => mainBlocks b.2 + 312
    | .inr _ => 2 ^ 15
  beyond := 1 / 2 ^ 400

theorem asked_list {I V : Type} (l : List I) (t : I → V) (j : I) : j ∈ (Probe.spares l []).asked t ↔ j ∈ l := by
  induction l with
  | nil => exact iff_of_false (notMem_empty _) List.not_mem_nil
  | cons a l ih => rw [List.mem_cons, ← ih]; exact mem_insert

theorem asked_mainRule (t) : mainRule.asked t = firstBlocks (2 ^ 15) := Finset.ext fun j => (asked_list _ t j).trans mem_toList

theorem mainRule_capped : mainRule.Capped (2 ^ 15) (1 / 2 ^ 400) := by
  unfold Probe.Capped
  rw [filter_false_of_mem fun t _ => by rw [asked_mainRule]; exact (card_firstBlocks _).not_gt]
  rw [card_empty, Nat.cast_zero]
  positivity

theorem mean_refused (k : Fin 3) :
    ∑ i : {i // home Z i = k}, (1 - ((1 : ℕ) * (((seedCode Z).kind i).m : ℕ) : ℝ) / 2 ^ ((seedCode Z).kind i).bits) ≤ 28 := by
  let f (a : Lane) : ℝ := 1 - ((1 : ℕ) * (a.m : ℕ) : ℝ) / 2 ^ a.bits
  have f0 : f .bit = 0 := by norm_num [f, Lane.bits]
  have f1 : f .big = 8191 / 2 ^ 23 := by norm_num [f, Lane.bits, q]
  have f2 : f .small = 3 / 2 ^ 10 := by norm_num [f, Lane.bits]
  have pos (a) : 0 ≤ f a := by cases a <;> simp only [f0, f1, f2] <;> positivity
  have a : ((seedCode Z).tally .big : ℝ) ≤ 2 ^ 12 := by exact_mod_cast (tallies Z).2.1
  have b : ((seedCode Z).tally .small : ℝ) ≤ 2 ^ 13 := by exact_mod_cast (tallies Z).2.2
  calc _ = ∑ i ∈ univ.filter (home Z · = k), f ((seedCode Z).kind i) :=
        (sum_subtype _ (fun i => by simp only [mem_filter, mem_univ, true_and]) fun i => f ((seedCode Z).kind i)).symm
    _ ≤ ∑ i, f ((seedCode Z).kind i) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => pos _
    _ ≤ 28 := by
      rw [(seedCode Z).sum_kind f, Lane.sum_eq, f0, f1, f2]
      linarith

theorem seedRule_capped (sb : SpareBlocks) (k : Fin 3) : (seedRule Z pick k).Capped (mainBlocks k + 312) (1 / 2 ^ 400) := by
  refine (sb _ _ _ (fun _ => 1) (fun i : {i // home Z i = k} => ((seedCode Z).kind i).m) _ _ (strung Z pick k)).2 (fun i => ?_) _ ?_
  · generalize (seedCode Z).kind i = a
    cases a <;> norm_num [Lane.bits, q]
  · have a : (#(strung Z pick k).main : ℝ) ≤ mainBlocks k := by exact_mod_cast card_firstBlocks _
    have b := mean_refused Z k
    push_cast at b ⊢
    linarith

/-- Streams that agree on the blocks of the rules give the same values and show alike. -/
theorem seedRule_reads (sb : SpareBlocks) (w) {a a' : Fin 3 → Fin blockCount → Block}
    (h : ∀ k, ∀ j ∈ (seedRule Z pick k).asked (a k), a' k j = a k j) :
    (tested Z pick).read (w, a) = (tested Z pick).read (w, a') ∧ (tested Z pick).refused (w, a) = (tested Z pick).refused (w, a') := by
  have k (i) := ((sb _ _ _ (fun _ => 1) (fun j : {j // home Z j = home Z i} => ((seedCode Z).kind j).m) _ _ (strung Z pick (home Z i))).1
    _ _ (h _)).2 ⟨i, rfl⟩
  refine ⟨congrArg (seedCode Z).e (funext fun i => (k i).1.symm), funext fun i => ?_⟩
  have e := (k i).2
  rw [Nat.one_mul] at e
  exact (leading_refusedAt ..).trans ((congrArg (fun n => univ.filter fun s : Fin _ => s.val < n) e.symm).trans (leading_refusedAt ..).symm)

end SeedEngine.Specified.Witness.Size
