import Refine.Frazil.Proof.Draw.Adds
/-! # The words of a set, read in order -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof.Gr (nats_at)
variable {t : Tape} {l l' : List U64} {n «from» : ℕ} {runs : List (ℕ × ℕ)}

theorem Ahead.le (h : Ahead t l «from» runs) : «from» + 2 * blocksIn runs ≤ l.length := by
  induction runs generalizing «from» with
  | nil => simpa [blocksIn, Ahead] using h
  | cons r rs ih => have := ih h.2; simp only [blocksIn, List.map_cons, List.sum_cons] at *; omega
theorem Ahead.keeps (h : Ahead t l «from» runs) (k : Keeps n l' l) (hn : n ≤ «from») : Ahead t l' «from» runs := by
  induction runs generalizing «from» with
  | nil => show _ ≤ _; rw [k.1]; exact h
  | cons r rs ih =>
    refine ⟨⟨k.1 ▸ h.1.1, fun j hj => ?_⟩, ih h.2 (by omega)⟩
    rw [← h.1.2 j hj, nth, nth, nats_at, nats_at, k.2 _ (by omega)]
theorem Keeps.put (l s : List U64) (a : ℕ) : Keeps (a + s.length) (l.setSlice! a s) l :=
  ⟨List.length_setSlice! .., fun j hj => List.getElem!_setSlice!_suffix _ _ _ _ hj⟩
theorem WordsAt.holds {σ : Source} {a block count : ℕ} (h : WordsAt (σ.tape a) l «from» block count) (i k : ℕ) (hi : i + k ≤ count) {x y : ℕ}
    (hx : x = «from» + 2 * i) (hy : y = x + 2 * k) : Holds σ a (l.slice x y) (block + i) k := by
  have := h.1
  refine ⟨by simp [List.slice]; omega, fun j hj => ?_⟩
  rw [nth, nats_at, List.getElem!_slice _ _ _ _ (by omega), ← nats_at, show x + j = «from» + (2 * i + j) by omega]
  have e := h.2 (2 * i + j) (by omega)
  rw [nth] at e
  rw [e, show 16 * block + 8 * (2 * i + j) = 16 * (block + i) + 8 * j by omega]

theorem read_part (t : Tape) (i n a k : ℕ) (h : a + k ≤ n) : ((read t i n).drop a).take k = read t (i + a) k := by
  apply List.ext_getElem
  · simp [Mldsa.read]; omega
  · intro j h1 h2
    simp [Mldsa.read, Nat.add_assoc]
theorem wordsOf_append (a b : Common.Bytes) (k : ℕ) (h : a.length = 8 * k) : wordsOf (a ++ b) = wordsOf a ++ wordsOf b := by
  unfold wordsOf
  rw [List.length_append, h, show (8 * k + b.length) / 8 = k + b.length / 8 by omega, List.range_add, List.map_append, List.map_map,
    show 8 * k / 8 = k by omega]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.1 hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  · refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp]
    rw [show 8 * (k + i) = a.length + 8 * i by omega, List.drop_append, List.drop_of_length_le (by omega)]
    simp
theorem ahead_of_words (pre tail : List ℕ) (h : nats l = pre ++ wordsOf (runBytes t runs) ++ tail) : Ahead t l pre.length runs := by
  induction runs generalizing pre with
  | nil => have := congrArg List.length h; simp at this; show _ ≤ _; omega
  | cons r rs ih =>
    have lr : (read t (16 * r.1) (16 * r.2)).length = 8 * (2 * r.2) := by simp [Mldsa.read]; omega
    have lw : (wordsOf (read t (16 * r.1) (16 * r.2))).length = 2 * r.2 := by simp [wordsOf, lr]
    rw [runBytes, List.flatMap_cons, wordsOf_append _ _ _ lr, ← List.append_assoc] at h
    have len := congrArg List.length h
    simp only [nats_length, List.length_append, lw] at len
    refine ⟨⟨by omega, fun j hj => ?_⟩, ?_⟩
    · rw [nth, h, List.append_assoc, List.append_assoc, getElem!_pos _ _ (by simp [lw]; omega), List.getElem_append_right (by omega),
        List.getElem_append_left (by rw [lw]; omega)]
      simp only [wordsOf, List.getElem_map, List.getElem_range, Nat.add_sub_cancel_left]
      rw [read_part _ _ _ _ _ (by omega)]
    · have := ih (pre ++ wordsOf (read t (16 * r.1) (16 * r.2))) h
      rwa [List.length_append, lw] at this

theorem labelRuns_succ (block owner : ℕ → ℕ) (U g n : ℕ) : labelRuns block owner U g (n + 1) =
    (if U.testBit (owner g) then [] else [(block g, 26)]) ++ labelRuns block owner U (g + 1) n := by
  unfold labelRuns
  rw [List.range'_succ, List.filter_cons]
  cases U.testBit (owner g) <;> simp
theorem labelRuns_blocks (block owner : ℕ → ℕ) (U g n : ℕ) : blocksIn (labelRuns block owner U g n) ≤ 26 * n := by
  induction n generalizing g with
  | zero => simp [labelRuns, blocksIn]
  | succ n ih =>
    have := ih (g + 1)
    rw [labelRuns_succ]
    split <;> simp only [blocksIn, List.map_append, List.sum_append] at * <;> simp <;> omega

/-- A range of a slice or of a vector, borrowed and written back. -/
theorem slice_range (s : Slice U64) (a b : Usize) (h : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U64) s ⟨a, b⟩ ⦃ x back =>
      x.val = s.val.slice a.val b.val ∧ ∀ y : Slice U64, (back y).val = s.val.setSlice! a.val y.val ⦄ := by
  step as ⟨x, back, h1, _, h3⟩
  exact ⟨h1, fun y => by rw [h3]; simp [Slice.setSlice!]⟩
theorem vec_range (v : alloc.vec.Vec U64) (a b : Usize) (h : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U64) v ⟨a, b⟩ ⦃ x back =>
      x.val = v.val.slice a.val b.val ∧ ∀ y : Slice U64, (back y).val = v.val.setSlice! a.val y.val ⦄ := by
  step as ⟨x, back, h1, _, h3⟩
  exact ⟨h1, fun y => by rw [h3]; simp [alloc.vec.Vec.setSlice!, Slice.setSlice!, alloc.vec.Vec.val]⟩

end Refine.Frazil.Draw
