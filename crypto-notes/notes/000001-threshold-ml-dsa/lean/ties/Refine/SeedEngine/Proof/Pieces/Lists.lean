import Refine.SeedEngine.Statement.Pieces
import Refine.SeedEngine.Proof.Long
/-! # Runs that are written into a list one at a time -/
noncomputable section
namespace Refine.SeedEngine.Proof.Pieces
open Aeneas Aeneas.Std Rust Reader
open Common (Bytes)
open Refine.Mldsa (read)

section
variable {α : Type} (w : ℕ → List α)
/-- The first k runs, end to end. -/
def pre (k : ℕ) : List α := (List.range k).flatMap w
theorem pre_succ (k : ℕ) : pre w (k + 1) = pre w k ++ w k := by simp [pre, List.range_succ]
theorem pre_le {i k : ℕ} (h : i ≤ k) : (pre w i).length ≤ (pre w k).length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [pre_succ, List.length_append]; omega
theorem pre_lt {i k : ℕ} (h : i < k) : (pre w i).length + (w i).length ≤ (pre w k).length := by
  rw [← List.length_append, ← pre_succ]; exact pre_le w h
/-- The runs in S stand in v, and the places after all n runs are those of out. -/
def Done (n : ℕ) (out : List α) (S : ℕ → Prop) (v : List α) : Prop :=
  v.length = out.length ∧ (∀ i < n, S i → (v.drop (pre w i).length).take (w i).length = w i) ∧
    v.drop (pre w n).length = out.drop (pre w n).length
variable {w} {n : ℕ} {out v : List α} {S T : ℕ → Prop}
theorem Done.start : Done w n out (fun _ => False) out := ⟨rfl, fun _ _ h => h.elim, rfl⟩
theorem Done.mono (h : Done w n out S v) (e : ∀ i < n, T i → S i) : Done w n out T v := ⟨h.1, fun i hi t => h.2.1 i hi (e i hi t), h.2.2⟩
theorem Done.put (h : Done w n out S v) {k : ℕ} (hk : k < n) (hn : (pre w n).length ≤ out.length) :
    Done w n out (fun i => S i ∨ i = k) (v.setSlice! (pre w k).length (w k)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have b := pre_lt w hk
  have l : (v.take (pre w k).length).length = (pre w k).length := by rw [List.length_take]; omega
  have after : ∀ a, (pre w k).length + (w k).length ≤ a → (v.setSlice! (pre w k).length (w k)).drop a = v.drop a := fun a ha => by
    rw [put_eq _ _ _ (by omega), List.drop_append, List.drop_eq_nil_of_le (by rw [List.length_append, l]; omega), List.nil_append,
      List.length_append, l, List.drop_drop]
    congr 1; omega
  refine ⟨(put_length _ _ _ (by omega)).trans h1, fun i hi hs => ?_, (after _ b).trans h3⟩
  rcases lt_trichotomy i k with c | rfl | c
  · have := pre_lt w c
    rw [put_eq _ _ _ (by omega), List.append_assoc, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega), List.drop_take, List.take_take, min_eq_left (by omega)]
    exact h2 i hi (hs.resolve_right c.ne)
  · rw [put_eq _ _ _ (by omega), List.append_assoc, List.drop_left' l, List.take_left' rfl]
  · rw [after _ (pre_lt w c)]
    exact h2 i hi (hs.resolve_right c.ne')
theorem Done.all (h : Done w n out (fun _ => True) v) (hn : (pre w n).length ≤ out.length) : v = pre w n ++ out.drop (pre w n).length := by
  have : ∀ k ≤ n, v.take (pre w k).length = pre w k := fun k hk => by
    induction k with
    | zero => simp [pre]
    | succ k ih => rw [pre_succ, List.length_append, List.take_add, ih (by omega), h.2.1 k hk trivial]
  rw [← h.2.2, ← List.take_append_drop (pre w n).length v, this n le_rfl, List.drop_left]
end
theorem put_next {α : Type} (l x y : List α) (a : ℕ) (h : a + x.length + y.length ≤ l.length) :
    (l.setSlice! a x).setSlice! (a + x.length) y = l.setSlice! a (x ++ y) := by
  rw [put_eq _ y _ (by rw [put_length _ _ _ (by omega)]; omega), put_take _ _ _ (by omega), put_eq l (x ++ y) _ (by simp; omega),
    put_eq l x _ (by omega), List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append, List.drop_drop]
  have : (l.take a ++ x).length = a + x.length := by simp; omega
  rw [this, List.length_append, List.append_assoc (l.take a) x y]
  congr 2; omega
theorem put_nil {α : Type} (l : List α) (a : ℕ) : l.setSlice! a [] = l := by simp [List.setSlice!]
theorem pre_eq {α β : Type} [Inhabited β] (R : List β) (f : β → List α) (k : ℕ) (hk : k ≤ R.length) :
    pre (fun i => f R[i]!) k = (R.take k).flatMap f := by
  induction k with
  | zero => simp [pre]
  | succ k ih => rw [pre_succ, ih (by omega), List.take_succ_eq_append_getElem hk, getElem!_pos R k hk, List.flatMap_append, List.flatMap_singleton]

/-! ## Words and blocks -/
@[simp] theorem wordsOf_length (b : Bytes) : (wordsOf b).length = b.length / 8 := by simp [wordsOf]
theorem wordsOf_append (a b : Bytes) (h : a.length % 8 = 0) : wordsOf (a ++ b) = wordsOf a ++ wordsOf b := by
  rw [wordsOf, List.length_append, show (a.length + b.length) / 8 = a.length / 8 + b.length / 8 by omega, List.range_add, List.map_append,
    List.map_map, wordsOf, wordsOf]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.1 hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  · refine List.map_congr_left fun i _ => ?_
    rw [Function.comp, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 3; omega
theorem read_length (t : Tape) (i n : ℕ) : (read t i n).length = n := by simp [Refine.Mldsa.read]
theorem wordsOf_runs (t : Tape) (R : List (ℕ × ℕ)) : wordsOf (runBytes t R) = R.flatMap fun r => wordsOf (read t (16 * r.1) (16 * r.2)) := by
  induction R with
  | nil => simp [runBytes, wordsOf]
  | cons r R ih => rw [runBytes, List.flatMap_cons, wordsOf_append _ _ (by rw [read_length]; omega), List.flatMap_cons, ← ih, runBytes]
theorem flat_size {α : Type} (f : ℕ × ℕ → List α) (c : ℕ) (h : ∀ r, (f r).length = c * r.2) (R : List (ℕ × ℕ)) :
    (R.flatMap f).length = c * blocksIn R := by
  induction R with
  | nil => simp [blocksIn]
  | cons r R ih => rw [List.flatMap_cons, List.length_append, ih, h]; simp [blocksIn, mul_add]
theorem blocksIn_append (R T : List (ℕ × ℕ)) : blocksIn (R ++ T) = blocksIn R + blocksIn T := by simp [blocksIn]
theorem blocksIn_sub {R T : List (ℕ × ℕ)} (h : R.Sublist T) : blocksIn R ≤ blocksIn T := (h.map _).sum_le_sum (by simp)
/-- The blocks of a run. -/
def blocksOf (t : Tape) (r : ℕ × ℕ) : List Bytes := (List.range' r.1 r.2).map fun b => read t (16 * b) 16
theorem blocksOf_flat (t : Tape) (a c : ℕ) : (blocksOf t (a, c)).flatten = read t (16 * a) (16 * c) := by
  induction c with
  | zero => simp [blocksOf, Refine.Mldsa.read]
  | succ c ih =>
    rw [blocksOf, List.range'_concat, List.map_append, List.flatten_append, Nat.mul_succ, read_add, ← ih, blocksOf]
    simp [Nat.mul_add]
theorem blocks_flat (t : Tape) (R : List (ℕ × ℕ)) : (R.flatMap (blocksOf t)).flatten = runBytes t R := by
  induction R with
  | nil => simp [runBytes]
  | cons r R ih => rw [List.flatMap_cons, List.flatten_append, ih, blocksOf_flat t r.1 r.2, runBytes, runBytes, List.flatMap_cons]
theorem blocksOf_add (t : Tape) (a k m : ℕ) : blocksOf t (a, k + m) = blocksOf t (a, k) ++ blocksOf t (a + k, m) := by
  simp [blocksOf, ← List.range'_append_1]
/-- A list of blocks as bytes. -/
abbrev bs (l : List (Array U8 16#usize)) : List Bytes := l.map (bytes ·.val)
theorem bytes_flat (l : List (Array U8 16#usize)) : bytes (l.flatMap (·.val)) = (bs l).flatten := by
  rw [bytes, List.map_flatMap, List.flatMap_def]; rfl
theorem bs_of_flat {l : List (Array U8 16#usize)} {t : Tape} {a c : ℕ} (hl : l.length = c)
    (h : bytes (l.flatMap (·.val)) = read t (16 * a) (16 * c)) : bs l = blocksOf t (a, c) := by
  rw [bytes_flat, ← blocksOf_flat] at h
  refine List.eq_iff_flatten_eq.2 ⟨h, List.ext_getElem (by simp [hl, blocksOf]) fun i _ _ => ?_⟩
  simp [blocksOf, read_length]

end Refine.SeedEngine.Proof.Pieces
