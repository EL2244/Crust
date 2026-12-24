import Refine.LargeEngine.Proof.Unwedged.Column
/-! The corrections that the first list gives, column by column. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Wedge
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open large_engine.text (Text)
open seed_engine (Abort)
open Calls Supply
open Gr (aget)
open Roots (set_same set_other sget vget vget' vmut vmut' bne_val eq_val)

theorem getD_push (l : List (List ℕ)) (v : List ℕ) (k a : ℕ) :
    (((l ++ [v]).getD k []).getD a 0 : ℤ) = ((l.getD k []).getD a 0 : ℕ) + if k = l.length then ((v.getD a 0 : ℕ) : ℤ) else 0 := by
  rcases Nat.lt_trichotomy k l.length with c | rfl | c
  · rw [List.getD_append _ _ _ _ c, if_neg c.ne, add_zero]
  · simp
  · rw [List.getD_eq_default _ _ (show (l ++ [v]).length ≤ k by simpa using c), List.getD_eq_default _ _ c.le, if_neg c.ne', add_zero]
theorem sum_below {i s : ℕ} (h : i ≤ s) (f : ℕ → ℤ) : ∑ t ∈ range s, (if t < i then f t else 0) = ∑ t ∈ range i, f t := by
  rw [← sum_filter]; congr 1; ext; simp; omega
/-- The corrections that the columns l of the first list give. -/
def mirrored (T : ℕ → ℕ) (planes w s words : ℕ) (l : List (List ℕ)) : Grid :=
  let got (i c a : ℕ) : ℤ := ((l.getD (i * w + c - w) []).getD a 0 : ℕ)
  scatter planes ((List.range (s * w)).map fun k => T (k / w) * w + k % w) ⟨s * w, words, fun k a => let (i, c, d, b) := (k / w, k % w, a / s, a % s)
    if b < i then got i c (d * i + b) else if i < b then - got b c (d * b + i) else 0⟩
theorem mirrored_push (T : ℕ → ℕ) (planes words : ℕ) {w s i c : ℕ} (l : List (List ℕ)) (v : List ℕ) (hi : i < s) (hc : c < w)
    (e : l.length + w = i * w + c) (r a : ℕ) : (mirrored T planes w s words (l ++ [v])).val r a =
      (mirrored T planes w s words l).val r a + mirror T w s i c (fun a => (v.getD a 0 : ℕ)) r a := by
  have hit {j d : ℕ} (hj : 0 < j) (hd : d < w) : j * w + d - w = l.length ↔ j = i ∧ d = c := by
    have := Nat.le_mul_of_pos_left w hj
    have := spot_iff (a := j * w + d) (d := i) hc
    rw [block_div _ hd, block_mod _ hd] at this
    omega
  have cols (x : Grid) : (scatter planes ((List.range (s * w)).map fun k => T (k / w) * w + k % w) x).val r a =
      ∑ j ∈ range s, ∑ d ∈ range w, if T j * w + d = r then x.val (j * w + d) a else 0 := by
    simp only [scatter, List.length_map, List.length_range, sum_blocks]
    refine sum_congr rfl fun j hj => sum_congr rfl fun d hd => ?_
    rw [List.getD_eq_getElem _ _ (by simpa using index_lt (mem_range.1 hj) (mem_range.1 hd))]
    simp [block_div _ (mem_range.1 hd), block_mod _ (mem_range.1 hd)]
  rw [mirrored, mirrored, cols, cols, mirror, ← sum_below hi.le, ← sum_ite_eq_of_mem' _ i (fun _ => ite _ _ _) (mem_range.2 hi), ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_ite_eq_of_mem' _ c (fun _ => (_ - _ : ℤ)) (mem_range.2 hc), ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hd := mem_range.1 hd
  simp only [block_div _ hd, block_mod _ hd, getD_push]
  rcases Nat.lt_trichotomy (a % s) j with z | z | z
  · simp only [if_pos z, hit (show 0 < j by omega) hd]
    split_ifs <;> first | omega | (simp_all; done)
  · simp only [z, lt_irrefl, if_false]
    split_ifs <;> first | omega | (simp_all; done)
  · simp only [if_neg z.not_gt, if_pos z, hit (show 0 < a % s by omega) hd]
    split_ifs <;> first | omega | (simp_all [add_comm]; done)
theorem scatter_push (planes n : ℕ) {cols : List ℕ} {l : List (List ℕ)} (h : l.length = cols.length) (x : ℕ) (v : List ℕ) (r a : ℕ) :
    (scatter planes (cols ++ [x]) (.ofLists n (l ++ [v]))).val r a =
      (scatter planes cols (.ofLists n l)).val r a + if r = x then ((v.getD a 0 : ℕ) : ℤ) else 0 := by
  simp only [scatter, List.length_append, List.length_singleton, sum_range_succ, ofLists_val]
  congr 1
  · exact sum_congr rfl fun k hk => by rw [List.getD_append _ _ _ _ (mem_range.1 hk), List.getD_append _ _ _ _ (h ▸ mem_range.1 hk)]
  · simp [← h, eq_comm, h ▸ List.getElem?_concat_length (l := cols) (a := x)]
theorem ok_then {α β : Type} (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
theorem takeGrid_one (ρ : Ring) (bits n : ℕ) (l : Bits) :
    takeGrid ρ bits 1 n l = (fun y => (Grid.ofLists n [y.1], y.2)) <$> takeValues ρ bits n l := by
  rw [takeGrid]; cases h : takeValues ρ bits n l <;> simp [h] <;> rfl
/-- One more read after a fold of reads. -/
theorem fold_push {α β : Type} (f : β → α → Except Abort β) (b : β) (l : List α) (x : α) :
    (l ++ [x]).foldlM f b = l.foldlM f b >>= fun y => f y x := by simp

end Refine.LargeEngine.Proof.Wedge
