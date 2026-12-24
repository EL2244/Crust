import Refine.MoulinHelped.Proof.Engine.OpenMath
import MoulinHelped.Proof.BytePack
import MoulinHelped.Proof.Game.Field.Small
open MoulinMajority MoulinHelped
noncomputable section
namespace Refine.Helped.Check
open Finset Moulin.Proof
open Common (Bytes Fq)
variable {ι K : Type} [_root_.Field K] (x : ι → ℕ) (ls : List ι) (f n : ℕ) (col : ι → ℕ → K)

def rowsOf : List K := ls.flatMap fun j => (List.range n).map (col j)
def Cols : Prop := ∀ k < n, ∃ c : ℕ → K, ∀ j ∈ ls, col j k = ∑ m ∈ range (f + 1), ((x j : ℕ) : K) ^ m * c m
omit [_root_.Field K] in
theorem rowsOf_length : (rowsOf ls n col).length = n * ls.length := by
  induction ls with
  | nil => rfl
  | cons a l ih => simp only [rowsOf, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢; simp [ih]; ring
theorem rowsOf_get {j k : ℕ} (hj : j < ls.length) (hk : k < n) : (rowsOf ls n col).getD (n * j + k) 0 = col ls[j] k := by
  induction ls generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    rw [rowsOf, List.flatMap_cons]
    cases j with
    | zero => rw [List.getD_append _ _ _ _ (by simpa)]; simp [List.getD_eq_getElem?_getD, hk]
    | succ j =>
      rw [List.getD_append_right _ _ _ _ (by simp; nlinarith)]
      simp only [List.length_map, List.length_range, List.getElem_cons_succ]
      rw [show n * (j + 1) + k - n = n * j + k by rw [Nat.mul_succ]; omega]
      exact ih (by simpa using hj)
theorem colL_rowsOf {k : ℕ} (hk : k < n) : colL (rowsOf ls n col) n k = ls.map (col · k) := by
  apply List.ext_getElem
  · simp [colL, rowsOf_length, Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt hk)]
  · intro j h1 h2
    simp only [colL, List.getElem_map, List.getElem_range]
    exact rowsOf_get ls n col (by simpa using h2) hk
variable [DecidableEq K]
def zeroOf (v : ι → K) : K := weighL (lagrL ((numL (ls.map x) : List K).take (f + 1)) 0) ((ls.map v).take (f + 1))
theorem read_values (hf : f + 1 ≤ ls.length) : ((FitL.atZero (ls.map x) f : FitL K).read (rowsOf ls n col)).1 =
    (List.range n).map fun k => zeroOf x ls f (col · k) := by
  rw [read_atZero_fst _ _ (by simpa) (length := n) (by simp [rowsOf_length])]
  exact List.map_congr_left fun k hk => by rw [colL_rowsOf ls n col (List.mem_range.1 hk)]; rfl
theorem read_fits (hf : f + 1 ≤ ls.length) (hn : (numL (ls.map x) : List K).Nodup) :
    ((FitL.atZero (ls.map x) f : FitL K).read (rowsOf ls n col)).2 = none ↔ Cols x ls f n col := by
  rw [FitL.atZero, read_none (fitShape_new _ f _ (by simpa)) hn (length := n) (by simp [rowsOf_length, numL])]
  refine forall₂_congr fun k hk => ?_
  rw [colL_rowsOf ls n col hk]
  refine exists_congr fun c => ⟨fun h j hj => ?_, fun h j hj => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
    simpa [numL, List.getD_eq_getElem?_getD, hi] using h i (by simpa [numL] using hi)
  · have hi : j < ls.length := by simpa [numL] using hj
    simpa [numL, List.getD_eq_getElem?_getD, hi] using h ls[j] (List.getElem_mem hi)
omit [DecidableEq K] in
theorem cols_add (m : ℕ) : Cols x ls f (n + m) col ↔ Cols x ls f n col ∧ Cols x ls f m fun j k => col j (n + k) :=
  ⟨fun h => ⟨fun k hk => h k (by omega), fun k hk => h _ (by omega)⟩, fun h k hk => if c : k < n then h.1 k c else by
    simpa only [show n + (k - n) = k by omega] using h.2 (k - n) (by omega)⟩
omit [DecidableEq K] in
theorem cols_congr {col' : ι → ℕ → K} (e : ∀ j ∈ ls, ∀ k < n, col j k = col' j k) : Cols x ls f n col ↔ Cols x ls f n col' :=
  forall₂_congr fun k hk => exists_congr fun _ => forall₂_congr fun j hj => by rw [e j hj k hk]

variable [DecidableEq ι]
theorem fit_cols (s : ℕ × ℕ) {l : ι → Vals} (hl : ∀ j ∈ ls, l j = cut s (l j)) : (fit x ls.toFinset f l).isSome ↔
    Cols x ls f s.1 (fun j k => (l j k).1) ∧ Cols x ls f s.2 fun j k => (l j k).2 := by
  rw [fit_isSome_halves]
  simp only [List.mem_toFinset]
  refine ⟨fun h => ⟨fun k _ => h.1 k, fun k _ => h.2 k⟩, fun h => ⟨fun k => ?_, fun k => ?_⟩⟩
  · by_cases c : k < s.1
    · exact h.1 k c
    · exact ⟨0, fun j hj => by rw [hl j hj]; simp [cut, c]⟩
  · by_cases c : k < s.2
    · exact h.2 k c
    · exact ⟨0, fun j hj => by rw [hl j hj]; simp [cut, c]⟩

theorem unpack_cut : ∀ (f : Form) (d : Bytes), MoulinHelped.unpack f d = cut f.span (MoulinHelped.unpack f d)
  | [], _ => by funext k; simp [MoulinHelped.unpack, cut, Form.span]; rfl
  | y :: l, d => by
    funext k
    have e := congrFun (unpack_cut l (d.drop (Form.size [y])))
    rw [Byte.span_cons]
    simp only [cut, MoulinHelped.unpack, cat, Prod.fst_add, Prod.snd_add] at e ⊢
    refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs with h1 h2 <;> first | rfl | omega | skip
    · rw [e]; dsimp only; rw [if_neg (by omega)]
    · rw [e]; dsimp only; rw [if_neg (by omega)]
theorem unpack_head (y : Bool × ℕ) (l : Form) (d : Bytes) :
    cut (span y) (MoulinHelped.unpack (y :: l) d) = MoulinHelped.unpack [y] (d.take (Form.size [y])) := by
  funext k
  simp only [cut, MoulinHelped.unpack, cat, List.take_take, min_self]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> rfl
theorem unpack_tail (y : Bool × ℕ) (l : Form) (d : Bytes) :
    skip (span y) (MoulinHelped.unpack (y :: l) d) = MoulinHelped.unpack l (d.drop (Form.size [y])) := by
  funext k
  simp [skip, MoulinHelped.unpack, cat]
theorem unpack_vector (y : Bool × ℕ) (post : Form) : ∀ (pre : Form) (d : Bytes),
    MoulinHelped.unpack [y] ((d.drop (Form.size pre)).take (Form.size [y])) = cut (span y) (skip pre.span (MoulinHelped.unpack (pre ++ y :: post) d))
  | [], d => by rw [← show d = d.drop (Form.size []) from rfl, ← unpack_head y post]; funext k; simp [cut, skip, Form.span]
  | x :: pre, d => by
    rw [show Form.size (x :: pre) = Form.size [x] + Form.size pre by simp [Form.size], ← List.drop_drop,
      unpack_vector y post pre, ← unpack_tail x, Byte.span_cons]
    funext k; simp [cut, skip, Nat.add_assoc]
end Refine.Helped.Check
