import Refine.MoulinMajorityFull.Proof.CodeMath
import Refine.MoulinMajorityFull.Proof.OpenMath
import Refine.MoulinMajorityFull.Proof.StreamKept
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Finset MoulinMajority Moulin.Proof
open Common (q Fq)
variable {ι : Type} [DecidableEq ι]

def rowsN {K : Type} (ls : List ι) (n : ℕ) (v : ι → ℕ → K) : List K := ls.flatMap fun j => (List.range n).map (v j)
omit [DecidableEq ι] in
theorem rowsN_length {K : Type} (ls : List ι) (n : ℕ) (v : ι → ℕ → K) : (rowsN ls n v).length = n * ls.length := by
  simp [rowsN, List.length_flatMap, Nat.mul_comm]
omit [DecidableEq ι] in
theorem col_rowsN {K : Type} [_root_.Field K] (ls : List ι) (n : ℕ) (v : ι → ℕ → K) {g : ℕ} (hg : g < n) :
    colL (rowsN ls n v) n g = ls.map (v · g) := by
  have hn : 0 < n := by omega
  rw [colL, rowsN_length, Nat.mul_div_cancel_left _ hn]
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons, ← ih]
    refine congrArg₂ _ ?_ (List.map_congr_left fun i _ => ?_)
    · rw [rowsN, List.flatMap_cons, List.getD_append _ _ _ _ (by simpa using hg)]; simp [hg]
    · rw [Function.comp, rowsN, List.flatMap_cons, List.getD_append_right _ _ _ _ (by simp; nlinarith)]
      congr 1; simp; rw [Nat.mul_add, Nat.mul_one]; omega
omit [DecidableEq ι] in
theorem fitsL_rowsN {K : Type} [_root_.Field K] (x : ι → ℕ) (ls : List ι) (n : ℕ) (v : ι → ℕ → K) (f : ℕ) {g : ℕ}
    (hg : g < n) : FitsL (numL (ls.map x)) (colL (rowsN ls n v) n g) f ↔
      ∃ c : ℕ → K, ∀ j ∈ ls, v j g = ∑ m ∈ range (f + 1), ((x j : ℕ) : K) ^ m * c m := by
  rw [col_rowsN _ _ _ hg]
  refine exists_congr fun c => ?_
  simp only [List.forall_mem_iff_forall_getElem, numL, List.length_map]
  exact forall₂_congr fun j hj => by simp [List.getElem?_eq_getElem hj]

theorem fitted_coef_fst {x : ι → ℕ} {ls : List ι} (hls : ls.Nodup) (hx : Set.InjOn x {j | j ∈ ls})
    (h128 : ∀ j ∈ ls, x j ≤ 128) {f : ℕ} (hf : f + 1 ≤ ls.length) {l : ι → Vals} {c : ℕ → Vals}
    (h : fit x ls.toFinset f l = some c) {r : ℕ} (hr : r ≤ f) (n : ℕ) :
    weighL ((coefL ((numL (ls.map x) : List Moulin.Fp).take (f + 1)) f).getD r []) ((ls.map fun j => (l j n).1).take (f + 1)) =
      (c r n).1 := by
  refine weighL_coefL_of_curve (ps := numL (ls.map x)) (vs := ls.map fun j => (l j n).1) (c := fun m => (c m n).1)
    (numL_nodup_fst hls hx h128) (by simpa [numL] using hf) (by simpa using hf) ?_ hr
  intro j hj
  have hjl : j < ls.length := by omega
  have e := fit_spec h (ls[j]) (by simp)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hjl, Option.map_some,
    Option.getD_some, numL]
  rw [e, curve_apply]; simp [Prod.fst_sum]
end Refine.MoulinMajorityFull.Packed
