import Refine.MoulinMajorityFull.Proof.OpenMath
noncomputable section
namespace Refine.MoulinMajorityFull.Audit
open Finset MoulinMajority Moulin.Proof
open Common (q Fq)
variable {ι K : Type} [DecidableEq ι] [Field K] [DecidableEq K]

def rowsL (ls : List ι) (v : ι → ℕ → K) : List K := ls.flatMap fun j => (List.range 40).map (v j)
omit [DecidableEq ι] [Field K] [DecidableEq K] in
theorem rowsL_length (ls : List ι) (v : ι → ℕ → K) : (rowsL ls v).length = 40 * ls.length := by
  simp [rowsL, List.length_flatMap, Nat.mul_comm]
omit [DecidableEq ι] [DecidableEq K] in
theorem col_rowsL (ls : List ι) (v : ι → ℕ → K) {g : ℕ} (hg : g < 40) : colL (rowsL ls v) 40 g = ls.map (v · g) := by
  rw [colL, rowsL_length, Nat.mul_div_cancel_left _ (by decide)]
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons, ← ih]
    refine congrArg₂ _ ?_ (List.map_congr_left fun i _ => ?_)
    · rw [rowsL, List.flatMap_cons, List.getD_append _ _ _ _ (by simpa using hg)]; simp [hg]
    · rw [Function.comp, rowsL, List.flatMap_cons, List.getD_append_right _ _ _ _ (by simp; omega)]
      congr 1; simp; omega
omit [DecidableEq K] in
theorem fits_rowsL (x : ι → ℕ) (ls : List ι) (v : ι → ℕ → K) (f : ℕ) (hv : ∀ j, ∀ n ≥ 40, v j n = 0) :
    (∀ g < 40, FitsL (numL (ls.map x)) (colL (rowsL ls v) 40 g) f) ↔
      ∀ n, ∃ c : ℕ → K, ∀ j ∈ ls.toFinset, v j n = ∑ m ∈ range (f + 1), ((x j : ℕ) : K) ^ m * c m := by
  have one (g) (hg : g < 40) : FitsL (numL (ls.map x)) (colL (rowsL ls v) 40 g) f ↔
      ∃ c : ℕ → K, ∀ j ∈ ls.toFinset, v j g = ∑ m ∈ range (f + 1), ((x j : ℕ) : K) ^ m * c m := by
    rw [col_rowsL _ _ hg]
    refine exists_congr fun c => ?_
    simp only [List.mem_toFinset, List.forall_mem_iff_forall_getElem, numL, List.length_map]
    exact forall₂_congr fun j hj => by simp [List.getElem?_eq_getElem hj]
  refine ⟨fun h n => ?_, fun h g hg => (one g hg).2 (h g)⟩
  by_cases c : n < 40
  · exact (one n c).1 (h n c)
  · exact ⟨0, fun j _ => by simp [hv j n (by omega)]⟩

variable {x : ι → ℕ} {ls : List ι} (hls : ls.Nodup) (hx : Set.InjOn x {j | j ∈ ls}) (h128 : ∀ j ∈ ls, x j ≤ 128) {f : ℕ}
  (hf : f + 1 ≤ ls.length) {l : ι → Vals}
include hls hx h128 hf
theorem fit_halves (hl : ∀ j, ∀ n ≥ 40, l j n = 0) :
    (((FitL.atZero (ls.map x) f).read (rowsL ls fun j n => (l j n).1)).2 = none ∧
      ((FitL.atZero (ls.map x) f).read (rowsL ls fun j n => (l j n).2)).2 = none) ↔ (fit x ls.toFinset f l).isSome := by
  rw [fit_isSome_halves, ← fits_rowsL x ls _ f fun j n h => by rw [hl j n h]; rfl, ← fits_rowsL x ls _ f fun j n h => by rw [hl j n h]; rfl]
  exact and_congr
    (read_none (fitShape_new _ f _ (by simpa using hf)) (numL_nodup_fst hls hx h128) (by simp [rowsL_length, numL]))
    (read_none (fitShape_new _ f _ (by simpa using hf)) (numL_nodup_snd hls hx h128) (by simp [rowsL_length, numL]))
theorem fit_values {c : ℕ → Vals} (h : fit x ls.toFinset f l = some c) :
    ((FitL.atZero (ls.map x) f).read (rowsL ls fun j n => (l j n).1)).1 = (List.range 40).map (fun g => (c 0 g).1) ∧
      ((FitL.atZero (ls.map x) f).read (rowsL ls fun j n => (l j n).2)).1 = (List.range 40).map fun g => (c 0 g).2 := by
  constructor <;> rw [read_atZero_fst (length := 40) _ _ (by simpa using hf) (by simp [rowsL_length])] <;>
    refine List.map_congr_left fun g hg => ?_ <;> rw [col_rowsL _ _ (List.mem_range.1 hg)]
  · exact fitted_zero_fst hls hx h128 hf h g
  · exact fitted_zero_snd hls hx h128 hf h g
end Refine.MoulinMajorityFull.Audit
