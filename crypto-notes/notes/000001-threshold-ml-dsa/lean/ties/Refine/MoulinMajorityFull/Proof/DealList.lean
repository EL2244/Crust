import Refine.MoulinMajorityFull.Proof.PointsMix
noncomputable section
namespace Refine.MoulinMajorityFull
open Finset MoulinMajority
open Moulin.Proof
open Common (q Fq)
variable {K : Type} [Field K]

theorem flatten_getD {rows : List (List K)} {c : ℕ} (hc : ∀ row ∈ rows, row.length = c) {i g : ℕ}
    (hi : i < rows.length) (hg : g < c) : rows.flatten.getD (c * i + g) 0 = (rows.getD i []).getD g 0 := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    have hr : r.length = c := hc r (by simp)
    rw [List.flatten_cons]
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
      simp
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by rw [hr]; nlinarith)]
      rw [show c * (i + 1) + g - r.length = c * i + g by rw [hr]; ring_nf; omega]
      simpa using ih (fun row h => hc row (by simp [h])) (by simpa using hi)

omit [Field K] in
theorem flatten_length {rows : List (List K)} {c : ℕ} (hc : ∀ row ∈ rows, row.length = c) :
    rows.flatten.length = rows.length * c := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatten_cons, List.length_append, ih fun row h => hc row (by simp [h]), hc r (by simp)]
    simp [Nat.succ_mul, add_comm]

theorem colL_flatten {rows : List (List K)} {c : ℕ} (hc : ∀ row ∈ rows, row.length = c) (hc0 : 0 < c) {g : ℕ}
    (hg : g < c) : colL rows.flatten c g = rows.map fun row => row.getD g 0 := by
  have hl : rows.flatten.length / c = rows.length := by rw [flatten_length hc, Nat.mul_div_cancel _ hc0]
  apply List.ext_getElem
  · rw [colL_length, hl, List.length_map]
  · intro n h1 h2
    have h2' : n < rows.length := by simpa using h2
    simp only [colL, List.getElem_map, List.getElem_range]
    rw [flatten_getD hc h2' hg]
    simp [List.getElem?_eq_getElem h2']

theorem mixApart_points (count width : ℕ) : MixApart count width width 1 := by
  intro g r g' r' _ hr _ hr' e
  simp only [one_mul] at e
  have h1 := congr_arg (· % width) e
  have h2 := congr_arg (· / width) e
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at h1
  have w : 0 < width := by omega
  simp only [Nat.mul_add_div w, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr', add_zero] at h2
  exact ⟨h2, h1⟩

end Refine.MoulinMajorityFull
