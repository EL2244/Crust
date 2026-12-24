import MoulinTables.Proof.Shifts
import MoulinCores.Witness.Shifts

/-! # Shifts near the limit, and above it

A key and a challenge pass both tests with a weighted length of 3,139.996, so the bound 3,140 is nearly reached. Each of the two tests is needed. -/
namespace MoulinTables.Witness
open Common Common.Negacyclic Finset
open MoulinCores (Chal sideSquares)
open MoulinCores.Witness (ofList runList runChallenge fullList autoL autoL_eq autos autos_getD sideL side_eq sideL_congr admitted_eq runAutos
  run_autos run_eq fullAutos full_autos)
set_option maxRecDepth 4000

/-- Polynomials from their lists. -/
def ofRows {m : ℕ} (l : List (List ℤ)) (i : Fin (m * 256)) : ℤ := (l.getD (i.val / 256) []).getD (i.val % 256) 0
def edgeList : List ℤ := [
  0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,-1,0,1,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,-1,0,-1,0,0,
  0,0,0,0,0,1,0,1,0,0,-1,0,-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,-1,0,0,1,-1,0,0,1,0,0,-1,1,0,1,0,0,0,0,-1,0,1,0,0,-1,1,0,0,0,0,0,0,-1,1,1,
  0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,-1,0,0,
  0,0,0,-1,0,0,0,0,0,0,1,-1,0,1,1,0,0,0,0,0,0,-1,0,0,0,0,0,1,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,-1,0,0,-1,0,0,0,0,0,0,0]
def row0 : List ℤ := [
  -4,-3,4,-4,-1,-2,1,-4,2,-3,-4,1,3,1,-4,2,3,-3,2,0,3,-1,1,-4,0,3,4,-3,0,3,-3,0,2,-2,2,-1,-1,3,0,2,-2,-3,-1,4,-3,4,-1,4,3,1,-4,1,3,1,-2,-2,2,3,-4,0,1,3,-1,2,
  -2,2,1,-3,-2,-3,-4,4,-1,0,-1,-3,1,-4,0,-4,-3,-3,-2,4,4,1,0,2,-2,-1,2,3,3,-4,2,0,-4,-1,-1,-1,4,2,3,3,0,-1,4,-4,1,-1,1,0,-1,2,3,1,0,0,0,4,-1,-1,1,-1,1,-2,-3,4,
  -1,3,0,-2,-2,2,3,3,-2,2,-2,4,-3,1,4,-1,2,-3,-4,-4,-2,-1,-1,4,-2,3,0,-4,-2,-3,-4,4,-1,-1,0,-1,4,0,4,-3,-4,3,-4,3,-3,4,0,-2,4,4,-4,-2,-1,1,4,3,-3,4,3,-1,3,-2,1,-1,
  0,-3,-4,0,2,0,-2,-2,2,-2,1,0,4,-3,1,-4,-1,4,-3,-2,3,-3,-1,-3,-3,1,-4,1,-2,-4,-2,3,-1,1,-4,2,-4,-4,3,-4,3,3,-2,-1,-3,4,3,1,3,3,4,-4,1,2,1,1,2,-2,-2,1,-3,-3,2,-2]
def row1 : List ℤ := [
  3,1,-4,3,3,0,0,3,-3,-4,0,-2,-3,-3,3,-4,-2,-3,-3,4,-4,2,-4,-1,1,1,3,-1,-1,0,-2,-1,0,1,-4,3,-1,3,4,2,-2,1,4,2,1,-1,2,4,4,2,0,0,-4,4,3,1,1,-2,-1,1,-3,-2,-4,1,
  3,3,4,-4,0,-2,-1,-3,2,-2,-1,1,1,3,3,2,-3,-3,-3,4,-2,2,-4,4,-1,3,-4,3,1,2,3,-2,3,4,1,-1,4,-2,3,-2,-4,2,-4,4,2,0,-4,3,2,-1,-4,2,-2,4,3,1,-4,-1,-3,4,4,0,3,-4,
  -3,-1,3,-3,3,0,4,2,1,-3,1,-4,-3,-3,3,-2,2,2,2,1,-3,-3,-4,-2,3,-2,-1,-4,-3,3,-4,-3,-4,2,4,1,-1,-1,-2,2,-4,-3,-4,-1,-1,-1,3,0,-2,0,-4,4,3,-1,1,1,0,0,4,4,-3,4,-4,-4,
  0,1,-2,-3,-3,1,-3,0,1,-1,2,1,-1,-2,0,2,-2,-3,2,-4,-1,4,1,3,-4,-3,0,-4,0,-4,-4,3,-2,4,4,-3,4,3,1,2,2,1,-4,-2,1,4,4,-4,-2,-2,0,4,0,3,0,-4,3,-4,-2,-4,1,1,2,-3]
def row2 : List ℤ := [
  0,-1,0,0,0,2,-2,-4,-4,2,3,-3,1,1,-4,-3,2,-1,-1,1,0,-3,-1,2,-1,2,-1,-1,2,-4,4,3,-2,-4,0,4,0,0,0,-3,1,2,3,1,-4,-1,-1,3,4,0,2,-1,-4,3,-1,3,-3,-2,-4,4,3,-1,-4,-3,
  -1,-2,-1,2,4,0,-4,-2,-1,0,1,-4,4,1,0,-4,2,2,1,-4,-4,2,1,-3,-3,3,-3,3,3,4,-1,4,0,-2,4,-2,1,4,-4,2,-1,2,4,-2,-3,-4,2,-1,-1,2,1,1,0,-2,2,1,-2,4,-4,-3,-2,-3,2,-1,
  1,4,1,-4,-1,4,-2,-2,-3,1,1,-1,2,2,3,-2,-3,-1,2,2,-1,-1,3,-2,4,-1,-2,-2,-4,0,0,-3,1,1,2,-3,4,4,-1,2,1,2,4,1,1,-3,-1,-4,0,-4,2,3,0,4,-1,-3,0,3,1,-2,1,1,-4,1,
  -1,-2,2,-4,-4,-1,-4,-2,3,4,1,2,4,1,4,-1,-3,2,4,1,2,1,4,0,3,-2,0,2,-2,-3,2,2,-2,-1,3,3,0,-4,2,2,0,0,-3,-1,-4,3,3,0,4,0,2,-2,-1,0,4,-2,-3,1,1,3,0,-2,-2,1]
def row3 : List ℤ := [
  0,-3,-2,4,-1,-2,-3,-4,-2,-4,-1,-3,-1,-1,-1,0,3,3,-3,-2,0,1,0,3,-3,2,0,2,-4,-2,3,1,3,4,0,-3,-1,4,1,-2,-2,-2,-4,-1,2,-4,2,-1,3,-4,4,-3,4,-2,-4,0,3,1,0,-3,-4,1,-1,-4,
  3,0,0,4,-1,4,-1,-4,0,-2,1,4,3,0,-2,4,-4,4,3,1,3,0,2,3,2,-3,-4,-4,2,-4,3,0,3,-4,3,1,2,4,4,-3,-2,4,-3,-3,2,0,0,-3,-3,-3,-3,-4,1,0,-2,1,0,1,3,-2,-3,-3,-4,-1,
  1,0,-3,2,2,2,3,-2,3,-1,0,0,-1,1,-4,2,4,0,-2,3,1,2,0,-3,2,-2,-4,-4,-4,2,-2,-3,2,-3,-2,1,-2,-4,-2,-3,1,3,-3,3,-2,-4,3,-3,-2,-2,-3,-2,-2,1,1,3,1,1,-3,-4,-1,4,-2,3,
  4,0,-4,-2,-2,4,4,-1,2,-3,-1,0,-2,2,-3,-4,2,4,2,4,-3,3,-4,-1,2,4,-4,4,-3,1,2,-1,-2,-1,-3,2,-3,4,1,-3,1,-4,-2,-3,4,-1,-3,0,0,-3,3,-1,2,-3,2,-1,1,1,3,3,2,3,-1,-1]
def row4 : List ℤ := [
  -1,4,3,-1,3,-3,4,1,-3,-1,4,-2,-4,4,-3,2,-1,1,-2,4,-2,-3,-1,2,4,-1,0,4,4,-2,0,-1,-4,1,1,4,4,2,-2,2,2,3,0,-1,-2,4,-2,-4,4,-3,2,-4,-1,-3,-3,2,-2,-3,3,1,-3,2,4,-3,
  1,4,-1,3,3,2,1,-3,3,-2,2,-1,-2,2,-1,0,0,-2,0,2,-4,-4,4,1,-3,4,4,1,-3,-1,1,0,2,4,1,-1,-1,3,-4,-3,1,-2,4,-1,-4,-3,-3,-3,-4,-1,-1,3,4,0,2,-4,3,3,-1,3,2,3,-4,-4,
  -4,-3,1,-1,4,-1,1,-3,-2,3,-2,4,1,3,2,-2,0,-1,-1,-3,1,2,4,0,-3,2,2,1,-4,-3,-1,3,3,0,-3,-1,4,-4,0,-1,0,1,1,-3,-4,4,1,3,4,3,-2,4,-4,4,4,2,4,-1,-4,0,3,0,3,0,
  -3,-1,-2,-3,-3,-1,-3,2,-3,2,4,2,3,3,4,-3,1,-4,3,-1,4,-4,0,-1,-3,-3,0,-3,-2,0,0,3,1,-3,-4,3,-2,4,1,0,4,-1,-4,-4,2,-4,0,-3,-2,-2,-1,4,4,3,-1,-3,1,1,2,-3,4,-1,1,2]
def row5 : List ℤ := [
  3,2,-3,-2,4,-2,1,-3,2,-4,-1,2,3,4,3,-4,4,3,-1,-1,-4,-2,0,4,3,-1,2,4,-1,1,0,-3,-3,0,3,1,2,0,-4,-4,1,-4,3,4,-2,0,-3,4,0,0,2,2,-4,0,-2,3,-1,0,-2,2,1,1,-4,-4,
  0,2,2,1,0,2,0,-3,4,3,-1,-4,-1,-3,4,0,-2,-4,-4,1,2,-2,1,-4,1,-3,4,1,-3,-2,1,1,-2,-1,2,2,3,-3,-2,0,-1,1,-4,2,1,2,-4,3,-4,1,0,-1,-4,2,-4,1,-2,-3,-1,-2,-3,-3,-4,3,
  3,1,-4,-4,0,1,-1,1,4,-3,4,3,3,0,4,1,-3,1,1,-3,-1,3,-2,-1,4,-3,-1,-2,-2,-1,2,-4,4,-3,2,2,-3,3,-3,-2,-4,0,0,1,0,-4,-1,3,-3,3,-3,-2,-3,-1,-2,-2,-1,0,-1,-4,-1,2,1,1,
  -4,3,-2,3,0,3,3,-3,0,0,-3,-1,-1,0,1,4,-4,-1,4,0,2,-3,0,2,2,1,-3,-2,2,-1,-1,-2,-3,-1,-1,4,-3,-4,2,1,4,-3,2,-4,-3,-4,-4,1,3,4,-3,2,-1,-2,3,2,-4,2,4,-4,3,4,-4,-4]
def row6 : List ℤ := [
  4,4,-1,1,-3,-4,0,-4,2,2,4,0,3,-4,2,-4,-4,-4,-2,-3,3,-3,-3,1,1,-3,2,2,3,0,0,3,3,-4,4,2,4,-4,-4,-3,1,-1,-2,1,4,-1,-2,1,2,-3,-1,4,2,4,4,-2,-3,0,0,2,-3,1,4,0,
  1,0,0,-1,2,-1,1,-3,-1,-4,1,-1,3,-4,4,4,-3,-4,-1,-1,3,3,-3,1,-1,-1,-2,4,1,-2,1,-4,2,3,-4,0,-2,-2,-3,-2,1,0,1,3,-3,2,4,-4,-2,-3,-1,-2,-3,-1,2,4,1,1,1,-2,-2,3,-4,-3,
  -3,-4,-2,2,-4,0,0,2,2,2,-4,2,3,1,-3,-1,4,-2,-1,-4,4,-1,2,2,-1,-1,4,1,3,-1,-3,-4,-1,4,-1,2,1,0,-2,4,-4,0,3,-1,-3,1,-3,2,0,-2,-4,2,-2,0,0,1,4,-3,2,1,4,-2,-2,-4,
  4,1,4,2,4,4,-2,1,4,1,1,-1,0,0,-4,-2,-2,1,-4,-2,-3,3,-4,3,1,0,1,-1,1,2,2,4,3,2,0,-4,3,-2,-1,2,1,2,4,3,1,-1,0,3,2,3,4,0,-3,-2,3,-1,0,0,4,3,0,4,-4,-1]
def row7 : List ℤ := [
  1,1,-3,4,0,-2,-3,-3,-4,3,0,-3,2,-4,4,0,4,-4,0,-3,4,-2,3,4,2,1,0,-2,3,3,-3,4,4,2,-2,1,3,-2,4,2,-4,-1,-3,-2,3,-3,1,-2,4,3,-1,-4,-3,0,4,-1,1,4,-1,-3,3,0,2,1,
  -2,3,4,-4,-3,-3,4,0,-4,0,-4,-1,2,-1,2,-3,4,2,-1,-1,-4,-2,1,-2,-2,2,3,3,-4,-1,-3,-3,-1,4,-2,3,1,1,-2,2,-1,-1,1,1,-2,0,-4,2,3,-2,3,2,-4,-4,-3,4,-4,2,0,-2,-3,0,-4,1,
  1,4,-3,-3,0,4,0,-1,4,2,-3,-4,-1,-3,1,-3,-3,-1,1,3,4,-2,2,-3,-4,-4,2,1,2,2,0,-2,4,-3,-1,4,-1,2,4,3,1,-3,0,-4,3,-4,-2,-4,-2,-2,4,-4,4,4,4,-3,3,1,2,2,-4,-2,0,4,
  1,-3,4,-2,-4,-2,0,2,0,-2,0,2,1,4,-2,4,0,4,4,2,3,1,4,-4,-2,-4,3,1,-3,-4,2,-4,2,-2,3,-4,3,4,4,0,-3,-3,0,-4,4,3,0,-3,-2,2,4,3,-3,0,4,-3,-4,0,4,0,-4,-2,-4,1]
def row8 : List ℤ := [
  1,-3,-1,2,4,3,-1,0,0,-3,-4,3,-3,4,-3,-4,-1,3,2,-3,-4,-4,-1,3,2,4,-2,1,2,-4,1,3,-4,-4,-3,-3,0,3,-4,-2,1,-2,-2,-1,0,3,-2,-1,-1,1,-3,-1,3,-3,-1,-2,-2,-4,1,-4,0,0,1,-1,
  1,-3,-2,-3,-2,-3,-4,-3,-3,0,-1,1,-4,2,-4,2,3,2,1,0,3,-4,4,3,-2,-1,-4,-1,-1,-2,1,-2,0,-3,-1,2,-1,-1,-1,3,-2,-1,-2,2,3,4,-1,2,2,-1,2,0,-3,-2,2,-4,2,-3,-3,2,-3,-3,-4,-2,
  -2,3,-3,2,-4,4,1,3,4,2,-1,-4,1,-1,-1,0,1,-4,-4,4,4,-2,-1,-1,4,4,-4,-3,3,-1,-1,-2,-1,2,2,1,-4,1,3,4,-3,-1,2,2,1,-4,1,-3,3,-4,4,4,-1,-1,-3,-2,1,2,-3,-4,-1,4,-1,2,
  4,3,1,3,-4,3,-3,-3,-2,4,-2,-4,-4,-2,2,-4,3,2,-4,-1,0,0,-4,2,-2,-2,2,0,-2,-4,-4,4,-4,-1,-4,-3,-3,-4,-1,1,-3,-2,3,-3,2,-4,1,4,-1,2,1,0,2,3,4,0,4,-2,0,4,4,1,-3,0]
def row9 : List ℤ := [
  0,1,0,4,-2,2,-4,3,0,2,2,1,2,-4,-2,2,2,-4,2,-4,0,0,2,-3,0,4,3,-3,-4,2,4,0,2,-3,0,1,3,2,2,-1,-1,0,-4,2,-4,-2,-2,3,1,2,-2,0,0,-1,0,-4,1,-2,-2,2,-2,-2,3,-2,
  -3,3,4,-1,-2,-3,4,-4,-4,-3,0,2,-4,0,-2,-2,3,-3,0,1,2,-2,-4,1,0,-1,3,-4,-3,-2,-3,4,2,0,2,-4,2,-4,0,-1,-3,4,-2,4,2,2,3,-4,4,2,3,3,-4,3,2,-4,-4,4,4,3,-2,-3,-2,4,
  -4,-2,-2,0,-2,1,-2,-1,4,3,-2,0,-4,4,3,2,-1,1,-4,4,-4,0,-4,-3,1,-1,2,-2,4,1,-1,0,-2,0,-1,1,-4,-2,-4,1,-2,-2,1,3,-1,-2,2,4,0,-4,3,-1,2,3,-2,3,-3,0,3,-1,-4,-3,4,1,
  -1,1,-4,0,1,0,4,1,4,4,-2,-4,2,1,2,-3,1,1,3,4,-2,0,0,-4,0,0,-3,4,1,-3,3,-1,4,1,-1,3,4,-4,3,-4,2,-3,3,-2,4,-1,1,-2,-2,-1,-3,-4,-4,-4,-3,2,0,-1,3,-3,3,2,2,-3]
def row10 : List ℤ := [
  1,-3,0,3,-3,-4,-3,4,1,-3,-4,1,-1,-4,4,-1,0,-4,-4,-4,4,2,-3,-2,1,4,-3,-3,1,3,3,-4,-2,4,0,-4,-3,4,2,0,-1,0,3,-4,1,-3,-3,-4,4,0,4,-2,-1,3,-3,4,3,1,-4,-1,-4,4,-2,1,
  -1,0,2,2,4,0,2,-4,-4,-3,3,-1,0,-2,-3,2,3,2,-4,-3,4,3,4,0,-2,4,1,-2,0,2,0,-3,4,4,1,0,1,2,3,0,3,-3,2,-1,-3,1,-4,-2,2,2,-2,3,0,-1,2,2,-1,-3,1,0,-3,-4,-4,-3,
  3,4,0,-3,-4,2,-4,-3,-3,4,4,0,1,4,-3,2,-4,3,0,3,4,-4,-1,-4,-3,3,4,0,-4,2,-4,2,3,0,1,-4,-1,4,4,-4,2,2,4,-3,-1,-1,-2,2,-2,-2,3,-4,-1,2,4,2,-4,-4,2,-4,2,3,1,-3,
  1,-4,-2,-3,0,4,2,0,1,-1,2,1,4,2,-1,-2,-3,0,-3,3,-2,-3,-2,2,-1,-2,3,2,-2,-1,-2,0,-4,1,2,-1,2,-1,3,2,-2,0,2,-3,2,3,4,-1,0,2,0,-2,-4,-4,-2,-2,-1,3,4,4,0,4,4,-3]
def firstRows : List (List ℤ) := [row0, row1, row2, row3, row4]
def secondRows : List (List ℤ) := [row5, row6, row7, row8, row9, row10]
/-- A challenge of 49 signs at the limit of the filter. -/
def edgeChallenge : Chal := ofList edgeList
/-- A key with entries in `[-4, 4]`, found by a search. -/
def alignedKey : Pair := (ofRows firstRows, ofRows secondRows)
/-- The key with 16 fours in a row in each polynomial. -/
def runKey : Pair := (ofRows (List.replicate 5 (runList 16 4)), ofRows (List.replicate 6 (runList 16 4)))
/-- A key whose entries are all `±4`. -/
def fullKey : Pair := (ofRows (List.replicate 5 fullList), ofRows (List.replicate 6 fullList))

/-! ## Products on lists, which the kernel can run -/
def polys {m : ℕ} (s : Vec m ℤ) : List (List ℤ) := List.ofFn fun l => List.ofFn (elt s l)
/-- The coefficients 0 to 127 of `∑ s_l s_l*`. -/
def sums (l : List (List ℤ)) : List ℤ := (List.range 128).map fun k => (l.map (autoL · k)).sum
/-- Coefficient `k` of `Γ`, from the two sums. -/
def gramL (a b : List ℤ) (k : ℕ) : ℤ := a.getD k 0 + 12 * b.getD k 0
theorem cross_sums {m : ℕ} (s : Vec m ℤ) (k : Fin 256) (h : k.val < 128) : cross s s k = (sums (polys s)).getD k 0 := by
  rw [sums, List.getD_eq_getElem _ _ (by simpa using h)]
  simp only [cross_apply, autoL_eq, polys, List.map_ofFn, List.sum_ofFn, Function.comp, List.getElem_map, List.getElem_range]
theorem gram_sums (s : Pair) (k : Fin 256) (h : k.val < 128) : gram s k = gramL (sums (polys s.1)) (sums (polys s.2)) k := by
  rw [gramL, ← cross_sums _ _ h, ← cross_sums _ _ h]; simp [gram]
theorem side_gram (s : Pair) (f : Fin 256 → ℤ) (g : ℕ → ℤ) (h : ∀ k : Fin 256, k.val < 128 → f k = g k) :
    ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, f k * gram s k = sideL g (gramL (sums (polys s.1)) (sums (polys s.2))) := by
  rw [← side_eq]
  exact sum_congr rfl fun k hk => by have := (mem_filter.1 hk).2.2; rw [h k (by omega), gram_sums s k (by omega)]
theorem keyTest_iff (s : Pair) : KeyTest s ↔ let g := gramL (sums (polys s.1)) (sums (polys s.2)); g 0 ≤ 138100 ∧ sideL g g ≤ 1912958658 := by
  simp only [KeyTest, sideSquares, sq, side_gram s _ _ (gram_sums s), gram_sums s 0 (by decide), Fin.val_zero]
/-- The weighted squared length `‖ν₁‖² + 12 ‖ν₂‖²`. -/
def weighted (ν : Pair) : ℤ := ∑ i, ν.1 i ^ 2 + 12 * ∑ i, ν.2 i ^ 2
theorem weighted_eq (c : Chal) (s : Pair) : weighted (shift c s) = let g := gramL (sums (polys s.1)) (sums (polys s.2))
    (autos (List.ofFn c)).getD 0 0 * g 0 + 2 * sideL ((autos (List.ofFn c)).getD · 0) g := by
  have a (k : Fin 256) (h : k.val < 128) : mul c (conj c) k = (autos (List.ofFn c)).getD k 0 := (autoL_eq c k).trans (autos_getD _ h)
  rw [weighted, square_gram, dot_self_conj (conj_mul_conj c) (conj_gram s), side_gram s _ ((autos (List.ofFn c)).getD · 0) a, a 0 (by decide), gram_sums s 0 (by decide)]; rfl
theorem sums_replicate (n : ℕ) (l : List ℤ) : sums (List.replicate n l) = (autos l).map ((n : ℤ) * ·) := by
  simp [sums, autos]

def edgeAutos : List ℤ := [
  49,-1,-1,-7,4,2,1,-6,2,-1,-1,-5,2,6,-2,-1,-5,0,3,3,-1,0,2,2,0,2,3,2,0,-2,2,2,4,-1,3,0,1,1,-2,0,-8,-1,-2,2,3,2,-7,1,
  1,7,-3,1,2,2,-1,-1,7,3,-2,-1,0,1,-1,-4,3,-1,-3,-3,-2,0,-4,-2,0,0,0,-2,-1,5,5,1,3,-3,0,3,-4,0,2,0,-2,-3,-1,2,0,-1,-9,-3,
  -1,3,1,0,0,5,-9,2,-3,10,-4,-2,-4,6,2,2,0,4,-2,-1,3,-1,-1,-3,-4,0,0,-5,-2,-2,-1,-1]
def firstSums : List ℤ := [
  8692,-193,141,-138,-416,189,54,-53,7,117,18,-201,102,-32,-101,-195,-744,151,161,133,-42,237,-260,32,
  158,-283,-190,87,-159,112,-572,-180,-16,-242,-316,107,-195,-265,114,97,205,-25,-40,-311,125,185,46,-196,
  130,136,138,526,255,402,-47,156,-265,-506,448,367,-441,472,-164,137,314,-19,55,-244,48,323,179,90,
  -333,147,-559,-76,-26,-463,-427,57,204,-198,412,-51,-101,-231,287,-298,711,-316,12,8,-462,130,-360,-179,
  -259,6,188,-166,151,-260,-411,-178,125,112,119,-292,52,-66,-204,239,138,124,428,-289,-246,494,-494,28,
  -307,-52,-236,-164,159,-66,63,-25]
def secondSums : List ℤ := [
  10784,-89,-115,-708,447,191,98,-616,206,-112,-105,-499,199,620,-200,-88,-454,-14,295,297,-96,-19,227,203,
  -11,231,325,198,13,-213,253,221,412,-84,336,-9,119,125,-216,-8,-842,-101,-203,233,297,192,-726,120,
  89,708,-323,59,184,172,-100,-116,743,353,-243,-133,37,64,-90,-425,284,-102,-313,-289,-211,-27,-424,-213,
  27,-12,46,-200,-100,554,554,100,295,-292,-33,313,-404,20,182,23,-265,-280,-103,206,36,-112,-898,-294,
  -83,308,88,15,-14,536,-895,220,-322,1021,-421,-184,-418,627,226,185,-11,401,-242,-77,330,-145,-63,-312,
  -385,6,18,-502,-220,-203,-108,-100]
theorem edge_autos : autos edgeList = edgeAutos := by decide +kernel
theorem first_sums : sums firstRows = firstSums := by decide +kernel
theorem second_sums : sums secondRows = secondSums := by decide +kernel
theorem runKey_autos : autos (runList 16 4) = runAutos 16 16 := by decide +kernel
theorem edge_eq : List.ofFn edgeChallenge = edgeList := by decide +kernel
theorem aligned_eq : polys alignedKey.1 = firstRows ∧ polys alignedKey.2 = secondRows := by decide +kernel
theorem runKey_eq : polys runKey.1 = List.replicate 5 (runList 16 4) ∧ polys runKey.2 = List.replicate 6 (runList 16 4) := by decide +kernel
theorem full_eq : polys fullKey.1 = List.replicate 5 fullList ∧ polys fullKey.2 = List.replicate 6 fullList := by decide +kernel
theorem size_of_all {n : ℕ} {s : Fin n → ℤ} (h : ∀ i, (s i).natAbs ≤ 4) : size s ≤ 4 := Finset.sup_le fun i _ => h i
theorem edge_fit : Fit edgeChallenge ∧ #{k | edgeChallenge k ≠ 0} = 49 := by
  refine ⟨⟨?_, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  rw [Admitted, admitted_eq, edge_eq, edge_autos]; decide +kernel

/-- **Witness.** A key with entries in `[-4, 4]` passes the key test, a challenge of 49 signs is admitted, and their shift is short with a weighted squared
length of 9,859,574, where the limit is `3140² = 9,859,600`. -/
theorem near_limit : size alignedKey.1 ≤ 4 ∧ size alignedKey.2 ≤ 4 ∧ KeyTest alignedKey ∧ Fit edgeChallenge ∧ #{k | edgeChallenge k ≠ 0} = 49 ∧
    ShortShift (shift edgeChallenge alignedKey) ∧ weighted (shift edgeChallenge alignedKey) = 9859574 := by
  have a : size alignedKey.1 ≤ 4 := size_of_all (by decide +kernel)
  have b : size alignedKey.2 ≤ 4 := size_of_all (by decide +kernel)
  have k : KeyTest alignedKey := by rw [keyTest_iff, aligned_eq.1, aligned_eq.2, first_sums, second_sums]; decide +kernel
  exact ⟨a, b, k, edge_fit.1, edge_fit.2, shifts _ _ a b k edge_fit.1,
    by rw [weighted_eq, edge_eq, edge_autos, aligned_eq.1, aligned_eq.2, first_sums, second_sums]; decide +kernel⟩

/-- **Control.** A key passes its test, and the challenge with 49 ones in a row, which is not admitted, gives a weighted length above 3,700. -/
theorem filter_needed : size runKey.1 ≤ 4 ∧ size runKey.2 ≤ 4 ∧ KeyTest runKey ∧ (∀ i, |runChallenge i| ≤ 1) ∧ ∑ i, |runChallenge i| = 49 ∧
    ¬ Admitted runChallenge ∧ 3700 ^ 2 < weighted (shift runChallenge runKey) := by
  refine ⟨size_of_all (by decide +kernel), size_of_all (by decide +kernel), ?_, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rw [keyTest_iff, runKey_eq.1, runKey_eq.2, sums_replicate, sums_replicate, runKey_autos]; decide +kernel
  · rw [Admitted, admitted_eq, run_eq, run_autos]; decide +kernel
  · rw [weighted_eq, run_eq, run_autos, runKey_eq.1, runKey_eq.2, sums_replicate, sums_replicate, runKey_autos]; decide +kernel

/-- **Control.** A key with entries `±4` fails its test, and an admitted challenge gives a weighted length above 3,800. -/
theorem key_test_needed : size fullKey.1 ≤ 4 ∧ size fullKey.2 ≤ 4 ∧ ¬ KeyTest fullKey ∧ Fit edgeChallenge ∧
    3800 ^ 2 < weighted (shift edgeChallenge fullKey) := by
  refine ⟨size_of_all (by decide +kernel), size_of_all (by decide +kernel), ?_, edge_fit.1, ?_⟩
  · rw [keyTest_iff, full_eq.1, full_eq.2, sums_replicate, sums_replicate, full_autos]; decide +kernel
  · rw [weighted_eq, edge_eq, edge_autos, full_eq.1, full_eq.2, sums_replicate, sums_replicate, full_autos]; decide +kernel

end MoulinTables.Witness
