import MoulinCores.Proof.Fit

/-! # Shifts near the limit, and above it

A key and a challenge pass both tests with a shift of length 842.8, so the bound 843 is nearly reached. Each of the two tests is needed. -/
namespace MoulinCores.Witness
open Common Common.Negacyclic Finset
set_option maxRecDepth 4000

/-- A polynomial from the list of its coefficients. -/
def ofList (l : List ℤ) (k : Fin 256) : ℤ := l.getD k 0
/-- Five polynomials from their lists. -/
def ofRows (l : List (List ℤ)) (i : Fin (5 * 256)) : ℤ := (l.getD (i.val / 256) []).getD (i.val % 256) 0
def wideList : List ℤ := [
  0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,1,0,0,0,0,1,0,0,0,0,0,0,-1,0,-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,1,0,0,0,0,-1,0,0,0,0,0,0,-1,0,0,-1,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,1,0,0,-1,-1,1,0,-1,0,0,0,0,0,0,0,0,
  0,1,0,0,0,0,-1,1,0,0,0,1,1,0,0,0,0,0,1,1,1,0,0,0,0,0,0,-1,-1,-1,0,0,0,1,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,
  0,1,0,0,0,-1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,0,-1,0,0,-1,0,0,0,0,0,0,-1,0,0,
  0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,
  0,1,-1,0,0,0,0,0,0,0,0,0,0,0,1,1]
def alignedRow0 : List ℤ := [
  4,-2,2,-4,0,4,3,2,-3,3,2,-4,0,3,2,2,0,3,-1,2,0,-2,-2,3,4,2,0,0,-1,-3,-1,-2,-4,4,1,-3,0,2,-2,1,0,2,1,3,-3,0,4,3,
  -4,4,-4,0,3,4,4,0,0,-2,0,-2,-2,1,-3,0,2,3,-1,-1,3,-2,-4,3,1,1,-3,-2,3,3,4,-4,3,-2,4,2,-4,-1,4,-3,-1,3,-1,4,-2,-4,2,-2,
  4,0,1,2,4,2,-2,-4,-4,-3,-3,-1,0,-3,-4,4,4,-3,4,4,-1,-4,-2,-2,-4,2,1,-3,2,4,0,-1,-3,1,2,2,-3,3,0,2,4,1,-1,-3,-3,0,2,3,
  1,-3,-1,-1,2,-3,3,3,-3,3,-2,4,-2,-1,-1,-4,4,3,-3,-3,-3,-2,2,-4,-2,2,-4,-4,4,-1,-1,3,4,0,1,4,-4,3,-3,4,0,-1,2,4,3,1,-2,-3,
  4,3,0,-4,-3,-1,3,-1,-4,4,-3,-4,-4,0,-4,4,-3,-2,0,4,2,-2,-3,2,1,1,-3,2,-3,1,2,-1,3,3,1,2,3,-1,1,-4,2,0,-3,2,-4,0,-1,3,
  0,1,-3,2,-4,-1,-3,-1,3,3,-2,0,0,4,2,1]
def alignedRow1 : List ℤ := [
  -3,-1,4,-3,-3,-4,-1,4,3,4,1,4,4,2,3,3,-3,-4,1,-2,2,2,-3,2,-3,4,0,-2,4,-3,2,1,-2,-2,-3,2,4,0,3,-4,2,0,4,-4,-4,-4,4,-2,
  3,2,1,3,-2,-3,-4,2,4,1,-3,-3,-3,-2,-4,3,3,4,4,-1,-1,1,2,3,0,2,2,0,2,2,4,0,-3,-1,-1,-3,-4,-2,1,-1,-2,-3,4,-4,-4,1,1,-2,
  3,4,-3,0,-3,0,-2,0,1,0,-1,3,-1,0,1,1,-3,2,-3,2,-3,-2,0,-3,-2,3,-3,-4,4,-1,2,-1,4,0,-2,4,3,3,-1,2,-4,-2,1,3,4,4,-2,-2,
  3,-2,-3,-2,0,-1,0,-2,-4,4,-1,-2,-3,-1,0,3,1,2,4,4,-3,-3,3,2,-3,-2,0,-2,-4,3,-4,3,2,-1,-4,-3,-3,3,1,-2,-1,-4,3,-1,4,-4,2,2,
  -2,4,1,4,-2,3,0,-2,1,2,3,-2,1,-2,-4,-1,-4,3,-2,-3,-1,2,-3,2,-4,4,0,-1,-1,0,3,3,4,1,2,-2,-4,2,2,0,-4,-2,-1,-3,2,-3,-2,-2,
  -3,1,-4,4,1,1,4,-4,-4,4,4,0,2,3,3,-2]
def alignedRow2 : List ℤ := [
  1,-2,-4,1,-4,-2,4,-4,0,2,4,-1,0,-2,1,0,-1,2,2,4,1,0,2,4,-1,-1,-1,-2,-3,-4,-3,2,-3,-3,4,-2,-2,-1,-4,4,3,4,4,-2,4,1,1,-3,
  -2,2,4,4,4,1,-3,3,-2,-2,-2,-4,4,1,2,1,1,1,0,0,1,4,0,4,-1,-4,0,2,-3,0,4,2,3,0,4,2,-4,2,1,-2,-3,-2,-1,-4,-4,3,-1,-3,
  -4,-3,-2,0,-4,0,-1,-2,4,2,-2,-4,4,1,4,0,1,-4,-4,0,0,-4,-3,-3,4,-2,1,-3,-3,-2,0,2,-4,-4,0,4,2,4,4,3,-3,-2,-3,1,4,-4,-2,2,
  3,-2,-2,-1,-1,0,0,-4,-3,-4,-3,-2,-1,-1,-1,-1,3,4,1,2,1,-1,0,-2,-4,-2,-1,-2,-3,-1,3,4,1,-3,4,-3,0,3,3,-4,-3,-2,-3,3,4,4,2,4,
  0,-4,-2,0,-3,4,1,1,2,-4,0,1,4,4,4,0,-3,4,-3,-4,1,-2,1,-4,-4,-3,-3,2,0,-1,-1,-1,-1,-4,2,4,-1,-2,1,1,1,1,-4,1,-2,-3,-4,3,
  0,-3,-4,-2,4,3,-4,2,4,2,-4,-1,-2,-3,0,-3]
def alignedRow3 : List ℤ := [
  4,3,-1,2,4,-4,4,3,1,4,-2,1,-4,3,4,4,3,-2,-4,-3,-2,1,3,-4,0,-3,-4,-1,3,2,1,3,2,4,0,3,-3,-3,-4,3,3,3,-4,2,-2,-1,-4,3,
  -4,0,3,-2,0,4,-3,0,4,3,-1,2,-3,-4,4,-2,2,-2,4,-4,-4,3,4,-2,1,1,-2,-1,4,-1,2,4,3,-3,2,-3,2,-2,-1,-2,4,2,-2,-4,3,0,3,-2,
  -4,4,1,2,-3,2,-1,3,0,-2,-4,-4,2,0,-3,2,-2,4,-2,-2,-3,-4,-2,2,2,1,-3,-3,2,-4,4,-3,-2,2,0,-4,-4,2,-4,2,2,0,1,1,0,-2,-1,2,
  -4,4,1,0,4,4,3,1,-4,4,2,1,0,-3,-4,1,-3,-1,-4,-1,1,-2,2,4,-1,-3,0,-3,-1,-4,0,0,-2,-3,4,2,0,0,1,3,4,4,4,4,-4,4,-4,3,
  1,4,-4,1,1,1,4,2,-3,-2,3,3,-2,2,0,3,1,1,-4,0,-3,0,-1,-4,4,-2,3,1,3,2,4,3,-2,2,-3,-3,0,2,-1,-3,-3,1,1,0,-4,-4,1,0,
  -4,3,-4,1,1,-4,3,4,1,-3,4,-1,-3,-3,2,-3]
def alignedRow4 : List ℤ := [
  -1,3,-4,-4,-1,4,-2,0,0,2,-2,1,-1,-3,-2,-2,0,-2,-1,-3,2,-3,1,0,-2,1,0,-4,-2,0,-4,-4,-1,2,-3,-3,-1,2,2,-3,3,0,0,-4,3,-3,4,4,
  -4,1,2,-4,1,-2,-3,-1,-3,3,3,-2,-1,-3,4,1,0,0,-4,-2,-3,-4,-2,4,-1,1,-2,0,-3,-3,2,-4,4,2,3,-4,-3,4,3,-2,-1,4,4,1,2,-1,-1,-4,
  4,-2,1,1,2,-1,3,-4,1,3,3,-4,4,-3,2,4,3,2,-4,0,4,-1,-1,3,-3,-2,4,3,1,2,-2,4,0,0,1,-3,-2,-4,-1,-4,-3,-4,0,-4,3,0,4,-2,
  2,0,-2,1,3,-4,1,-1,1,2,0,0,4,1,-3,0,2,1,-4,2,0,-4,4,0,-3,0,4,-2,4,1,-3,-1,1,-3,4,2,4,0,0,-1,0,2,-1,2,-3,-4,2,-4,
  3,2,4,1,3,-3,0,4,2,2,-2,0,-4,-4,-2,2,0,-1,1,1,-2,4,-3,-4,-4,2,1,-4,-4,3,-2,1,1,2,-2,-3,1,-1,3,-2,3,1,1,1,4,4,2,-2,
  1,2,-4,-3,-1,0,-2,-1,3,2,3,2,-3,3,0,2]
def alignedRows : List (List ℤ) := [alignedRow0, alignedRow1, alignedRow2, alignedRow3, alignedRow4]
def fullList : List ℤ := [
  -4,-4,-4,4,4,4,4,4,4,4,4,-4,-4,-4,4,4,4,-4,4,-4,-4,4,-4,-4,-4,4,-4,4,-4,-4,4,-4,4,-4,-4,-4,-4,-4,-4,4,-4,-4,4,4,4,-4,-4,-4,
  -4,-4,4,-4,4,-4,4,-4,-4,-4,-4,-4,-4,-4,-4,4,4,-4,-4,4,4,-4,-4,-4,-4,-4,-4,4,4,4,4,-4,-4,4,-4,-4,-4,-4,4,4,4,-4,-4,4,4,4,-4,-4,
  -4,4,-4,4,-4,-4,-4,-4,4,-4,-4,-4,-4,4,-4,-4,-4,4,-4,-4,4,-4,-4,-4,-4,4,-4,4,4,4,4,-4,4,-4,-4,4,4,4,4,-4,4,-4,-4,-4,4,4,-4,4,
  -4,4,-4,4,4,-4,4,-4,4,4,4,4,-4,4,-4,4,-4,-4,4,-4,4,-4,-4,4,-4,-4,-4,4,-4,-4,4,4,4,4,-4,-4,4,-4,4,4,4,-4,4,4,4,4,-4,-4,
  -4,4,4,4,4,-4,4,-4,-4,-4,-4,-4,4,4,-4,4,4,4,-4,4,4,4,-4,-4,-4,4,4,-4,4,4,-4,4,-4,-4,4,-4,4,-4,-4,-4,4,4,-4,-4,4,-4,-4,-4,
  -4,-4,4,4,4,-4,4,-4,4,-4,4,-4,-4,-4,-4,4]
def runList (n : ℕ) (v : ℤ) : List ℤ := List.replicate n v ++ List.replicate (256 - n) 0
/-- A challenge of 49 signs. -/
def wideChallenge : Chal := ofList wideList
/-- A key with entries in `[-4, 4]`, found by a search. -/
def alignedKey : Vec 5 ℤ := ofRows alignedRows
/-- The challenge with 49 ones in a row. -/
def runChallenge : Chal := ofList (runList 49 1)
/-- The key with 17 fours in a row in each polynomial. -/
def runKey : Vec 5 ℤ := ofRows (List.replicate 5 (runList 17 4))
/-- A key whose entries are all `±4`. -/
def fullKey : Vec 5 ℤ := ofRows (List.replicate 5 fullList)

/-! ## Products on lists, which the kernel can run -/
def dotL : List ℤ → List ℤ → ℤ | a :: l, b :: m => a * b + dotL l m | _, _ => 0
/-- Coefficient `k` of `a a*`. -/
def autoL (l : List ℤ) (k : ℕ) : ℤ := dotL l (l.drop k ++ (l.take k).map (-·))
/-- Coefficient `k` of `Γ`. -/
def crossL (l : List (List ℤ)) (k : ℕ) : ℤ := (l.map (autoL · k)).sum
def polys (s : Vec 5 ℤ) : List (List ℤ) := List.ofFn fun l => List.ofFn (elt s l)
def sideL (f g : ℕ → ℤ) : ℤ := ((List.range 127).map fun k => f (k + 1) * g (k + 1)).sum

theorem dotL_eq : ∀ (n : ℕ) (l m : List ℤ), l.length = n → dotL l m = ∑ i ∈ range n, l.getD i 0 * m.getD i 0
  | 0, [], _, _ => by simp [dotL]
  | n + 1, _ :: _, [], _ => by simp [dotL]
  | n + 1, a :: l, b :: m, h => by
    rw [dotL, sum_range_succ', dotL_eq n l m (by simpa using h)]; simp [add_comm]
theorem autoL_eq (a : Fin 256 → ℤ) (k : Fin 256) : mul a (conj a) k = autoL (List.ofFn a) k := by
  rw [autoL, dotL_eq 256 _ _ List.length_ofFn, ← Fin.sum_univ_eq_sum_range (fun i => (List.ofFn a).getD i 0 *
    ((List.ofFn a).drop k ++ ((List.ofFn a).take k).map (-·)).getD i 0) 256, mul, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun j _ => ?_
  have hj := j.2; have hk := k.2
  have e1 : (List.ofFn a).getD j 0 = a j := by simp [List.getD_eq_getElem?_getD, -List.ofFn_succ]
  have e2 : ((List.ofFn a).drop k ++ ((List.ofFn a).take k).map (-·)).getD j 0 = if j.val + k.val < 256 then a (k + j) else -a (k + j) := by
    rw [List.getD_eq_getElem _ _ (by simp [-List.ofFn_succ]), List.getElem_append]
    simp only [List.length_drop, List.length_ofFn, List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_take]
    split_ifs with h h' h'
    · congr 1; exact Fin.ext (by simp only [Fin.val_add]; omega)
    · omega
    · omega
    · congr 2; exact Fin.ext (by simp only [Fin.val_add]; omega)
  rw [e1, e2, Equiv.neg_apply, sub_neg_eq_add, conj]
  by_cases h : j = 0
  · subst h; simp [mul_comm]
  · have : j.val ≠ 0 := fun e => h (Fin.ext e)
    have le : -j ≤ k ↔ ¬ j.val + k.val < 256 := by rw [Fin.le_def, Fin.val_neg, if_neg h]; omega
    simp only [neg_eq_zero, h, if_false, neg_neg, le]
    split_ifs <;> ring
theorem crossL_eq (s : Vec 5 ℤ) (k : Fin 256) : cross s s k = crossL (polys s) k := by
  simp only [cross_apply, autoL_eq, crossL, polys, List.map_ofFn, List.sum_ofFn, Function.comp]
theorem sum_list_map_range (f : ℕ → ℤ) : ∀ n, ∑ i ∈ range n, f i = ((List.range n).map f).sum
  | 0 => rfl
  | n + 1 => by rw [sum_range_succ, List.range_succ, List.map_append, List.sum_append, sum_list_map_range f n]; simp
theorem side_eq (f g : ℕ → ℤ) : ∑ i : Fin 256 with 1 ≤ i.val ∧ i.val ≤ 127, f i * g i = sideL f g := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun i => if 1 ≤ i ∧ i ≤ 127 then f i * g i else 0) 256, ← sum_filter,
    show (range 256).filter (fun i => 1 ≤ i ∧ i ≤ 127) = Ico 1 128 by ext; simp; omega, sum_Ico_eq_sum_range, sideL,
    ← sum_list_map_range]
  exact sum_congr rfl fun i _ => by rw [add_comm]
/-- The coefficients 0 to 127 of `a a*`, as a list. -/
def autos (l : List ℤ) : List ℤ := (List.range 128).map (autoL l)
/-- The sum of several lists at one place. -/
def column (t : List (List ℤ)) (k : ℕ) : ℤ := (t.map (·.getD k 0)).sum
theorem autos_getD (l : List ℤ) {k : ℕ} (h : k < 128) : autoL l k = (autos l).getD k 0 := by
  rw [autos, List.getD_eq_getElem _ _ (by simpa using h)]; simp
theorem column_eq (l : List (List ℤ)) {k : ℕ} (h : k < 128) : crossL l k = column (l.map autos) k := by
  simp only [crossL, column, List.map_map, Function.comp_def, autos_getD _ h]
theorem sideL_congr {f f' g g' : ℕ → ℤ} (hf : ∀ k < 128, f k = f' k) (hg : ∀ k < 128, g k = g' k) : sideL f g = sideL f' g' :=
  congrArg List.sum (List.map_congr_left fun k hk => by have := List.mem_range.1 hk; rw [hf _ (by omega), hg _ (by omega)])
theorem admitted_eq (c : Chal) : sideSquares (mul c (conj c)) = sideL ((autos (List.ofFn c)).getD · 0) ((autos (List.ofFn c)).getD · 0) := by
  simp only [sideSquares, sq, autoL_eq, side_eq]
  exact sideL_congr (fun _ => autos_getD _) fun _ => autos_getD _
theorem zero_eq (s : Vec 5 ℤ) : cross s s 0 = column ((polys s).map autos) 0 := (crossL_eq s 0).trans (column_eq _ (by norm_num))
theorem tested_eq (s : Vec 5 ℤ) : sideSquares (cross s s) = sideL (column ((polys s).map autos)) (column ((polys s).map autos)) := by
  simp only [sideSquares, sq, crossL_eq, side_eq]
  exact sideL_congr (fun _ => column_eq _) fun _ => column_eq _
theorem length_eq (c : Chal) (s : Vec 5 ℤ) : ∑ i, scale c s i ^ 2 = (autos (List.ofFn c)).getD 0 0 * column ((polys s).map autos) 0 +
    2 * sideL ((autos (List.ofFn c)).getD · 0) (column ((polys s).map autos)) := by
  rw [square_cross, dot_self_conj (conj_mul_conj c) (conj_cross s), zero_eq]
  simp only [autoL_eq, crossL_eq, side_eq, Fin.val_zero]
  rw [autos_getD _ (by norm_num), sideL_congr (fun _ => autos_getD _) fun _ => column_eq _]

def wideAutos : List ℤ := [
  49,3,1,1,3,-3,1,0,-5,-2,0,-2,-6,0,1,-1,-3,-4,2,-3,-5,-5,-2,1,-1,5,0,3,5,8,2,3,
  2,-3,-1,1,4,-2,2,-1,1,1,5,-6,-3,-4,-8,-6,0,-3,-3,-2,-2,-4,6,4,5,4,4,2,5,-2,1,4,
  0,4,5,-1,-9,4,2,0,-3,-1,-7,-5,-2,-3,-6,-3,4,-6,-1,5,3,1,-1,1,2,0,5,-3,1,-1,5,4,
  6,0,5,2,-2,-3,-4,-7,-8,3,-8,-4,-1,-3,-2,2,2,1,3,1,-4,-2,-1,1,1,4,1,4,1,9,4,1]
def fullAutos : List ℤ := [
  4096,96,320,-288,-256,288,-448,288,-320,352,448,352,960,32,0,-224,-128,-224,-192,-96,-192,32,320,288,704,480,-576,96,-256,288,-384,-96,
  192,-160,704,160,448,352,-128,96,-448,96,-640,96,-256,-224,640,-224,384,224,256,-416,-512,-160,-128,96,-64,-32,-64,352,192,672,256,-288,
  -64,-288,-192,-32,-128,32,64,544,320,288,-256,-608,-576,-416,-256,96,128,224,-64,224,384,-32,-64,-544,-576,480,-384,-32,-128,-96,0,96,
  640,-416,0,-288,0,-96,-64,32,-192,-32,-576,224,512,96,64,-480,-384,-96,-320,-224,0,32,576,-96,576,-160,-192,32,-576,160,-320,160]
def row0Autos : List ℤ := [
  1803,-72,-132,-36,17,4,41,-126,-175,9,118,37,-71,4,116,-16,-263,-146,218,-35,-172,-222,-73,-31,98,-12,20,-223,75,108,-70,-40,
  72,7,-35,118,230,22,-35,146,42,-96,37,85,-35,-25,-33,215,-22,-81,-6,-41,-9,22,-23,-101,-70,5,-1,47,-43,186,36,-15,
  -18,79,130,14,-129,-94,-198,35,147,-28,-67,109,90,107,89,-96,-46,-118,-40,-71,-63,-129,-78,78,-59,75,110,-45,43,-59,-101,17,
  41,68,93,88,-27,156,73,-75,-118,-15,55,97,9,-63,34,162,80,-117,-57,-97,141,-159,-67,-33,-127,43,-248,-56,65,156,-106,14]
def row1Autos : List ℤ := [
  1836,53,78,-42,-30,24,-51,184,-49,-67,-37,-168,-303,-31,-95,-134,-126,-218,-187,-171,61,-5,-17,53,-133,-43,-4,209,268,291,-21,214,
  10,-81,159,88,151,-8,-3,-77,-108,-160,99,-180,-86,-312,-260,-140,-46,25,-17,-62,-110,-104,114,233,198,120,134,109,235,-61,202,267,
  185,187,19,-46,-87,108,-129,-96,-295,-45,-248,-188,-21,-197,-90,-174,-17,-305,-90,93,151,184,168,90,46,13,147,172,162,113,110,46,
  51,103,125,-50,-127,-206,-3,-136,-203,-83,-124,-231,-185,-244,-127,-20,139,215,-23,135,35,69,155,242,180,92,187,26,42,205,51,62]
def row2Autos : List ℤ := [
  1848,400,8,92,16,-23,-165,-99,-63,9,-78,-3,-13,-60,-44,12,71,58,15,-89,-265,-28,85,24,46,146,30,147,181,133,303,79,
  -58,-74,-78,-141,-182,-213,-22,-36,55,254,-22,-115,51,55,-174,-269,-116,-21,-209,-90,-33,-111,156,200,95,172,122,111,128,-83,12,14,
  24,199,187,-82,-133,99,264,112,10,-183,-184,-227,-246,-202,-189,91,118,-15,204,202,40,117,-96,118,34,116,-173,-172,-37,101,100,145,
  245,-33,-16,81,104,-76,-235,-223,-7,-39,-172,-208,-94,17,102,47,51,78,35,-86,-118,-16,-63,-109,55,166,28,304,287,280,190,33]
def row3Autos : List ℤ := [
  1940,-72,92,-30,85,-99,181,61,-131,-45,60,-93,-104,67,-11,-70,69,-7,8,78,20,-83,-82,-10,-130,284,-88,129,-174,75,-63,-29,
  139,-77,-161,120,92,-55,2,-27,-47,76,74,-112,16,-68,-22,-78,116,-62,4,-43,-99,-120,89,29,70,97,-39,-48,49,-111,-211,205,
  -157,-108,-16,-30,-241,187,59,-67,-17,164,-120,-130,24,-24,-179,2,136,-66,-131,175,-30,-97,-18,-87,-35,-62,124,-173,-59,-113,126,199,
  130,64,128,53,-52,-39,-105,-164,-81,248,-258,-138,217,80,-132,-95,-113,28,89,152,-246,-34,-23,9,69,20,-41,-5,-72,46,98,57]
def row4Autos : List ℤ := [
  1698,-84,18,85,139,-122,69,-22,27,-74,-54,65,14,17,104,128,18,16,94,-18,-48,-40,-58,35,59,9,47,-42,37,-6,15,0,
  -24,-33,44,-108,-3,102,229,-69,124,-11,196,-134,-157,42,-125,-174,66,-89,-26,86,99,10,140,-47,118,-88,82,-69,19,-87,37,-152,
  -21,-44,69,86,-99,26,139,23,-80,16,69,20,0,78,-88,-48,118,35,-11,-17,150,12,-53,-128,165,-141,175,-25,-32,-146,156,-76,
  13,-212,68,-1,-74,-47,-28,44,-209,132,-131,165,-9,-21,-30,50,-19,-120,179,-16,-132,0,-70,-27,-95,-3,156,40,-243,2,66,-86]
def runAutos (n v : ℕ) : List ℤ := (List.range 128).map fun k => (v * (n - k) : ℕ)
theorem wide_autos : autos wideList = wideAutos := by decide +kernel
theorem full_autos : autos fullList = fullAutos := by decide +kernel
theorem row0_autos : autos alignedRow0 = row0Autos := by decide +kernel
theorem row1_autos : autos alignedRow1 = row1Autos := by decide +kernel
theorem row2_autos : autos alignedRow2 = row2Autos := by decide +kernel
theorem row3_autos : autos alignedRow3 = row3Autos := by decide +kernel
theorem row4_autos : autos alignedRow4 = row4Autos := by decide +kernel
theorem run_autos : autos (runList 49 1) = runAutos 49 1 := by decide +kernel
theorem runKey_autos : autos (runList 17 4) = runAutos 17 16 := by decide +kernel
theorem aligned_autos : alignedRows.map autos = [row0Autos, row1Autos, row2Autos, row3Autos, row4Autos] := by
  simp only [alignedRows, List.map_cons, List.map_nil, row0_autos, row1_autos, row2_autos, row3_autos, row4_autos]
theorem wide_eq : List.ofFn wideChallenge = wideList := by decide +kernel
theorem run_eq : List.ofFn runChallenge = runList 49 1 := by decide +kernel
theorem aligned_eq : polys alignedKey = alignedRows := by decide +kernel
theorem runKey_eq : polys runKey = List.replicate 5 (runList 17 4) := by decide +kernel
theorem full_eq : polys fullKey = List.replicate 5 fullList := by decide +kernel
theorem size_of_all {s : Vec 5 ℤ} (h : ∀ i, (s i).natAbs ≤ 4) : size s ≤ 4 := Finset.sup_le fun i _ => h i
theorem wide_fit : Fit wideChallenge ∧ #{k | wideChallenge k ≠ 0} = 49 := by
  refine ⟨⟨?_, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  rw [Admitted, admitted_eq, wide_eq, wide_autos]; decide +kernel
theorem aligned_passes : size alignedKey ≤ 4 ∧ KeyTest alignedKey := by
  refine ⟨size_of_all (by decide +kernel), ?_, ?_⟩
  · rw [zero_eq, aligned_eq, aligned_autos]; decide +kernel
  · rw [tested_eq, aligned_eq, aligned_autos]; decide +kernel

/-- **Witness.** A key with entries in `[-4, 4]` passes the key test, a challenge of 49 signs is admitted, and their shift `c s₁` is short with a
squared length of 710,447, where the limit is `843² = 710,649`. -/
theorem near_limit : size alignedKey ≤ 4 ∧ KeyTest alignedKey ∧ Fit wideChallenge ∧ #{k | wideChallenge k ≠ 0} = 49 ∧
    ShortShift (scale wideChallenge alignedKey) ∧ ∑ i, scale wideChallenge alignedKey i ^ 2 = 710447 :=
  ⟨aligned_passes.1, aligned_passes.2, wide_fit.1, wide_fit.2, shifts _ _ aligned_passes.1 aligned_passes.2 wide_fit.1,
    by rw [length_eq, wide_eq, wide_autos, aligned_eq, aligned_autos]; decide +kernel⟩

/-- A vector with 18 entries of 196, and the entries 138, 9 and 6. -/
def edgeShift (i : Fin (5 * 256)) : ℤ :=
  if i.val < 18 then 196 else if i.val = 18 then 138 else if i.val = 19 then 9 else if i.val = 20 then 6 else 0
/-- **Witness.** A short shift meets both limits at once: its length is 843, and its largest entry is 196. -/
theorem edge_short : ShortShift edgeShift ∧ ∑ i, edgeShift i ^ 2 = 843 ^ 2 ∧ size edgeShift = 196 := by
  have h : ∑ i, edgeShift i ^ 2 = 843 ^ 2 := by decide +kernel
  have h' : size edgeShift = 196 := by decide +kernel
  exact ⟨⟨h.le, h'.le⟩, h, h'⟩

/-- **Control.** A key passes its test, and the challenge with 49 ones in a row, which is not admitted, gives a shift longer than 1,000. -/
theorem filter_needed : size runKey ≤ 4 ∧ KeyTest runKey ∧ (∀ i, |runChallenge i| ≤ 1) ∧ ∑ i, |runChallenge i| = 49 ∧
    ¬ Admitted runChallenge ∧ 1000 ^ 2 < ∑ i, scale runChallenge runKey i ^ 2 := by
  refine ⟨size_of_all (by decide +kernel), ⟨?_, ?_⟩, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rw [zero_eq, runKey_eq, List.map_replicate, runKey_autos]; decide +kernel
  · rw [tested_eq, runKey_eq, List.map_replicate, runKey_autos]; decide +kernel
  · rw [Admitted, admitted_eq, run_eq, run_autos]; decide +kernel
  · rw [length_eq, run_eq, run_autos, runKey_eq, List.map_replicate, runKey_autos]; decide +kernel

/-- **Control.** A key with entries `±4` fails its test, and an admitted challenge gives a shift longer than 998. -/
theorem key_test_needed : size fullKey ≤ 4 ∧ ¬ KeyTest fullKey ∧ Fit wideChallenge ∧ 998 ^ 2 < ∑ i, scale wideChallenge fullKey i ^ 2 := by
  refine ⟨size_of_all (by decide +kernel), fun h => absurd h.1 ?_, wide_fit.1, ?_⟩
  · rw [zero_eq, full_eq, List.map_replicate, full_autos]; decide +kernel
  · rw [length_eq, wide_eq, wide_autos, full_eq, List.map_replicate, full_autos]; decide +kernel

end MoulinCores.Witness
