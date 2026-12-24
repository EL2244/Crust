import LowerBounds.Leak.Proof.Reuse
/-! # A shared nonce behind key-free tests

Both sessions use one nonce, uniform on `{0, 1, 2, 3}`. The challenges are 1 and -1, the key `s` is 0 or 1, and each test
accepts a response in `{1, 2}`. Each response alone is uniform on `{1, 2}` under both keys. The pair tells the keys apart. -/
noncomputable section
namespace LowerBounds.Leak.Witness
open Classical Common
open scoped ENNReal

/-- One nonce, used twice. -/
def sameNonce : PMF (ℤ × ℤ) := (interval 0 3).map fun y => (y, y)
/-- The test for the shift `u`. -/
def inner (u y : ℤ) : ℝ≥0∞ := if y + u = 1 ∨ y + u = 2 then 1 else 0

/-- Each session alone is key-free, for each shift in `{-1, 0, 1}`. -/
theorem single_keyFree {u : ℤ} (hu : |u| ≤ 1) (z : ℤ) :
    shownOnce (interval 0 3) (inner u) u z = if z = 1 ∨ z = 2 then 4⁻¹ else 0 := by
  have := abs_le.1 hu
  rw [shownOnce, mean_congr _ (g' := fun y => if y + u = z then (if z = 1 ∨ z = 2 then 1 else 0) else 0)
    fun y _ => by by_cases a : y + u = z <;> simp [inner, a]]
  split_ifs with h
  · rw [interval_hit (lo := 0) (w := 3) (x := z - u) (by omega) (by omega) (fun y => y + u = z) fun y => by omega]
    norm_num
  · simp
theorem sameNonce_marginals : sameNonce.map Prod.fst = interval 0 3 ∧ sameNonce.map Prod.snd = interval 0 3 := by
  simp only [sameNonce, PMF.map_comp]
  exact ⟨PMF.map_id _, PMF.map_id _⟩

/-- Under the key 0 the pair `(1, 1)` is shown with chance 1/4, and under the key 1 never. -/
theorem pair_leaks : shownTwice sameNonce (inner 0) (inner 0) 0 0 1 1 = 4⁻¹ ∧
    shownTwice sameNonce (inner 1) (inner (-1)) 1 (-1) 1 1 = 0 := by
  simp only [shownTwice, sameNonce, mean_map]
  constructor
  · rw [mean_congr _ (g' := fun y => if y = 1 then 1 else 0) fun y _ => by by_cases a : y = 1 <;> simp [inner, a],
      interval_hit (lo := 0) (w := 3) (x := 1) (by omega) (by omega) (fun y => y = 1) fun _ => Iff.rfl]
    norm_num
  · rw [mean_congr _ (g' := fun _ => 0) fun y _ => if_neg (by omega), mean_const]

/-- The way out is not empty: with widths 3 and 1 and shifts of size 1, the pair `(0, 1)` has mass 1/49 under each key. -/
theorem boxes_instance {u1 u2 : ℤ} (h1 : |u1| ≤ 1) (h2 : |u2| ≤ 1) :
    shownTwice (boxes 3 1) (fun y => if |y + u1| + (1 : ℕ) + (1 : ℕ) ≤ (3 : ℕ) then 1 else 0)
      (fun y => if |y + u2| + (1 : ℕ) + (1 : ℕ) ≤ (3 : ℕ) then 1 else 0) u1 u2 0 1 = 1 / 49 :=
  (reuseBoxes 3 1 1 u1 u2 0 1 h1 h2).trans (by norm_num)

end LowerBounds.Leak.Witness
