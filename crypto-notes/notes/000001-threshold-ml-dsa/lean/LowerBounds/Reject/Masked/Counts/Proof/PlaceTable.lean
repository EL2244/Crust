import LowerBounds.Reject.Masked.Counts.Proof.Defs
/-! # A chain on 17 places, its test vectors and their sums in whole numbers -/
namespace LowerBounds.Reject.Masked.Counts.Place
open Finset

/-- The block of place `i` on level `r`: single places, then seven pairs and a triple, then 4, 4, 4 and 5, then 8 and 9. -/
def blk (r : ℕ) (i : Fin 17) : ℕ := min (i / 2 ^ r) (if r = 0 then 16 else 16 / 2 ^ r - 1)

/-- The number of blocks on level `r`. -/
def blocks (r : ℕ) : ℕ := if r = 0 then 17 else 16 / 2 ^ r

/-- The size of block `β` on level `r`. -/
def size (r β : ℕ) : ℕ := if r ≠ 0 ∧ β + 1 = blocks r then 2 ^ r + 1 else 2 ^ r

/-- 360 times the value on block `β` of the part of `h`'s unit vector that belongs to level `r`. -/
def proj (r β : ℕ) (h : Fin 17) : ℤ :=
  (if blk r h = β then (360 / size r β : ℕ) else 0) -
    if r < 3 ∧ blk (r + 1) h = min (β / 2) (blocks (r + 1) - 1) then (360 / size (r + 1) (blk (r + 1) h) : ℕ) else 0

/-- Two coefficients for each level, kind of block and number of missed signers, in units of `10^-9`. -/
def table : List (List (List (ℤ × ℤ))) :=
  [[[(1603150862, 0)],
    [(1603150862, 0)]],
   [[(1109778401, 19666063), (213444690, -6187158)],
    [(989647800, 0), (95239939, 0), (47176578, 0)]],
   [[(908912210, 10597696), (59208142, -301408), (18987724, -253976), (15780079, 56285)],
    [(887116940, 0), (43206194, 0), (8506335, 0), (5734146, 0), (9057152, 0)]],
   [[(432552475, -430913620), (12037168, -14584847), (1373915, -1379135), (711833, 335251),
      (862180, 388581), (1080484, 78020), (2342896, -1565117), (2682598, -1552984)],
    [(384500366, -382030806), (9271048, -11129184), (830435, -1055237), (397622, 150424),
      (496947, 209034), (488198, 147134), (1016930, -626570), (3054695, -2339405),
      (-43552168, 48175854)]]]

/-- The two coefficients for a coalition that misses `a` signers of block `β`. -/
def coef (r β a : ℕ) : ℤ × ℤ := ((table.getD r []).getD (if β + 1 = blocks r then 1 else 0) []).getD (a - 1) (0, 0)

/-- The last block, or the first one for the last block itself. -/
def other (r β : ℕ) : ℕ := if β + 1 = blocks r then 0 else blocks r - 1

/-- The test vector at a coalition that misses `a` signers of block `β`, in units of `10^-9 / 360`. -/
def test (r β a : ℕ) (h : Fin 17) : ℤ := (coef r β a).1 * proj r β h + (coef r β a).2 * proj r (other r β) h

/-- The products of the rows of `proj`. -/
def gram (r β β' : ℕ) : ℤ := (if β = β' then (129600 / size r β : ℕ) else 0) -
  if r < 3 ∧ min (β / 2) (blocks (r + 1) - 1) = min (β' / 2) (blocks (r + 1) - 1) then
    (129600 / size (r + 1) (min (β / 2) (blocks (r + 1) - 1)) : ℕ) else 0

/-- The products of the test vectors. -/
def cross (r β a β' a' : ℕ) : ℤ :=
  (coef r β a).1 * ((coef r β' a').1 * gram r β β' + (coef r β' a').2 * gram r β (other r β')) +
    (coef r β a).2 * ((coef r β' a').1 * gram r (other r β) β' + (coef r β' a').2 * gram r (other r β) (other r β'))

/-- 200 times the pad of a coalition that misses `a` signers. -/
def padding (a : ℕ) : ℕ := if a = 1 then 1 else 4 * Nat.choose 8 (a - 1)

/-- The pairs of subsets of sizes `a` and `a'` of a set of size `m` that share `c` elements. -/
def pairs (m a a' c : ℕ) : ℕ := if c ≤ a' then m.choose a * (a.choose c * (m - a).choose (a' - c)) else 0

/-- The pairs of missed sets in the blocks `β` and `β'` that share `c` signers. -/
def meets (r β β' a a' c : ℕ) : ℕ :=
  if β = β' then pairs (size r β) a a' c else if c = 0 then (size r β).choose a * (size r β').choose a' else 0

/-- The coalitions that miss `a` signers of block `β`. -/
def many (r β a : ℕ) : ℕ := (size r β).choose a * Nat.choose 8 (9 - a)

/-- The linear term. -/
def linear : ℤ := ∑ r ∈ range 4, ∑ h, ∑ β ∈ range (blocks r), ∑ a ∈ Icc 1 (size r β), many r β a * (test r β a h * proj r β h)

/-- The term of the pads. -/
def padded : ℤ := ∑ r ∈ range 4, ∑ h, ∑ β ∈ range (blocks r), ∑ a ∈ Icc 1 (size r β), many r β a * (test r β a h ^ 2 * padding a)

/-- The weight of the pairs of coalitions that lack `c` parties in common. -/
def weight (c : ℕ) : ℤ :=
  ∑ r ∈ range 4, ∑ β ∈ range (blocks r), ∑ β' ∈ range (blocks r), ∑ a ∈ Icc 1 (size r β), ∑ a' ∈ Icc 1 (size r β'),
    cross r β a β' a' * (∑ i ∈ range (c + 1), meets r β β' a a' i * pairs 8 (9 - a) (9 - a') (c - i) : ℕ)

/-- The places of block `β` on level `r`. -/
def cell (r β : ℕ) : Finset (Fin 17) := {i | blk r i = β}

/-- The projection on vectors that are constant on the blocks of level `r`. -/
def avg (r : ℕ) (i j : Fin 17) : ℚ := if r < 4 then if blk r i = blk r j then 1 / #(cell r (blk r i)) else 0 else 0

theorem low_weights : ∑ c ∈ range 9, |weight c| ≤ 10 ^ 19 := by decide +kernel

theorem top_weight : |weight 9| ≤ 4024302 * 10 ^ 18 := by decide +kernel

theorem high_weights : ∀ c ∈ Ico 10 19, weight c = 0 := by decide +kernel

theorem linear_ge : 40634163 * 10 ^ 8 ≤ linear := by decide +kernel

theorem padded_le : padded ≤ 7823 * 10 ^ 21 := by decide +kernel

theorem crowd_sum : ∑ r ∈ Icc 1 3, ∑ β ∈ range (blocks r), ∑ a ∈ Icc 1 (size r β),
    (many r β a : ℚ) * (1 + 200 / padding a) ≤ 88400 := by decide +kernel

theorem gram_eq : ∀ r ∈ range 4, ∀ β ∈ range (blocks r), ∀ β' ∈ range (blocks r),
    ∑ h, proj r β h * proj r β' h = gram r β β' := by decide +kernel

theorem card_cell : ∀ r ∈ range 4, ∀ β ∈ range (blocks r),
    #(cell r β) = size r β ∧ size r β ≤ 9 ∧ other r β ∈ range (blocks r) := by decide +kernel

theorem blk_lt : ∀ r : Fin 4, ∀ i, blk r i ∈ range (blocks r) := by decide +kernel

theorem blk_mono : ∀ r r' : Fin 4, r ≤ r' → ∀ i j, blk r i = blk r j → blk r' i = blk r' j := by decide +kernel

theorem blk_zero : ∀ i j, blk 0 i = blk 0 j → i = j := by decide +kernel

theorem avg_sub : ∀ r : Fin 4, ∀ i h, avg r i h - avg (r + 1) i h = proj r (blk r i) h / 360 := by decide +kernel

theorem cross_eq {r β β' : ℕ} (hr : r ∈ range 4) (hβ : β ∈ range (blocks r)) (hβ' : β' ∈ range (blocks r)) (a a' : ℕ) :
    ∑ h, test r β a h * test r β' a' h = cross r β a β' a' := by
  have o := (card_cell r hr β hβ).2.2
  have o' := (card_cell r hr β' hβ').2.2
  rw [cross, ← gram_eq r hr _ hβ _ hβ', ← gram_eq r hr _ hβ _ o', ← gram_eq r hr _ o _ hβ', ← gram_eq r hr _ o _ o']
  simp only [mul_sum, ← sum_add_distrib, test]
  exact sum_congr rfl fun h _ => by ring

theorem weights_le : ∑ c ∈ range 19, |weight c| ≤ 4024312 * 10 ^ 18 := by
  rw [← sum_range_add_sum_Ico _ (show 10 ≤ 19 by norm_num), sum_range_succ,
    sum_eq_zero (s := Ico 10 19) fun c hc => by rw [high_weights c hc, abs_zero]]
  linarith [low_weights, top_weight]

end LowerBounds.Reject.Masked.Counts.Place
