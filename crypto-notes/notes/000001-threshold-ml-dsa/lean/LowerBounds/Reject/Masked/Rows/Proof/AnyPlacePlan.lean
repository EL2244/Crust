import LowerBounds.Reject.Masked.Counts.Proof.PlaceMean
/-! # A chain given by tables, and sums over its coalitions -/
namespace LowerBounds.Reject.Masked.Rows.Place
open Finset
open LowerBounds.Reject.Masked.Counts.Place (sum_pairs)

/-- A chain on `T` places beside `o` outsiders, with levels 0 to `L`, and its test vectors. -/
structure Plan (T o L : ℕ) where
  /-- The block of each place on each level. -/
  blks : List (List ℕ)
  /-- The sizes of the blocks on each level. -/
  sizes : List (List ℕ)
  /-- The block of the next level that holds a block. -/
  pars : List (List ℕ)
  /-- A common multiple of the sizes. -/
  den : ℕ
  /-- The test vectors, by level, block and number of missed places. -/
  tests : List (List (List (List ℤ)))

/-- 200 times the pad of a coalition that misses `a` signers. -/
def padding (o a : ℕ) : ℕ := if a = 1 then 1 else 4 * Nat.choose o (a - 1)

/-- The pairs of subsets of sizes `a` and `a'` of a set of size `m` that share `c` elements. -/
def pairs (m a a' c : ℕ) : ℕ := if c ≤ a' then m.choose a * (a.choose c * (m - a).choose (a' - c)) else 0

namespace Plan
variable {T o L : ℕ} (p : Plan T o L)

def blk (r : ℕ) (i : Fin T) : ℕ := (p.blks.getD r []).getD i 0

def blocks (r : ℕ) : ℕ := (p.sizes.getD r []).length

def size (r β : ℕ) : ℕ := (p.sizes.getD r []).getD β 0

/-- The largest number of places that a coalition can miss in a block. -/
def top (r β : ℕ) : ℕ := min (p.size r β) (o + 1)

/-- `den` times the value on block `β` of the part of `h`'s unit vector that belongs to level `r`. -/
def proj (r β : ℕ) (h : Fin T) : ℤ :=
  (if p.blk r h = β then (p.den / p.size r β : ℕ) else 0) -
    if r < L ∧ p.blk (r + 1) h = (p.pars.getD r []).getD β 0 then (p.den / p.size (r + 1) (p.blk (r + 1) h) : ℕ) else 0

def test (r β a : ℕ) (h : Fin T) : ℤ := (((p.tests.getD r []).getD β []).getD (a - 1) []).getD h 0

def cross (r β a β' a' : ℕ) : ℤ := ∑ h, p.test r β a h * p.test r β' a' h

/-- The pairs of missed sets in the blocks `β` and `β'` that share `c` signers. -/
def meets (r β β' a a' c : ℕ) : ℕ :=
  if β = β' then pairs (p.size r β) a a' c else if c = 0 then (p.size r β).choose a * (p.size r β').choose a' else 0

/-- The coalitions that miss `a` signers of block `β`. -/
def many (r β a : ℕ) : ℕ := (p.size r β).choose a * Nat.choose o (o + 1 - a)

def linear : ℤ :=
  ∑ r ∈ range (L + 1), ∑ h, ∑ β ∈ range (p.blocks r), ∑ a ∈ Icc 1 (p.top r β), p.many r β a * (p.test r β a h * p.proj r β h)

def padded : ℤ :=
  ∑ r ∈ range (L + 1), ∑ h, ∑ β ∈ range (p.blocks r), ∑ a ∈ Icc 1 (p.top r β), p.many r β a * (p.test r β a h ^ 2 * padding o a)

/-- The weight of the pairs of coalitions that lack `c` parties in common. -/
def weight (c : ℕ) : ℤ :=
  ∑ r ∈ range (L + 1), ∑ β ∈ range (p.blocks r), ∑ β' ∈ range (p.blocks r), ∑ a ∈ Icc 1 (p.top r β), ∑ a' ∈ Icc 1 (p.top r β'),
    p.cross r β a β' a' * (∑ i ∈ range (c + 1), p.meets r β β' a a' i * pairs o (o + 1 - a) (o + 1 - a') (c - i) : ℕ)

def crowd : ℚ :=
  ∑ r ∈ range L, ∑ β ∈ range (p.blocks (r + 1)), ∑ a ∈ Icc 1 (p.top (r + 1) β), (p.many (r + 1) β a : ℚ) * (1 + 200 / padding o a)

def cell (r β : ℕ) : Finset (Fin T) := {i | p.blk r i = β}

def avg (r : ℕ) (i j : Fin T) : ℚ := if r < L + 1 then if p.blk r i = p.blk r j then 1 / #(p.cell r (p.blk r i)) else 0 else 0

/-- The tables fit together. -/
def Good : Prop :=
  (∀ r ∈ range (L + 1), ∀ β ∈ range (p.blocks r), #(p.cell r β) = p.size r β) ∧
    (∀ r : Fin (L + 1), ∀ i, p.blk r i ∈ range (p.blocks r)) ∧
    (∀ r r' : Fin (L + 1), r ≤ r' → ∀ i j, p.blk r i = p.blk r j → p.blk r' i = p.blk r' j) ∧
    (∀ i j, p.blk 0 i = p.blk 0 j → i = j) ∧ 0 < p.den ∧
    ∀ r : Fin (L + 1), ∀ i h, p.avg r i h - p.avg (r + 1) i h = p.proj r (p.blk r i) h / p.den

instance : Decidable p.Good := by unfold Good; infer_instance

/-- A coalition of the chain: the places that it misses, inside a block, and the outsiders that it lacks. -/
@[ext] structure Idx where
  A : Finset (Fin T)
  O : Finset (Fin o)
  some : A.Nonempty
  inside : ∀ i ∈ A, ∀ j ∈ A, p.blk L i = p.blk L j
  full : #A + #O = o + 1

instance : Finite p.Idx := Finite.of_injective (fun q : p.Idx => (q.A, q.O)) fun _ _ h =>
  Idx.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

noncomputable instance : Fintype p.Idx := Fintype.ofFinite _

noncomputable instance : DecidableEq p.Idx := Classical.decEq _

variable {p}

theorem mem_cell {r β : ℕ} {i : Fin T} : i ∈ p.cell r β ↔ p.blk r i = β := by simp [cell]

theorem sum_idx (g : p.Good) {r β : ℕ} (hr : r ∈ range (L + 1)) (hβ : β ∈ range (p.blocks r))
    (G : Finset (Fin T) → Finset (Fin o) → ℝ) : ∑ q : p.Idx, (if q.A ⊆ p.cell r β then G q.A q.O else 0) =
      ∑ a ∈ Icc 1 (p.top r β), ∑ A ∈ powersetCard a (p.cell r β), ∑ O ∈ powersetCard (o + 1 - a) univ, G A O := by
  have h1 := g.1 r hr β hβ
  simp_rw [← sum_product']
  rw [← sum_filter, sum_sigma']
  have key : ∀ q ∈ (Icc 1 (p.top r β)).sigma fun a =>
      powersetCard a (p.cell r β) ×ˢ powersetCard (o + 1 - a) (univ : Finset (Fin o)),
      1 ≤ q.1 ∧ q.1 ≤ o + 1 ∧ q.2.1 ⊆ p.cell r β ∧ #q.2.1 = q.1 ∧ #q.2.2 = o + 1 - q.1 := fun q hq => by
    obtain ⟨a, b⟩ := mem_sigma.1 hq
    obtain ⟨b, c⟩ := mem_product.1 b
    exact ⟨(mem_Icc.1 a).1, (mem_Icc.1 a).2.trans (min_le_right _ _), (mem_powersetCard.1 b).1, (mem_powersetCard.1 b).2,
      (mem_powersetCard.1 c).2⟩
  refine sum_bij' (fun q _ => ⟨#q.A, (q.A, q.O)⟩) (fun q hq => ⟨q.2.1, q.2.2, card_pos.1 (by have := key q hq; omega),
    fun i hi j hj => g.2.2.1 ⟨r, mem_range.1 hr⟩ (Fin.last L) (Fin.le_last _) i j
      ((mem_cell.1 ((key q hq).2.2.1 hi)).trans (mem_cell.1 ((key q hq).2.2.1 hj)).symm), by have := key q hq; omega⟩)
    (fun q hq => ?_) (fun q hq => mem_filter.2 ⟨mem_univ _, (key q hq).2.2.1⟩) (fun q hq => rfl)
    (fun q hq => Sigma.ext (key q hq).2.2.2.1 HEq.rfl) fun q hq => rfl
  have h3 := (mem_filter.1 hq).2
  have h4 := q.full
  exact mem_sigma.2 ⟨mem_Icc.2 ⟨card_pos.2 q.some, le_min ((card_le_card h3).trans_eq h1) (by show #q.A ≤ o + 1; omega)⟩,
    mem_product.2 ⟨mem_powersetCard.2 ⟨h3, rfl⟩, mem_powersetCard.2 ⟨subset_univ _, by show #q.O = o + 1 - #q.A; omega⟩⟩⟩

theorem sum_one (g : p.Good) {r β : ℕ} (hr : r ∈ range (L + 1)) (hβ : β ∈ range (p.blocks r)) (F : ℕ → ℝ) :
    ∑ q : p.Idx, (if q.A ⊆ p.cell r β then F #q.A else 0) = ∑ a ∈ Icc 1 (p.top r β), p.many r β a * F a := by
  rw [sum_idx g hr hβ fun A _ => F #A]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl (g := fun _ => (Nat.choose o (o + 1 - a) : ℝ) * F a) fun A hA => by
    rw [(mem_powersetCard.1 hA).2, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul], sum_const,
    card_powersetCard, g.1 r hr β hβ, nsmul_eq_mul, many]
  push_cast; ring

theorem sum_meets (g : p.Good) {r β β' : ℕ} (hr : r ∈ range (L + 1)) (hβ : β ∈ range (p.blocks r))
    (hβ' : β' ∈ range (p.blocks r)) (a : ℕ) {a' : ℕ} (ha' : a' < o + 2) (f : ℕ → ℝ) :
    ∑ A ∈ powersetCard a (p.cell r β), ∑ A' ∈ powersetCard a' (p.cell r β'), f #(A ∩ A') =
      ∑ i ∈ range (o + 2), p.meets r β β' a a' i * f i := by
  by_cases e : β = β'
  · subst e
    rw [sum_pairs _ a a' (o + 2) ha', g.1 r hr β hβ]
    simp only [meets, if_true, pairs]
  · have : ∀ A ∈ powersetCard a (p.cell r β), ∀ A' ∈ powersetCard a' (p.cell r β'), f #(A ∩ A') = f 0 := fun A hA A' hA' => by
      rw [card_eq_zero.2 (eq_empty_of_forall_notMem fun i hi => e ((mem_cell.1 ((mem_powersetCard.1 hA).1
        (mem_inter.1 hi).1)).symm.trans (mem_cell.1 ((mem_powersetCard.1 hA').1 (mem_inter.1 hi).2))))]
    rw [sum_congr rfl fun A hA => sum_congr rfl (this A hA), sum_eq_single_of_mem (s := range (o + 2)) 0 (by simp)
      fun i _ hi => by simp [meets, e, hi]]
    simp [meets, e, card_powersetCard, g.1 r hr β hβ, g.1 r hr β' hβ', mul_assoc]

theorem sum_diag (m : ℕ) (u v : ℕ → ℕ) (hu : ∀ i, m + 1 ≤ i → u i = 0) (hv : ∀ j, m + 1 ≤ j → v j = 0) (φ : ℕ → ℝ) :
    ∑ i ∈ range (m + 1), u i * ∑ j ∈ range (m + 1), v j * φ (i + j) =
      ∑ c ∈ range (2 * m + 1), (∑ i ∈ range (c + 1), u i * v (c - i) : ℕ) * φ c := by
  have : ∀ c ∈ range (2 * m + 1), (∑ i ∈ range (c + 1), u i * v (c - i) : ℕ) * φ c =
      ∑ i ∈ range (c + 1), (fun i j => (u i : ℝ) * (v j * φ (i + j))) i (c - i) := fun c _ => by
    push_cast
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hi)), mul_assoc]
  rw [sum_congr rfl this, sum_range_diag_flip (2 * m + 1) fun i j => (u i : ℝ) * (v j * φ (i + j))]
  rw [← sum_subset (range_subset_range.2 (show m + 1 ≤ 2 * m + 1 by omega)) fun i _ hi => by
    simp [hu i (by simpa using hi)]]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sum, ← sum_subset (range_subset_range.2 (show m + 1 ≤ 2 * m + 1 - i by have := mem_range.1 hi; omega))
    fun j _ hj => by simp [hv j (by simpa using hj)]]

theorem sum_two (g : p.Good) {r β β' : ℕ} (hr : r ∈ range (L + 1)) (hβ : β ∈ range (p.blocks r))
    (hβ' : β' ∈ range (p.blocks r)) (F : ℕ → ℕ → ℝ) (φ : ℕ → ℝ) :
    ∑ q : p.Idx, ∑ q' : p.Idx, (if q.A ⊆ p.cell r β then if q'.A ⊆ p.cell r β' then
      F #q.A #q'.A * φ (#(q.A ∩ q'.A) + #(q.O ∩ q'.O)) else 0 else 0) =
    ∑ a ∈ Icc 1 (p.top r β), ∑ a' ∈ Icc 1 (p.top r β'), F a a' * ∑ c ∈ range (2 * (o + 1) + 1),
      (∑ i ∈ range (c + 1), p.meets r β β' a a' i * pairs o (o + 1 - a) (o + 1 - a') (c - i) : ℕ) * φ c := by
  simp_rw [sum_ite_irrel, sum_const_zero]
  rw [sum_idx g hr hβ fun A O => ∑ q' : p.Idx, if q'.A ⊆ p.cell r β' then F #A #q'.A * φ (#(A ∩ q'.A) + #(O ∩ q'.O)) else 0]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [fun A O => sum_idx g hr hβ' fun A' O' => F #A #A' * φ (#(A ∩ A') + #(O ∩ O'))]
  simp_rw [sum_comm (s := powersetCard (o + 1 - a) univ) (t := Icc 1 (p.top r β'))]
  rw [sum_comm]
  refine sum_congr rfl fun a' ha' => ?_
  have h9 : a' ≤ o + 1 := (mem_Icc.1 ha').2.trans (min_le_right _ _)
  rw [← sum_diag (o + 1) (p.meets r β β' a a') (pairs o (o + 1 - a) (o + 1 - a')) (fun i hi => by
      simp only [meets, pairs]; split_ifs <;> first | rfl | omega) (fun j hj => if_neg (by omega)),
    ← sum_meets g hr hβ hβ' a (by omega) fun i => ∑ j ∈ range (o + 2), pairs o (o + 1 - a) (o + 1 - a') j * φ (i + j), mul_sum]
  refine sum_congr rfl fun A hA => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun A' hA' => ?_
  rw [(mem_powersetCard.1 hA).2, (mem_powersetCard.1 hA').2]
  simp_rw [← mul_sum]
  rw [sum_pairs univ (o + 1 - a) (o + 1 - a') (o + 2) (by omega) fun j => φ (#(A ∩ A') + j), card_univ, Fintype.card_fin]
  rfl

end Plan
end LowerBounds.Reject.Masked.Rows.Place
