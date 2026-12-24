import ExactSeeds.Prep.Statement.Sized
/-! # The figures on the size of the batch program -/
noncomputable section
namespace ExactSeeds.Prep.Gates
open Classical Finset Batch Lines Sizes
open scoped BigOperators

theorem figures : Figures := by
  unfold Figures
  decide +kernel

/-- An adder of a chain has a bound at most that of the chain. -/
theorem most_le_of_adder {ι : Type} (w : ℕ) {a c : Chain ι} (h : c ∈ adders a) : c.most w ≤ a.most w := by
  induction a with
  | col d => exact absurd h (notMem_empty _)
  | add a b ha hb =>
    rcases mem_insert.1 h with rfl | h
    · exact le_rfl
    rcases mem_union.1 h with h | h
    exacts [(ha h).trans (Nat.le_add_right ..), (hb h).trans (Nat.le_add_left ..)]
  | neg a ha => exact (ha h).trans (Nat.le_sub_one_of_lt (Nat.lt_size_self _))
  | two a ha => exact (ha h).trans (Nat.le_mul_of_pos_left _ two_pos)
theorem carries_le {κ ι : Type} [Fintype κ] (chain : κ → Chain ι) {w a e : ℕ} (few : ∀ i, #(adders (chain i)) ≤ a)
    (lt : ∀ i, (chain i).most w < 2 ^ (e + 1)) : carries chain w ≤ Fintype.card κ * (e * a) := by
  refine (sum_le_card_nsmul _ _ e fun c hc => ?_).trans ?_
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 hc
    have := Nat.size_le.2 ((most_le_of_adder w hi).trans_lt (lt i))
    omega
  · rw [smul_eq_mul, mul_comm e, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (card_biUnion_le_card_mul _ _ _ fun i _ => few i)
theorem short : Design.Short := fun _ D a ⟨_, h6, h⟩ few => by
  have two : 2 ^ D.k ≤ 2 ^ 6 := Nat.pow_le_pow_right two_pos h6
  exact ⟨(carries_le D.chain (e := 28) few fun i => by have := (h i).1; omega).trans_eq (by rw [ZMod.card]),
    (carries_le D.chain (e := 14) few fun i => by have := (h i).2; omega).trans_eq (by rw [ZMod.card])⟩

theorem sum_part {α : Type} [AddCommMonoid α] (f : Part → α) : ∑ P, f P = f .low + (f .kept + f .fresh) := by
  rw [show (univ : Finset Part) = {.low, .kept, .fresh} from rfl, sum_insert (by decide), sum_insert (by decide), sum_singleton]
theorem sum_stock {α : Type} [AddCommMonoid α] (f : Stock → α) :
    ∑ s, f s = f .nonce + (f .round + (∑ u, f (.digit u) + ∑ P, f (.mask P))) := by
  rw [← (proxy_equiv% Stock).sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  rfl
theorem built_mono {N : ℕ} {D : Design N} {T : Times} {c c' : ℕ × ℕ} (h : D.Built T c) (le : c ≤ c') : D.Built T c' := by
  obtain ⟨Node, i, round, prods, lin, opens, gives, a, b, d, e, f, g⟩ := h
  exact ⟨Node, i, round, prods, lin, opens, gives, a, b, d, e, f.trans le.1, fun r => (g r).trans le.2⟩
theorem sortRounds_eq {N : ℕ} {D : Design N}
    (h : D.lay .low = Sorter.lowLayout ∧ D.lay .kept = Sorter.keptLayout ∧ D.lay .fresh = Sorter.freshLayout) : D.sortRounds = 28 := by
  obtain ⟨⟨-, a⟩, ⟨-, b⟩, -, c⟩ := figures
  rw [Design.sortRounds, show (univ : Finset Part) = {.low, .kept, .fresh} from rfl, sup_insert, sup_insert, sup_singleton,
    h.1, h.2.1, h.2.2, a, b, c]
  rfl
/-- The size at the design's sortings, by stocks and parts. -/
theorem size_eq {N : ℕ} {D : Design N} (b : Stock → ℕ)
    (h : D.lay .low = Sorter.lowLayout ∧ D.lay .kept = Sorter.keptLayout ∧ D.lay .fresh = Sorter.freshLayout) :
    D.size b = ∑ s : Stock, ((b s + D.M - 1) / D.M) • (carries D.chain s.width, carries D.chain s.width) +
      b .nonce • (20, 20) + ∑ u, b (.digit u) • (15, 15) + (D.parts b .low • (76562, 652279) +
        (D.parts b .kept • (14625, 195991) + D.parts b .fresh • (10472, 116222))) := by
  obtain ⟨⟨a, -⟩, ⟨a', -⟩, a'', -⟩ := figures
  rw [Design.size, sum_part, h.1, h.2.1, h.2.2, a, a', a'']
  rfl

theorem linear (h : Design.Sized) : Design.Linear := fun N D c c' narrow lay large small => ⟨by simp only [schedule]; omega, by
  have := h N D (fun _ => D.n) narrow fun _ hr => hr
  rw [sortRounds_eq lay] at this
  refine built_mono this ?_
  have g : (D.n + D.M - 1) / D.M * D.M ≤ D.n + D.M := (Nat.div_mul_le_self ..).trans (Nat.sub_le ..)
  have a : (D.n + D.M - 1) / D.M * carries D.chain 23 ≤ c * (D.n + D.M) :=
    (Nat.mul_le_mul_left _ large).trans (by rw [← mul_assoc, mul_comm]; exact Nat.mul_le_mul_left _ g)
  have a' : (D.n + D.M - 1) / D.M * carries D.chain 10 ≤ c' * (D.n + D.M) :=
    (Nat.mul_le_mul_left _ small).trans (by rw [← mul_assoc, mul_comm]; exact Nat.mul_le_mul_left _ g)
  have p₁ : D.parts (fun _ => D.n) .low ≤ D.n / 1536 + 1 := min_le_right ..
  have p₂ : D.parts (fun _ => D.n) .kept ≤ D.n / 768 + 1 := min_le_right ..
  have p₃ : D.parts (fun _ => D.n) .fresh ≤ D.n / 512 + 1 := min_le_right ..
  have u : Fintype.card Use = 6 := by decide
  have p : Fintype.card Part = 3 := by decide
  rw [size_eq _ lay, sum_stock, add_mul, mul_assoc, mul_assoc]
  simp only [Stock.width, sum_const, card_univ, u, p, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
  omega⟩
end ExactSeeds.Prep.Gates
