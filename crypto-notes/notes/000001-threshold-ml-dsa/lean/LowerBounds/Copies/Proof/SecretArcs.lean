import Mathlib
/-! # Arcs on a cycle, and weights on a graph

Katona's bound on arcs that meet pairwise, and a bound on weights in `[0, 1]` at the vertices of a graph by its largest
independent set and the products along its edges. -/
namespace LowerBounds.Copies.Secret
open Finset

section graph
variable {ι : Type} [DecidableEq ι] (D : ι → ι → Prop) [DecidableRel D]

/-- Delete one end of each edge: what is left is independent. Edges are counted as ordered pairs. -/
theorem card_le_of_indep (hs : ∀ i j, D i j → D j i) (hi : ∀ i, ¬ D i i) {r : ℕ}
    (hr : ∀ H : Finset ι, (∀ i ∈ H, ∀ j ∈ H, ¬ D i j) → #H ≤ r) (H : Finset ι) :
    2 * #H ≤ 2 * r + #{z ∈ H ×ˢ H | D z.1 z.2} := by
  induction H using Finset.strongInduction with
  | H H ih =>
    by_cases h : ∀ i ∈ H, ∀ j ∈ H, ¬ D i j
    · have := hr H h; omega
    · obtain ⟨i, hiH, j, hjH, hij⟩ : ∃ i ∈ H, ∃ j ∈ H, D i j := by simpa using h
      have hne : i ≠ j := fun e => hi i (e ▸ hij)
      have h1 := ih (H.erase i) (erase_ssubset hiH)
      have h2 := card_erase_add_one hiH
      have h3 : {z ∈ H.erase i ×ˢ H.erase i | D z.1 z.2} ⊆ ({z ∈ H ×ˢ H | D z.1 z.2}.erase (i, j)).erase (j, i) := by
        rintro ⟨x, y⟩ hz
        simp only [mem_filter, mem_product, mem_erase, ne_eq, Prod.mk.injEq] at hz ⊢
        tauto
      have m1 : (i, j) ∈ {z ∈ H ×ˢ H | D z.1 z.2} := by simp [hiH, hjH, hij]
      have m2 : (j, i) ∈ {z ∈ H ×ˢ H | D z.1 z.2}.erase (i, j) := by simp [hiH, hjH, hs i j hij, hne.symm]
      have h4 := card_le_card h3
      have h5 := card_erase_add_one m1
      have h6 := card_erase_add_one m2
      omega

/-- The same for weights in `[0, 1]`: both sides are affine in each weight, so weights 0 and 1 are the worst case. -/
theorem sum_le_of_indep [Fintype ι] (hs : ∀ i j, D i j → D j i) (hi : ∀ i, ¬ D i i) {r : ℕ}
    (hr : ∀ H : Finset ι, (∀ i ∈ H, ∀ j ∈ H, ¬ D i j) → #H ≤ r) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    ∑ i, a i ≤ r + (∑ z : ι × ι with D z.1 z.2, a z.1 * a z.2) / 2 := by
  suffices h : ∀ (s : Finset ι) (a : ι → ℝ), (∀ i, 0 ≤ a i ∧ a i ≤ 1) → (∀ i ∉ s, a i = 0 ∨ a i = 1) →
      ∑ i, a i ≤ r + (∑ z : ι × ι with D z.1 z.2, a z.1 * a z.2) / 2 from h univ a ha (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a _ h01
    classical
    set H : Finset ι := {i | a i = 1} with hH
    have hind : ∀ i, a i = if i ∈ H then 1 else 0 := fun i => by
      rcases h01 i (by simp) with h | h <;> simp [hH, h]
    have e1 : ∑ i, a i = #H := by
      rw [sum_congr rfl fun i _ => hind i]; simp
    have e2 : ∑ z : ι × ι with D z.1 z.2, a z.1 * a z.2 = #{z ∈ H ×ˢ H | D z.1 z.2} := by
      rw [card_filter, Nat.cast_sum, sum_filter, ← sum_subset (subset_univ (H ×ˢ H))]
      · refine sum_congr rfl fun z hz => ?_
        rw [mem_product] at hz
        rw [hind z.1, hind z.2]; simp [hz.1, hz.2]
      · intro z _ hz
        rw [mem_product, not_and_or] at hz
        rw [hind z.1, hind z.2]; rcases hz with h | h <;> simp [h]
    have := card_le_of_indep D hs hi hr H
    rw [e1, e2]
    have : (2 * #H : ℝ) ≤ 2 * r + #{z ∈ H ×ˢ H | D z.1 z.2} := by exact_mod_cast this
    linarith
  | insert k s _ ih =>
    intro a ha h01
    have key : ∀ c : ℝ, c = 0 ∨ c = 1 → ∑ i, Function.update a k c i ≤
        r + (∑ z : ι × ι with D z.1 z.2, Function.update a k c z.1 * Function.update a k c z.2) / 2 := by
      intro c hc
      refine ih _ (fun i => ?_) fun i hi => ?_
      · by_cases h : i = k
        · rcases hc with rfl | rfl <;> simp [h]
        · simp [h, ha i]
      · by_cases h : i = k
        · simpa [h] using hc
        · simpa [h] using h01 i (by simp [h, hi])
    have e1 : ∑ i, a i = (1 - a k) * ∑ i, Function.update a k 0 i + a k * ∑ i, Function.update a k 1 i := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i = k
      · simp [h]
      · simp only [Function.update_of_ne h]; ring
    have e2 : ∑ z : ι × ι with D z.1 z.2, a z.1 * a z.2 =
        (1 - a k) * ∑ z : ι × ι with D z.1 z.2, Function.update a k 0 z.1 * Function.update a k 0 z.2 +
          a k * ∑ z : ι × ι with D z.1 z.2, Function.update a k 1 z.1 * Function.update a k 1 z.2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun z hz => ?_
      have hz' : D z.1 z.2 := (mem_filter.1 hz).2
      by_cases h1 : z.1 = k <;> by_cases h2 : z.2 = k
      · exact absurd (by rw [h1, h2] at hz'; exact hz') (hi k)
      · simp [h1, Function.update_of_ne h2]
      · simp only [h2, Function.update_of_ne h1, Function.update_self]; ring
      · simp only [Function.update_of_ne h1, Function.update_of_ne h2]; ring
    have k0 := mul_le_mul_of_nonneg_left (key 0 (.inl rfl)) (sub_nonneg.2 (ha k).2)
    have k1 := mul_le_mul_of_nonneg_left (key 1 (.inr rfl)) (ha k).1
    rw [e1, e2]
    linarith
end graph

section arcs
variable {n r : ℕ}

/-- The arc of `r` points from `i` on a cycle of `n` points. -/
def arc (r : ℕ) (i : ZMod n) : Finset (ZMod n) := (range r).image fun t : ℕ => i + t

theorem mem_arc {i x : ZMod n} : x ∈ arc r i ↔ ∃ t < r, i + (t : ℕ) = x := by simp [arc]

theorem cast_inj {s t : ℕ} (hs : s < n) (ht : t < n) (h : (s : ZMod n) = t) : s = t := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h

theorem card_arc (h : r ≤ n) (i : ZMod n) : #(arc r i) = r := by
  rw [arc, card_image_of_injOn, card_range]
  intro s hs t ht e
  simp only [coe_range, Set.mem_Iio] at hs ht
  exact cast_inj (by omega) (by omega) (add_left_cancel e)

theorem disjoint_arc (h : 2 * r ≤ n) (i : ZMod n) : Disjoint (arc r i) (arc r (i + r)) := by
  rw [disjoint_left]
  intro x h1 h2
  obtain ⟨s, hs, e1⟩ := mem_arc.1 h1
  obtain ⟨t, ht, e2⟩ := mem_arc.1 h2
  have : (s : ZMod n) = (r + t : ℕ) := by push_cast; linear_combination e1 - e2
  have := cast_inj (by omega) (by omega) this
  omega

/-- **Katona's bound.** At most `r` arcs of `r` points meet pairwise on a cycle of `2 r` or more points. -/
theorem katona (h : 2 * r ≤ n) (H : Finset (ZMod n)) (hH : ∀ i ∈ H, ∀ j ∈ H, ¬ Disjoint (arc r i) (arc r j)) :
    #H ≤ r := by
  rcases H.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · simp
  have cover : H ⊆ (range r).biUnion fun k : ℕ => H ∩ {s + k, s + k - r} := by
    intro j hj
    obtain ⟨x, h1, h2⟩ := not_disjoint_iff.1 (hH j hj s hs)
    obtain ⟨t, ht, e1⟩ := mem_arc.1 h1
    obtain ⟨u, hu, e2⟩ := mem_arc.1 h2
    simp only [mem_biUnion, mem_range, mem_inter, mem_insert, mem_singleton]
    by_cases c : t ≤ u
    · exact ⟨u - t, by omega, hj, .inl (by rw [Nat.cast_sub c]; linear_combination e1 - e2)⟩
    · refine ⟨r + u - t, by omega, hj, .inr ?_⟩
      rw [Nat.cast_sub (by omega)]; push_cast; linear_combination e1 - e2
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ 1 fun k _ => card_le_one.2 fun a ha b hb => ?_).trans (by simp)
  have hd := disjoint_arc h (s + k - r)
  rw [sub_add_cancel] at hd
  simp only [mem_inter, mem_insert, mem_singleton] at ha hb
  rcases ha with ⟨ha, rfl | rfl⟩ <;> rcases hb with ⟨hb, rfl | rfl⟩
  · rfl
  · exact absurd hd.symm (hH _ ha _ hb)
  · exact absurd hd (hH _ ha _ hb)
  · rfl

/-- An arc misses at most `n - 2 r + 1` arcs. -/
theorem card_disjoint_arc [NeZero n] (hr : 0 < r) (h : 2 * r ≤ n) (i : ZMod n) :
    #{j | Disjoint (arc r i) (arc r j)} + 2 * r ≤ n + 1 := by
  have sub : ({j | Disjoint (arc r i) (arc r j)} : Finset (ZMod n)) ⊆ (arc (2 * r - 1) (i - ((r - 1 : ℕ) : ZMod n)))ᶜ := by
    intro j hj
    rw [mem_compl]
    intro hm
    obtain ⟨t, ht, e⟩ := mem_arc.1 hm
    refine not_disjoint_iff.2 ?_ (mem_filter.1 hj).2
    by_cases c : r - 1 ≤ t
    · exact ⟨j, mem_arc.2 ⟨t - (r - 1), by omega, by rw [Nat.cast_sub c]; linear_combination e⟩,
        mem_arc.2 ⟨0, hr, by simp⟩⟩
    · exact ⟨i, mem_arc.2 ⟨0, hr, by simp⟩,
        mem_arc.2 ⟨r - 1 - t, by omega, by rw [Nat.cast_sub (by omega)]; linear_combination -e⟩⟩
  have := card_le_card sub
  rw [card_compl, card_arc (by omega), ZMod.card] at this
  omega
end arcs
end LowerBounds.Copies.Secret
