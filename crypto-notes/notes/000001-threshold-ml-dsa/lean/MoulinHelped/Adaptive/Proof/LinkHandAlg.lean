import MoulinHelped.Adaptive.Proof.LinkLate
/-! # The algebra of a gap in the values of the tag test of a resharing -/
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Fast.First
open MoulinHelped.Adaptive.Tags (Elt row rowOf maskGap pairGap prodGap element_row row_congr row_add cut_row)
open scoped ENNReal
variable {G : Setup} {ρ : ℕ}

omit [Bad] in
/-- A move whose size can be read from its result keeps the uniform distribution. -/
theorem mean_shear {A : Type} [Fintype A] [AddCommGroup A] (δ : A → A) (h : ∀ u u', u + δ u = u' + δ u' → δ u = δ u') (F : A → ℝ≥0∞) :
    avg (unif A) (fun u => F (u + δ u)) = avg (unif A) F :=
  Up.mean_unif_equiv (Equiv.ofBijective (fun u => u + δ u) (Finite.injective_iff_bijective.1 fun u u' (e : u + δ u = u' + δ u') =>
    add_right_cancel (h u u' e ▸ e))) F
/-- The row y, with the blind that keeps the test of all rows under the coin r. -/
def blinded (r : Elt) (X : Vals) (y : ℕ → Elt) : Vals := row (update y 6 (-wide (fitSum (5960, 2704) r (cat (5912, 2608) X (row (update y 6 0))))))
theorem element_blinded (r : Elt) (X : Vals) (y : ℕ → Elt) {k : ℕ} (h : k < 8) (h' : k ≠ 6) : element (blinded r X y) k = y k := by
  rw [blinded, element_row _ h, update_of_ne h']
theorem fit_blinded (r : Elt) (X : Vals) (y : ℕ → Elt) : fitSum (5960, 2704) r (cat (5912, 2608) X (blinded r X y)) = 0 := by
  unfold blinded
  generalize hb : -wide (fitSum (5960, 2704) r (cat (5912, 2608) X (row (update y 6 0)))) = β
  have e : row (update y 6 β) = row (update y 6 0) + row (Pi.single 6 β) := by
    rw [← row_add]
    refine row_congr fun k _ => ?_
    by_cases c : k = 6
    · simp [c]
    · simp [c]
  have z : cut (48, 96) (row (Pi.single 6 β)) = 0 := by
    funext i
    refine Prod.ext ?_ ?_ <;> simp only [cut, Tags.row_fst, Tags.row_snd] <;> split_ifs <;>
      first | rfl | (rw [Pi.single_eq_of_ne (by omega)]; simp)
  rw [e, ← add_zero X, cat_add, ← fitSumL_apply, map_add, fitSumL_apply, fitSumL_apply, Tags.fit_tail r z,
    element_row _ (by decide), Pi.single_eq_same, ← hb, ← narrowAdd_apply (-_), map_neg, narrowAdd_apply, narrow_wide,
    cut_fitSum le_rfl le_rfl, add_neg_cancel]
/-- On points that fit, the weighted change of a product is the change of the product of the secrets. -/
theorem maskGap_on (hG : G.Ok) {D : Finset (Party G)} (hD : D ⊆ G.members ρ) (hc : #D = 2 * G.f ρ + 1) {E : Party G → OutputShares} {α : Party G → ℕ → Elt}
    (hα : ∀ j ∈ G.members ρ \ G.corrupt, ∀ k ∈ [0, 1, 3, 4], element (E j .tagTest) k = α j k) {c : ℕ → Vals}
    (fit : ∀ j ∈ G.members ρ \ G.corrupt, cut (48, 96) (E j .tagTest) = curve (G.f ρ) c (G.point j)) (a b a' b' : Elt) : let e := element (c 0)
    maskGap D ρ α 0 1 a b = (e 0 + a) * (e 1 + b) - e 0 * e 1 ∧ maskGap D ρ α 3 4 a' b' = (e 3 + a') * (e 4 + b') - e 3 * e 4 := by
  have sub := sdiff_subset_sdiff hD (subset_refl G.corrupt)
  have h := Tags.triples_sum hG hD hc E c (fun j hj => fit j (sub hj)) (rowOf [a, b, 0, a', b'])
  rw [sum_congr rfl fun j hj => by
      rw [Tags.triples_gap (hα j (sub hj)) (z := vanishing ρ j) (τ := rowOf [a, b, 0, a', b']) (by simp), add_sub_cancel_left],
    sum_subset sub fun j hj hn => by rw [weightIn, if_neg fun c => hn (mem_sdiff.2 ⟨c, (mem_sdiff.1 hj).2⟩), zero_smul], Tags.sum_pairGap,
    Pi.single_add, Tags.triples_gap (α := element (c 0)) (z := 1) (τ := rowOf [a, b, 0, a', b']) (by simp) (by simp), add_sub_cancel_left, pairGap] at h
  have h1 := congrArg (element · 0) h
  have h2 := congrArg (element · (0 + 1)) h
  simp only [element_cat_zero] at h1
  simp only [element_cat_succ] at h2
  rw [element_at_zero, element_at_zero, wide_narrow, wide_narrow] at h2
  simpa [rowOf, element_row, prodGap] using And.intro h1 h2
/-- The parties that multiply in the first round of a resharing. -/
def firsts (G : Setup) (ρ : ℕ) : Finset (Party G) := (((G.members ρ).sort (· ≤ ·)).take (2 * G.f ρ + 1)).toFinset
omit [Bad] in
theorem firsts_subset : firsts G ρ ⊆ G.members ρ := fun _ h => (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 h))
theorem firsts_card (hG : G.Ok) (ne : (G.members ρ).Nonempty) : #(firsts G ρ) = 2 * G.f ρ + 1 := by
  have := roster_bounds hG ne
  rw [firsts, List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist ..)), List.length_take, length_sort]; omega
variable (α : (ℕ → Elt) → Party G → ℕ → Elt) (X : Vals) (B : Elt → Elt) (δ : Elt × Elt)
variable (ρ) in
/-- The gap of the test values, where e gives the secrets on the lower side and α e the points. -/
def testGapOf (e : ℕ → Elt) : Vals := blinded (e 7) X
  ([0, B (e 7), maskGap (firsts G ρ) ρ (α e) 0 1 0 (B (e 7)), δ.1, δ.2, maskGap (firsts G ρ) ρ (α e) 3 4 δ.1 δ.2].getD · 0)
theorem element_testGapOf (e : ℕ → Elt) : let σ := element (testGapOf ρ α X B δ e)
    σ 0 = 0 ∧ σ 1 = B (e 7) ∧ σ 2 = maskGap (firsts G ρ) ρ (α e) 0 1 0 (B (e 7)) ∧ σ 3 = δ.1 ∧ σ 4 = δ.2 ∧
      σ 5 = maskGap (firsts G ρ) ρ (α e) 3 4 δ.1 δ.2 ∧ σ 7 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact element_blinded _ _ _ (by decide) (by decide)
theorem testGapOf_read (loc : ∀ e e' j k, e k = e' k → α e j k = α e' j k) {e e' : ℕ → Elt}
    (h : ∀ k < 8, e k + element (testGapOf ρ α X B δ e) k = e' k + element (testGapOf ρ α X B δ e') k) :
    testGapOf ρ α X B δ e = testGapOf ρ α X B δ e' := by
  obtain ⟨a0, a1, -, a3, a4, -, a7⟩ := element_testGapOf (ρ := ρ) α X B δ e
  obtain ⟨b0, b1, -, b3, b4, -, b7⟩ := element_testGapOf (ρ := ρ) α X B δ e'
  have h7 : e 7 = e' 7 := by simpa only [a7, b7, add_zero] using h 7 (by decide)
  have h0 : e 0 = e' 0 := by simpa only [a0, b0, add_zero] using h 0 (by decide)
  have h1 : e 1 = e' 1 := by simpa only [a1, b1, h7, add_left_inj] using h 1 (by decide)
  have h3 : e 3 = e' 3 := by simpa only [a3, b3, add_left_inj] using h 3 (by decide)
  have h4 : e 4 = e' 4 := by simpa only [a4, b4, add_left_inj] using h 4 (by decide)
  simp only [testGapOf, maskGap, prodGap, h7, loc e e' _ 0 h0, loc e e' _ 1 h1, loc e e' _ 3 h3, loc e e' _ 4 h4]
theorem testGapOf_sum (hG : G.Ok) (ne : (G.members ρ).Nonempty) (e : ℕ → Elt) :
    ∑ j ∈ G.members ρ \ G.corrupt, -(weightIn (firsts G ρ) j • pairGap (α e j) (vanishing ρ j) (testGapOf ρ α X B δ e)) = 0 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, -⟩ := element_testGapOf (ρ := ρ) α X B δ e
  rw [sum_neg_distrib, Tags.sum_pairGap, Tags.weights_Z hG firsts_subset (by rw [firsts_card hG ne]; omega), map_one, a0, a1, a2, a3, a4, a5]
  simp [narrow_zero, cat_zero]
end MoulinHelped.Adaptive.Link
