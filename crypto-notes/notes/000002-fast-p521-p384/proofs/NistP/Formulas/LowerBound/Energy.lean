import NistP.Formulas.LowerBound.Envelope

/-!
# The energy of a family of envelopes
-/
namespace NistP.LowerBound

open Function

variable {P : Type*}

theorem finsum_eq_zero_of_nonneg {g : P → ℝ} (hg : (support g).Finite) (h0 : ∀ Q, 0 ≤ g Q)
    (h : ∑ᶠ Q, g Q ≤ 0) (Q : P) : g Q = 0 := by
  by_contra hQ
  rw [finsum_eq_sum g hg] at h
  have := Finset.single_le_sum (f := g) (fun Q _ => h0 Q) (hg.mem_toFinset.2 hQ)
  exact hQ (le_antisymm (this.trans h) (h0 Q))

theorem finsum_le_finsum_of_finite {g g' : P → ℝ} (hg : (support g).Finite) (hg' : (support g').Finite)
    (h : ∀ Q, g Q ≤ g' Q) : ∑ᶠ Q, g Q ≤ ∑ᶠ Q, g' Q := finsum_le_finsum hg hg' h

section Fiber
variable {π : P → P} (h4 : ∀ Q, (π ⁻¹' {Q}).ncard = 4)
include h4

theorem surjective_of_fiber : Surjective π := fun Q => by
  obtain ⟨Q', h⟩ := Set.nonempty_of_ncard_ne_zero (s := π ⁻¹' {Q}) (by rw [h4]; norm_num)
  exact ⟨Q', h⟩

theorem finite_preimage_of_fiber {S : Set P} (hS : S.Finite) : (π ⁻¹' S).Finite :=
  hS.preimage' fun Q _ => Set.finite_of_ncard_ne_zero (by rw [h4]; norm_num)

theorem finsum_comp_of_fiber {g : P → ℝ} (hg : (support g).Finite) : ∑ᶠ Q, g (π Q) = 4 * ∑ᶠ Q, g Q := by
  classical
  have hg' : (support fun Q => g (π Q)).Finite := finite_preimage_of_fiber h4 hg
  rw [finsum_eq_sum _ hg', finsum_eq_sum _ hg, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (t := hg.toFinset) (g := π) (by simp)]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  have e : (hg'.toFinset.filter fun Q' => π Q' = Q).card = 4 := by
    rw [← h4 Q, ← Set.ncard_coe_finset]
    congr 1
    ext Q'
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, mem_support, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff, and_iff_right_iff_imp]
    rintro rfl
    simpa using hQ
  rw [Finset.sum_congr rfl (g := fun _ => g Q) fun Q' h => by rw [(Finset.mem_filter.1 h).2], Finset.sum_const, e]
  simp

end Fiber

/-- One envelope of top slope `T` for each point, almost all of them `T * max x 0`. -/
structure Fam (P : Type*) where
  T : ℕ
  M : P → Multiset ℝ
  card : ∀ Q, (M Q).card = T
  fin : {Q | ∃ s ∈ M Q, s ≠ 0}.Finite

namespace Fam
variable (H H' : Fam P)

/-- The degree of the curve at infinity that the values of top weight map to. -/
noncomputable def mass : ℝ := -∑ᶠ Q, (H.M Q).sum

/-- The pairing of two families. -/
noncomputable def pair : ℝ := ∑ᶠ Q, loc (H.M Q) (H'.M Q)

/-- The envelope of `H`, summed over the corners of `H'`. -/
noncomputable def over (Q : P) : ℝ := ((H'.M Q).map (rep (H.M Q))).sum

theorem finite_sum : (support fun Q => (H.M Q).sum).Finite :=
  H.fin.subset fun Q hQ => by
    by_contra h
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at h
    exact hQ (Multiset.sum_eq_zero h)

theorem finite_over : (support (over H H')).Finite :=
  (H.fin.union H'.fin).subset fun Q hQ => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_not] at h
    refine hQ (Multiset.sum_eq_zero fun t ht => ?_)
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 ht
    exact rep_of_le fun t ht => by rw [h.1 t ht, h.2 s hs]

theorem over_nonneg (Q : P) : 0 ≤ over H H' Q :=
  Multiset.sum_nonneg fun t ht => by
    obtain ⟨s, -, rfl⟩ := Multiset.mem_map.1 ht
    exact rep_nonneg ..

theorem pair_comm : pair H H' = pair H' H := by simp only [pair, loc_comm]

theorem finite_mul (c : ℝ) {g : P → ℝ} (hg : (support g).Finite) : (support fun Q => c * g Q).Finite :=
  hg.subset fun Q hQ h => hQ (by simp only [h, mul_zero])

theorem loc_eq_over (Q : P) : loc (H.M Q) (H'.M Q) = over H H' Q - H.T * (H'.M Q).sum := by
  rw [loc_eq, H.card]; rfl

theorem finite_loc : (support fun Q => loc (H.M Q) (H'.M Q)).Finite :=
  ((finite_over H H').union H'.finite_sum).subset fun Q hQ => by
    by_contra h
    simp only [Set.mem_union, mem_support, not_or, not_not] at h
    exact hQ (by simp only [loc_eq_over, h.1, h.2, mul_zero, sub_zero])

theorem pair_eq : pair H H' = ∑ᶠ Q, over H H' Q + H.T * H'.mass := by
  simp only [pair, loc_eq_over]
  rw [finsum_sub_distrib (finite_over H H') (finite_mul _ H'.finite_sum), ← mul_finsum' _ _ H'.finite_sum, mass]
  ring

/-- The pairing grows with the first family; in the case of equality, the envelopes agree at the corners. -/
theorem pair_le {H₁ H₂ H' : Fam P} {c : ℝ} (h : ∀ Q, ∀ s ∈ H'.M Q, rep (H₁.M Q) s ≤ c * rep (H₂.M Q) s)
    (hT : H₁.T * H'.mass ≤ c * (H₂.T * H'.mass)) :
    pair H₁ H' ≤ c * pair H₂ H' ∧ (c * pair H₂ H' ≤ pair H₁ H' →
      (∀ Q, ∀ s ∈ H'.M Q, rep (H₁.M Q) s = c * rep (H₂.M Q) s) ∧ H₁.T * H'.mass = c * (H₂.T * H'.mass)) := by
  have e : ∀ Q, c * over H₂ H' Q - over H₁ H' Q
      = ((H'.M Q).map fun s => c * rep (H₂.M Q) s - rep (H₁.M Q) s).sum := fun Q => by
    rw [Multiset.sum_map_sub, Multiset.sum_map_mul_left]; rfl
  have pos : ∀ Q, ∀ t ∈ (H'.M Q).map fun s => c * rep (H₂.M Q) s - rep (H₁.M Q) s, 0 ≤ t := fun Q t ht => by
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 ht
    linarith [h Q s hs]
  have f₂ := finite_mul c (finite_over H₂ H')
  have sub := finsum_sub_distrib f₂ (finite_over H₁ H')
  have nn : ∀ Q, 0 ≤ c * over H₂ H' Q - over H₁ H' Q := fun Q => e Q ▸ Multiset.sum_nonneg (pos Q)
  have tot := finsum_nonneg nn
  rw [pair_eq, pair_eq, mul_add, mul_finsum' _ _ (finite_over H₂ H')]
  refine ⟨by linarith, fun hle => ⟨fun Q s hs => ?_, by linarith⟩⟩
  have z := finsum_eq_zero_of_nonneg (g := fun Q => c * over H₂ H' Q - over H₁ H' Q)
    ((f₂.union (finite_over H₁ H')).subset fun Q hQ => by
      by_contra h
      simp only [Set.mem_union, mem_support, not_or, not_not] at h
      exact hQ (by simp only [h.1, h.2, sub_zero])) nn (by linarith) Q
  rw [e] at z
  have := Multiset.all_zero_of_le_zero_le_of_sum_eq_zero (pos Q) z _ (Multiset.mem_map_of_mem _ hs)
  linarith

/-- The energy grows with the family. -/
theorem pair_self_le {H H' : Fam P} (h : ∀ Q x, rep (H.M Q) x ≤ rep (H'.M Q) x) (hT : H.T ≤ H'.T)
    (hm : 0 ≤ H.mass) (hm' : 0 ≤ H'.mass) : pair H H ≤ pair H' H' := by
  have hT' : (H.T : ℝ) ≤ H'.T := by exact_mod_cast hT
  have a := (pair_le (H₁ := H) (H₂ := H') (H' := H) (c := 1) (fun Q s _ => by simpa using h Q s)
    (by nlinarith)).1
  have b := (pair_le (H₁ := H) (H₂ := H') (H' := H') (c := 1) (fun Q s _ => by simpa using h Q s)
    (by nlinarith)).1
  rw [pair_comm H' H] at a
  linarith

/-- A line is added that lies below twice the envelope: the energy doubles at most. -/
theorem pair_step {H H' : Fam P} {o : P → ℝ} (h : ∀ Q x, rep (H'.M Q) x = max (rep (H.M Q) x) (H'.T * x - o Q))
    (h2 : ∀ Q x, H'.T * x - o Q ≤ 2 * rep (H.M Q) x) (hT : H.T ≤ H'.T) (hT2 : H'.T ≤ 2 * H.T)
    (hm : 0 ≤ H.mass) (ho : ∑ᶠ Q, o Q = 0) :
    pair H' H' ≤ 2 * pair H H ∧ (2 * pair H H ≤ pair H' H' →
      (∀ Q, ∀ s ∈ H.M Q, rep (H'.M Q) s = 2 * rep (H.M Q) s) ∧ (0 < H.mass → H'.T = 2 * H.T)) := by
  have top : (H'.T : ℝ) * H'.mass = H.T * H'.mass := by
    rcases hT.eq_or_lt with e | lt
    · rw [e]
    · have : H'.mass = 0 := by
        rw [mass, finsum_congr fun Q => sum_eq_of_lt (M := H.M Q) (o := o Q) (by rw [H'.card]; exact h Q)
          (by rw [H.card, H'.card]; exact lt), ho, neg_zero]
      simp [this]
  have a : pair H' H' = pair H' H := by
    rw [pair_comm H' H, pair_eq, pair_eq, top]
    congr 1
    refine finsum_congr fun Q => congrArg Multiset.sum (Multiset.map_congr rfl fun s hs => ?_)
    exact rep_eq_of_mem (h Q) hs
  have hT2' : (H'.T : ℝ) ≤ 2 * H.T := by exact_mod_cast hT2
  obtain ⟨b, c⟩ := pair_le (H₁ := H') (H₂ := H) (H' := H) (c := 2)
    (fun Q s _ => by rw [h]; exact max_le (by linarith [rep_nonneg (H.M Q) s]) (h2 Q s)) (by nlinarith)
  rw [a]
  refine ⟨b, fun hle => ⟨(c hle).1, fun hpos => ?_⟩⟩
  have : (H'.T : ℝ) = 2 * H.T := mul_right_cancel₀ hpos.ne' (by linarith [(c hle).2])
  exact_mod_cast this

section Pull
variable {π : P → P} (h4 : ∀ Q, (π ⁻¹' {Q}).ncard = 4) (D : ℕ) {c : P → ℝ} (hc : (support c).Finite)

/-- The family of the next period. -/
noncomputable def pull : Fam P where
  T := D * H.T
  M Q := LowerBound.pull D (c Q) (H.M (π Q))
  card Q := by rw [card_pull, H.card]
  fin := ((finite_preimage_of_fiber h4 H.fin).union hc).subset fun Q ⟨s, hs, h0⟩ => by
    by_contra h
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, mem_support, not_or, not_exists, not_and,
      not_not] at h
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_nsmul hs)
    exact h0 (by simp only [h.1 t ht, h.2, add_zero, zero_div])

variable {D} (hD : 0 < D) (h0 : ∑ᶠ Q, c Q = 0)
include hD h0

theorem mass_pull : (H.pull h4 D hc).mass = 4 * H.mass := by
  simp only [mass, pull, sum_pull hD, H.card]
  rw [finsum_add_distrib (finite_preimage_of_fiber h4 H.finite_sum) (finite_mul _ hc),
    finsum_comp_of_fiber h4 H.finite_sum, ← mul_finsum' _ _ hc, h0]
  ring

theorem pair_pull : pair (H.pull h4 D hc) (H.pull h4 D hc) = 4 * D * pair H H := by
  simp only [pair, pull, loc_pull hD, H.card]
  have f := finite_mul (D : ℝ) (finite_loc H H)
  rw [finsum_sub_distrib (finite_preimage_of_fiber h4 f) (finite_mul _ hc), finsum_comp_of_fiber h4 f,
    ← mul_finsum' _ _ hc, h0, ← mul_finsum' _ _ (finite_loc H H)]
  ring

end Pull
end Fam
end NistP.LowerBound
