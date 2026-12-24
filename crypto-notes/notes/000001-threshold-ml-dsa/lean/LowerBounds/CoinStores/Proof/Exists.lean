import LowerBounds.CoinStores.Proof.Lower

/-! # The least store exists

Hall's theorem gives each equation that meets a set `H` a place of its own at `H`. So a minor is a nonzero polynomial in
the public vectors, of degree one in each entry, and in a large field some point makes the minors of all `H` nonzero. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace LowerBounds.CoinStores

open Finset LowerBounds.Entropy Module
open scoped Classical

theorem mean_le_mean {a : ℕ → ℕ} (ha : Monotone a) {j m : ℕ} (h : j ≤ m) :
    m * ∑ i ∈ range j, a i ≤ j * ∑ i ∈ range m, a i := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m h ih =>
    have : ∑ i ∈ range j, a i ≤ j * a m := by
      simpa using sum_le_card_nsmul (range j) a (a m) fun i hi => ha ((mem_range.1 hi).le.trans h)
    rw [sum_range_succ]
    nlinarith

theorem choose_add_eq (t g j : ℕ) : (t + j).choose (g + 1) = t.choose (g + 1) + ∑ i ∈ range j, (t + i).choose g := by
  induction j with
  | zero => simp
  | succ j ih => rw [← add_assoc, Nat.choose_succ_succ', ih, sum_range_succ]; ring

/-- The equations: one for each slot and each set of `g` parties. -/
abbrev Eqn (q N g : ℕ) : Type := Fin q × ↥(powersetCard g (univ : Finset (Fin N)))

/-- The places, with `d` residues at each party. -/
abbrev Spot (N d : ℕ) : Type := Σ _ : Fin N, Fin d

theorem hall {q N g d t : ℕ} (hg : 1 ≤ g) (H : Finset (Fin N)) (hH0 : 0 < H.card) (hC : Hᶜ.card = t)
    (hd : q * N.choose g ≤ H.card * d + q * t.choose g) :
    ∃ f : {z : Eqn q N g // ¬ z.2.1 ⊆ Hᶜ} → Spot N d, Function.Injective f ∧ ∀ z, (f z).1 ∈ z.1.2.1 ∧ (f z).1 ∈ H := by
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  have hN : N = t + H.card := by
    have := card_add_card_compl H
    rw [Fintype.card_fin] at this; omega
  have := (all_card_le_biUnion_card_iff_exists_injective (fun z : {z : Eqn q N (g + 1) // ¬ z.2.1 ⊆ Hᶜ} =>
    univ.filter fun k : Spot N d => k.1 ∈ z.1.2.1 ∧ k.1 ∈ H)).1 fun J => ?_
  · obtain ⟨f, hf, h⟩ := this
    exact ⟨f, hf, fun z => (mem_filter.1 (h z)).2⟩
  let K := J.biUnion fun z => z.1.2.1 ∩ H
  have hK : K ⊆ H := biUnion_subset.2 fun z _ => inter_subset_right
  have e1 : (J.biUnion fun z => univ.filter fun k : Spot N d => k.1 ∈ z.1.2.1 ∧ k.1 ∈ H).card = K.card * d := by
    rw [show (J.biUnion fun z => univ.filter fun k : Spot N d => k.1 ∈ z.1.2.1 ∧ k.1 ∈ H) = K.sigma fun _ => univ from by
      ext k; simp [K], card_sigma]
    simp
  have e2 : J.card ≤ q * ((powersetCard (g + 1) (Hᶜ ∪ K)) \ powersetCard (g + 1) Hᶜ).card := by
    refine le_of_le_of_eq ?_ (by rw [card_product, card_univ, Fintype.card_fin] : 
      ((univ : Finset (Fin q)) ×ˢ ((powersetCard (g + 1) (Hᶜ ∪ K)) \ powersetCard (g + 1) Hᶜ)).card = _)
    refine card_le_card_of_injOn (fun z => (z.1.1, z.1.2.1)) (fun z hz => ?_) fun z _ z' _ e => ?_
    · have hz2 := (mem_powersetCard.1 z.1.2.2).2
      refine mem_coe.2 (mem_product.2 ⟨mem_univ _, mem_sdiff.2 ⟨mem_powersetCard.2 ⟨fun i hi => ?_, hz2⟩, fun h => ?_⟩⟩)
      · by_cases hiH : i ∈ H
        · exact mem_union_right _ (mem_biUnion.2 ⟨z, hz, mem_inter.2 ⟨hi, hiH⟩⟩)
        · exact mem_union_left _ (mem_compl.2 hiH)
      · exact z.2 (mem_powersetCard.1 h).1
    · simp only [Prod.mk.injEq] at e
      exact Subtype.ext (Prod.ext e.1 (Subtype.ext e.2))
  rw [card_sdiff_of_subset (powersetCard_mono subset_union_left), card_powersetCard, card_powersetCard,
    card_union_of_disjoint (disjoint_left.2 fun i hi hi' => mem_compl.1 hi (hK hi')), hC, choose_add_eq,
    Nat.add_sub_cancel_left] at e2
  have e3 := mean_le_mean (a := fun i => (t + i).choose g) (fun i j h => Nat.choose_le_choose g (by omega))
    (card_le_card hK)
  have e4 : N.choose (g + 1) = t.choose (g + 1) + ∑ i ∈ range H.card, (t + i).choose g := by
    rw [← choose_add_eq, ← hN]
  rw [e4] at hd
  rw [e1]
  refine Nat.le_of_mul_le_mul_left ?_ hH0
  have e5 : q * ∑ i ∈ range H.card, (t + i).choose g ≤ H.card * d := by nlinarith
  calc H.card * J.card ≤ q * (H.card * ∑ i ∈ range K.card, (t + i).choose g) := by nlinarith
    _ ≤ K.card * (q * ∑ i ∈ range H.card, (t + i).choose g) := by nlinarith
    _ ≤ H.card * (K.card * d) := by nlinarith

open MvPolynomial in
/-- A square matrix whose row `z` holds distinct variables of its own, or zero, has degree at most one in each variable. -/
theorem degreeOf_det_le {F ι σ κ : Type} [Field F] [Fintype ι] [DecidableEq ι] (row : ι → σ) (hrow : Function.Injective row)
    (f : ι → κ) (p : ι → ι → Prop) (v : σ × κ) :
    degreeOf v (Matrix.det (Matrix.of fun z z' => if p z z' then (X (row z, f z') : MvPolynomial (σ × κ) F) else 0)) ≤ 1 := by
  rw [Matrix.det_apply']
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun π _ => (degreeOf_mul_le _ _ _).trans ?_)
  rw [← map_intCast (C : F →+* MvPolynomial (σ × κ) F), degreeOf_C, zero_add]
  refine (degreeOf_prod_le _ _ _).trans ?_
  calc _ ≤ ∑ z : ι, if row (π z) = v.1 then 1 else 0 := sum_le_sum fun z _ => by
        rw [Matrix.of_apply]
        by_cases hp : p (π z) z
        · rw [if_pos hp, degreeOf_X]
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (by rw [h1]) h2
          · exact zero_le_one
          · exact le_rfl
        · rw [if_neg hp, degreeOf_zero]; exact Nat.zero_le _
    _ ≤ 1 := by
        rw [← card_filter]
        exact card_le_one.2 fun z hz z' hz' =>
          π.injective (hrow ((mem_filter.1 hz).2.trans (mem_filter.1 hz').2.symm))

/-- One point makes the minors of all members of a small family nonzero. -/
theorem exists_point {F σ κ η : Type} [Field F] [Fintype F] [Finite σ] [Finite κ] [Fintype η] (ι : η → Type)
    [∀ H, Fintype (ι H)] [∀ H, DecidableEq (ι H)] (row : ∀ H, ι H → σ) (hrow : ∀ H, Function.Injective (row H))
    (f : ∀ H, ι H → κ) (hf : ∀ H, Function.Injective (f H)) (p : σ → κ → Prop) (hp : ∀ H z, p (row H z) (f H z))
    (hF : Fintype.card η < Fintype.card F) :
    ∃ u : σ × κ → F, ∀ H,
      (Matrix.of fun z z' : ι H => if p (row H z) (f H z') then u (row H z, f H z') else 0).det ≠ 0 := by
  let M := fun H => Matrix.of fun z z' : ι H =>
    if p (row H z) (f H z') then (MvPolynomial.X (row H z, f H z') : MvPolynomial (σ × κ) F) else 0
  have ev : ∀ H (u : σ × κ → F), MvPolynomial.eval u (M H).det =
      (Matrix.of fun z z' : ι H => if p (row H z) (f H z') then u (row H z, f H z') else 0).det := fun H u => by
    rw [RingHom.map_det]
    congr 1
    ext z z'
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  have hM : ∀ H, (M H).det ≠ 0 := fun H h => by
    have := ev H fun v => if ∃ z, row H z = v.1 ∧ f H z = v.2 then (1 : F) else 0
    rw [h, map_zero, show (Matrix.of fun z z' : ι H => if p (row H z) (f H z') then
      (if ∃ z'', row H z'' = row H z ∧ f H z'' = f H z' then (1 : F) else 0) else 0) = 1 from ?_, Matrix.det_one] at this
    · exact zero_ne_one this
    ext z z'
    rw [Matrix.of_apply, Matrix.one_apply]
    by_cases hz : z = z'
    · subst hz
      rw [if_pos (hp H z), if_pos ⟨z, rfl, rfl⟩, if_pos rfl]
    · have : ¬ ∃ z'', row H z'' = row H z ∧ f H z'' = f H z' := fun ⟨z'', h1, h2⟩ =>
        hz ((hrow H h1).symm.trans (hf H h2))
      rw [if_neg hz, if_neg this, ite_self]
  by_contra hn
  refine prod_ne_zero_iff.2 (fun H (_ : H ∈ univ) => hM H) (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _
    (fun _ => univ) (fun v => ?_) fun u _ => by_contra fun h => hn ⟨u, fun H => ?_⟩)
  · refine (MvPolynomial.degreeOf_prod_le _ _ _).trans_lt (lt_of_le_of_lt ?_ hF)
    refine (sum_le_card_nsmul _ _ 1 fun H _ => degreeOf_det_le _ (hrow H) (f H) _ v).trans ?_
    simp
  · rw [map_prod] at h
    rw [← ev]
    exact prod_ne_zero_iff.1 h H (mem_univ _)

/-- Public vectors for which each right side that vanishes inside a coalition is met with no change at the coalition. -/
theorem exists_vectors {F : Type} [Field F] [Fintype F] {q N g d t : ℕ} (hg : 1 ≤ g) (ht : t < N)
    (hd : q * N.choose g ≤ (N - t) * d + q * t.choose g) (hF : N.choose (N - t) < Fintype.card F) :
    ∃ A : Matrix (Eqn q N g) (Spot N d) F, (∀ z k, k.1 ∉ z.2.1 → A z k = 0) ∧
      ∀ C : Finset (Fin N), C.card = t → ∀ y : Eqn q N g → F, (∀ z, z.2.1 ⊆ C → y z = 0) →
        ∃ w, (∀ k : Spot N d, k.1 ∈ C → w k = 0) ∧ A.mulVec w = y := by
  have hH : ∀ H : ↥(powersetCard (N - t) (univ : Finset (Fin N))), H.1.card = N - t := fun H => (mem_powersetCard.1 H.2).2
  choose f hf hf' using fun H : ↥(powersetCard (N - t) (univ : Finset (Fin N))) =>
    hall (q := q) (d := d) (t := t) hg H.1 (by rw [hH]; omega) (by rw [card_compl, Fintype.card_fin, hH]; omega)
      (by rw [hH]; exact hd)
  obtain ⟨u, hu⟩ := exists_point (F := F) (fun H : ↥(powersetCard (N - t) (univ : Finset (Fin N))) =>
    {z : Eqn q N g // ¬ z.2.1 ⊆ H.1ᶜ}) (fun _ => Subtype.val) (fun _ => Subtype.val_injective) f hf
    (fun z k => k.1 ∈ z.2.1) (fun H z => (hf' H z).1) (by simpa using hF)
  refine ⟨fun z k => if k.1 ∈ z.2.1 then u (z, k) else 0, fun z k hk => if_neg hk, fun C hC y hy => ?_⟩
  let H : ↥(powersetCard (N - t) (univ : Finset (Fin N))) :=
    ⟨Cᶜ, mem_powersetCard.2 ⟨subset_univ _, by rw [card_compl, Fintype.card_fin, hC]⟩⟩
  obtain ⟨τ, hτ⟩ := (Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (hu H))))
    fun z => y z.1
  refine ⟨fun k => ∑ z, if f H z = k then τ z else 0, fun k hk => sum_eq_zero fun z _ => if_neg fun e => ?_, ?_⟩
  · exact mem_compl.1 (hf' H z).2 (e ▸ hk)
  funext z
  have : Matrix.mulVec (fun (z : Eqn q N g) (k : Spot N d) => if k.1 ∈ z.2.1 then u (z, k) else 0)
      (fun k => ∑ z, if f H z = k then τ z else 0) z = ∑ z', (if (f H z').1 ∈ z.2.1 then u (z, f H z') else 0) * τ z' := by
    simp only [Matrix.mulVec, dotProduct, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun z' _ => by simp
  rw [this]
  by_cases hz : z.2.1 ⊆ H.1ᶜ
  · rw [hy z (by simpa [H] using hz)]
    exact sum_eq_zero fun z' _ => by rw [if_neg fun h => mem_compl.1 (hz h) (hf' H z').2, zero_mul]
  · rw [← congrFun hτ ⟨z, hz⟩]
    refine sum_congr rfl fun z' _ => ?_
    beta_reduce
    rw [Matrix.of_apply]
    congr

/-- A dealer for these equations: uniform solutions, written as masks plus a function of the right side. -/
theorem exists_dealer {F : Type} [Field F] [Fintype F] {q N g d t : ℕ} (hg : 1 ≤ g) (ht : t < N)
    (hd : q * N.choose g ≤ (N - t) * d + q * t.choose g) (hF : N.choose (N - t) < Fintype.card F) :
    ∃ (A : Matrix (Eqn q N g) (Spot N d) F) (n : ℕ) (U : Matrix (Spot N d) (Fin n) F) (B : (Eqn q N g → F) → Spot N d → F),
      (∀ z k, k.1 ∉ z.2.1 → A z k = 0) ∧ (∀ r y, A.mulVec (U.mulVec r + B y) = y) ∧
      ∀ C : Finset (Fin N), C.card = t → ∀ y y' : Eqn q N g → F, (∀ z, z.2.1 ⊆ C → y z = y' z) →
        ∃ r, ∀ k : Spot N d, k.1 ∈ C → U.mulVec r k = B y k - B y' k := by
  obtain ⟨A, hA, hs⟩ := exists_vectors (F := F) hg ht hd hF
  have onto : LinearMap.range A.mulVecLin = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun F (Eqn q N g)).span_eq, Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    obtain ⟨i, hi⟩ : z.2.1.Nonempty := card_pos.1 (by rw [(mem_powersetCard.1 z.2.2).2]; omega)
    obtain ⟨C, hC, hc⟩ := exists_subset_card_eq (s := ({i} : Finset (Fin N))ᶜ) (n := t) (by
      rw [card_compl, Fintype.card_fin, card_singleton]; omega)
    obtain ⟨w, -, hw⟩ := hs C hc (Pi.basisFun F _ z) fun z' hz' => by
      rw [Pi.basisFun_apply, Pi.single_eq_of_ne]
      rintro rfl
      exact mem_compl.1 (hC (hz' hi)) (mem_singleton_self i)
    exact ⟨w, hw⟩
  obtain ⟨B, hB⟩ := A.mulVecLin.exists_rightInverse_of_surjective onto
  have hB' : ∀ y, A.mulVec (B y) = y := fun y => LinearMap.congr_fun hB y
  let e := Fintype.equivFin (Spot N d)
  let L := (LinearMap.id - B ∘ₗ A.mulVecLin) ∘ₗ LinearMap.funLeft F F e
  have hL : ∀ r, (LinearMap.toMatrix' L).mulVec r = r ∘ e - B (A.mulVec (r ∘ e)) := fun r => by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  refine ⟨A, _, LinearMap.toMatrix' L, B, hA, fun r y => ?_, fun C hC y y' hy => ?_⟩
  · rw [hL, Matrix.mulVec_add, Matrix.mulVec_sub, hB', hB', sub_self, zero_add]
  · obtain ⟨w, hw, hw'⟩ := hs C hC (y - y') fun z hz => sub_eq_zero.2 (hy z hz)
    refine ⟨(B (y - y') - w) ∘ e.symm, fun k hk => ?_⟩
    rw [hL, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Matrix.mulVec_sub, hB', hw', sub_self, map_zero,
      sub_zero, map_sub, Pi.sub_apply, Pi.sub_apply, hw k hk, sub_zero]

end LowerBounds.CoinStores

end
