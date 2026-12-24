import LowerBounds.Certificates.Proof.Curve
/-! # Signed shares: proofs -/
noncomputable section
namespace LowerBounds.Certificates
open Classical Common Finset Function Polynomial
open scoped ENNReal

variable {F V ι : Type} [Field F] [AddCommGroup V] [Module F V]

theorem sharesConvict : SharesConvict := by
  intro F V ι _ _ _ _ x hx f p C y hC hy
  refine ⟨fun j ⟨S, g, hS, hg, hj⟩ => ?_, fun hN j hj => ⟨Cᶜ, p, ?_, fun i hi => hy i (mem_compl.1 hi), hj⟩⟩
  · have : g = p := by
      refine Curve.ext_points g p ((S \ C).image x) ?_ fun a ha => ?_
      · rw [card_image_of_injective _ hx]
        have := le_card_sdiff C S
        omega
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
        rw [← hg i (mem_sdiff.1 hi).1, hy i (mem_sdiff.1 hi).2]
    rwa [this] at hj
  · rw [card_compl]; omega

/-- The two worlds: `A` adds the values of `g` under `p`, or `B` takes them off under `p + g`. -/
theorem split [Nontrivial V] [Fintype ι] (x : ι → F) (hx : Injective x) (f : ℕ) (A : Finset ι)
    (hN : Fintype.card ι ≤ A.card + 2 * f) :
    ∃ (B : Finset ι) (g : Curve V f), B.card ≤ f ∧ Disjoint A B ∧ (∀ i ∈ A, g.val (x i) ≠ 0) ∧
      ∀ i, i ∉ A → i ∉ B → g.val (x i) = 0 := by
  obtain ⟨Z, hZ, hc⟩ := exists_subset_card_eq (s := Aᶜ) (n := min f Aᶜ.card) (min_le_right _ _)
  obtain ⟨g, hg, hz⟩ := exists_vanishing (d := f) (Z.image x) (by rw [card_image_of_injective _ hx, hc]; exact min_le_left _ _)
  obtain ⟨δ, hδ⟩ := exists_ne (0 : V)
  refine ⟨Aᶜ \ Z, Curve.ofPoly f g δ, ?_, ?_, fun i hi => ?_, fun i hi hi' => ?_⟩
  · rw [card_sdiff_of_subset hZ, hc, card_compl]; omega
  · exact disjoint_left.2 fun i hi hi' => mem_compl.1 (mem_sdiff.1 hi').1 hi
  · rw [Curve.val_ofPoly g hg]
    refine smul_ne_zero (fun h => ?_) hδ
    obtain ⟨k, hk, e⟩ := mem_image.1 ((hz _).1 h)
    exact mem_compl.1 (hZ hk) (hx e ▸ hi)
  · have : i ∈ Z := by
      by_contra h
      exact hi' (mem_sdiff.2 ⟨mem_compl.2 hi, h⟩)
    rw [Curve.val_ofPoly g hg, (hz _).2 (mem_image_of_mem x this), zero_smul]

theorem verdict_shift [Fintype V] (x : ι → F) (f : ℕ) (judge : (ι → V) → PMF (Option ι)) (g : Curve V f)
    (shift : ι → V) : verdict x f judge shift = verdict x f judge fun i => shift i - g.val (x i) := by
  unfold verdict
  conv_rhs => rw [← unif_map_add g]
  change _ = (PMF.map _ _).bind _
  rw [PMF.bind_map]
  refine congrArg _ (funext fun p => congrArg judge (funext fun i => ?_))
  simp only [Curve.val_add]
  abel

theorem shift_unnamed [Fintype V] [Nontrivial V] [Fintype ι] (x : ι → F) (hx : Injective x) (f : ℕ) (A : Finset ι)
    (hA : A.card ≤ f) (hN : Fintype.card ι ≤ A.card + 2 * f) : ∃ lie : ι → V, (∀ i, lie i ≠ 0 ↔ i ∈ A) ∧
      ∀ (judge : (ι → V) → PMF (Option ι)) (ε : ℝ),
        (∀ (C : Finset ι) (shift : ι → V), C.card ≤ f → (∀ i ∉ C, shift i = 0) →
          chance (verdict x f judge shift) (fun v => ∃ j ∉ C, v = some j) ≤ ε) →
        chance (verdict x f judge lie) (fun v => v ≠ none) ≤ 2 * ε := by
  obtain ⟨B, g, hB, hAB, hg, hg'⟩ := split (V := V) x hx f A hN
  refine ⟨fun i => if i ∈ A then g.val (x i) else 0, fun i => ?_, fun judge ε h => ?_⟩
  · by_cases hi : i ∈ A <;> simp [hi, hg]
  · refine two_worlds _ (E₁ := fun v => ∃ j ∉ A, v = some j) (E₂ := fun v => ∃ j ∉ B, v = some j) (fun v hv => ?_)
      (h A _ hA fun i hi => if_neg hi) ?_
    · obtain ⟨j, rfl⟩ := Option.ne_none_iff_exists'.1 hv
      by_cases hj : j ∈ A
      · exact .inr ⟨j, disjoint_left.1 hAB hj, rfl⟩
      · exact .inl ⟨j, hj, rfl⟩
    · rw [verdict_shift x f judge g]
      refine h B _ hB fun i hi => ?_
      by_cases hi' : i ∈ A <;> simp [hi', hg' i, hi]

theorem sharesNameNoOne : SharesNameNoOne := by
  intro F V ι _ _ _ _ _ _ x hx hx0 f A hne hA hN hT
  by_cases hc : f ≤ Aᶜ.card
  · obtain ⟨lie, h1, h2⟩ := shift_unnamed (V := V) x hx f A hA hN
    refine ⟨lie, h1, fun p p' h0 => ?_, h2⟩
    by_contra c
    push Not at c
    have : p' = p := by
      refine Curve.ext_points (F := F) _ _ (insert 0 (Aᶜ.image x)) ?_ fun a ha => ?_
      · rw [card_insert_of_notMem (by simp [hx0]), card_image_of_injective _ hx]; omega
      · rcases mem_insert.1 ha with rfl | ha
        · rw [Curve.val_zero, Curve.val_zero, h0]
        · obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
          have : lie b = 0 := by_contra fun n => mem_compl.1 hb ((h1 b).1 n)
          rw [← c b, this, add_zero]
    obtain ⟨a, ha⟩ := hne
    exact (h1 a).2 ha (by simpa [this] using c a)
  · obtain ⟨g, hg, hz⟩ := exists_vanishing (d := f) (Aᶜ.image x) (by rw [card_image_of_injective _ hx]; omega)
    obtain ⟨δ, hδ⟩ := exists_ne (0 : V)
    refine ⟨fun i => (Curve.ofPoly f g δ).val (x i), fun i => ?_, fun p p' h0 => ?_, fun judge ε h => ?_⟩
    · beta_reduce
      rw [Curve.val_ofPoly g hg, smul_ne_zero_iff, ne_eq, hz]
      simp [hδ, hx.eq_iff]
    · by_contra c
      push Not at c
      have : p + Curve.ofPoly f g δ = p' := by
        refine Curve.ext_points (F := F) _ _ (univ.image x) (by rw [card_image_of_injective _ hx, card_univ]; exact hT)
          fun a ha => ?_
        obtain ⟨b, -, rfl⟩ := mem_image.1 ha
        rw [Curve.val_add]; exact c b
      have e : g.coeff 0 • δ = 0 := by simpa [← this, Curve.ofPoly] using h0
      rw [coeff_zero_eq_eval_zero, smul_eq_zero, hz] at e
      simp [hδ, hx0] at e
    · rw [verdict_shift x f judge (Curve.ofPoly f g δ)]
      have h0 := h ∅ (fun i => (Curve.ofPoly f g δ).val (x i) - (Curve.ofPoly f g δ).val (x i)) (by simp) (by simp)
      have hs : (fun v : Option ι => v ≠ none) = fun v => ∃ j ∉ (∅ : Finset ι), v = some j := by
        funext v; cases v <;> simp
      rw [hs]
      exact h0.trans (by linarith [h0.trans' ENNReal.toReal_nonneg])

theorem exactThreshold : ExactThreshold := by
  intro F V ι _ _ _ _ _ _ x hx f
  constructor
  · rintro ⟨names, hs, hc⟩
    by_contra hN
    have hpos : 0 < Fintype.card ι := Fintype.card_pos
    obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := max 1 (Fintype.card ι - 2 * f))
      (by rw [card_univ]; omega)
    obtain ⟨B, g, hB, hAB, hg, hg'⟩ := split (V := V) x hx f A (by omega)
    obtain ⟨a, ha⟩ : A.Nonempty := card_pos.1 (by omega)
    let y : ι → V := fun i => if i ∈ A then g.val (x i) else 0
    have z : ∀ a : F, (0 : Curve V f).val a = 0 := fun a => by simp [Curve.val]
    have h1 : TrueOutside x (0 : Curve V f) A y := fun i hi => by simp [y, hi, z]
    have h2 : TrueOutside x g B y := fun i hi => by by_cases hi' : i ∈ A <;> simp [y, hi', hg' i, hi]
    obtain ⟨j, hj⟩ := hc 0 A y (by omega) h1 ⟨a, by simpa [y, ha, z] using hg a ha⟩
    exact disjoint_left.1 hAB (hs 0 A y (by omega) h1 j hj) (hs g B y hB h2 j hj)
  · intro hN
    refine ⟨Convicts x f, fun p C y hC hy j hj => ?_, fun p C y hC hy ⟨i, hi⟩ => ⟨i, ?_⟩⟩
    · by_contra h
      exact (sharesConvict F V ι x hx f p C y hC hy).1 j hj (hy j h)
    · exact (sharesConvict F V ι x hx f p C y hC hy).2 (by omega) i hi

end LowerBounds.Certificates
