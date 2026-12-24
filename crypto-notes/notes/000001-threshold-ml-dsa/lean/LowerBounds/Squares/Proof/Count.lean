import LowerBounds.Squares.Statement.Count

/-!
# Proof of the count

Fix the roots. Solving each masked entry for its mask shows that the solutions with those roots are the image of a
map given by polynomials. A polynomial that takes finitely many values on all of `K ^ Cell`, for an infinite field
`K`, is constant. So the roots fix the nonce, and each root has at most two square roots.
-/

noncomputable section

namespace LowerBounds.Squares

open MvPolynomial

variable {F Cell K : Type*} [Field F] [Field K] [Algebra F K]

/-- A map of cells whose every coordinate is a polynomial. -/
def IsPolyMap (f : (Cell → K) → (Cell → K)) : Prop :=
  ∃ Φ : Cell → MvPolynomial Cell K, ∀ t, f t = fun c => eval t (Φ c)

/-- The solutions of `L` whose roots agree with `ρ`. -/
def fiber (L : List (Shown F Cell)) (R : Set Cell) (ρ : Cell → K) : Set (Cell → K) :=
  {x | Solves L x ∧ ∀ a ∈ R, x a = ρ a}

lemma IsPolyMap.aeval_comp {f : (Cell → K) → (Cell → K)} (hf : IsPolyMap f) (q : MvPolynomial Cell F) :
    ∃ P : MvPolynomial Cell K, ∀ t, aeval (f t) q = eval t P := by
  obtain ⟨Φ, hΦ⟩ := hf
  refine ⟨bind₁ Φ (map (algebraMap F K) q), fun t => ?_⟩
  rw [hΦ t]
  change _ = eval₂Hom (RingHom.id K) t (bind₁ Φ (map (algebraMap F K) q))
  rw [eval₂Hom_bind₁]
  change _ = eval (fun i => eval t (Φ i)) (map (algebraMap F K) q)
  rw [eval_map, aeval_def]

lemma aeval_update_of_not_mem_vars [DecidableEq Cell] (x : Cell → K) (u : Cell) (w : K)
    (p : MvPolynomial Cell F) (h : u ∉ p.vars) : aeval (Function.update x u w) p = aeval x p := by
  simp only [aeval_eq_eval₂Hom]
  apply eval₂Hom_congr' rfl _ rfl
  intro i hi _
  rw [Function.update_of_ne]
  rintro rfl
  exact h hi

lemma solves_cons {e : Shown F Cell} {L : List (Shown F Cell)} {x : Cell → K} :
    Solves (e :: L) x ↔ aeval x e.poly = algebraMap F K e.value ∧ Solves L x := by
  simp [Solves]

lemma solves_update [DecidableEq Cell] {L : List (Shown F Cell)} {u : Cell} (hu : ∀ e ∈ L, u ∉ e.poly.vars)
    (x : Cell → K) (w : K) : Solves L (Function.update x u w) ↔ Solves L x := by
  unfold Solves
  constructor
  · intro h e he
    rw [← aeval_update_of_not_mem_vars x u w _ (hu e he)]
    exact h e he
  · intro h e he
    rw [aeval_update_of_not_mem_vars x u w _ (hu e he)]
    exact h e he

/-- The solutions with given roots are empty, or the image of a polynomial map. -/
lemma fiber_poly [DecidableEq Cell] {R : Set Cell} {L : List (Shown F Cell)} (hL : Triangular K R L)
    (ρ : Cell → K) : fiber L R ρ = ∅ ∨ ∃ f : (Cell → K) → (Cell → K), IsPolyMap f ∧ fiber L R ρ = Set.range f := by
  classical
  induction hL with
  | nil =>
    right
    refine ⟨fun t c => if c ∈ R then ρ c else t c,
      ⟨fun c => if c ∈ R then MvPolynomial.C (ρ c) else X c, fun t => ?_⟩, ?_⟩
    · funext c
      by_cases hc : c ∈ R <;> simp [hc]
    · ext x
      simp only [fiber, Solves, List.not_mem_nil, false_imp_iff, implies_true, true_and, Set.mem_ofPred_eq,
        Set.mem_range]
      constructor
      · intro h
        exact ⟨x, funext fun c => by split_ifs with hc; exacts [(h c hc).symm, rfl]⟩
      · rintro ⟨t, rfl⟩ a ha
        simp [ha]
  | @square L a v hL ha ih =>
    by_cases hv : ρ a ^ 2 = algebraMap F K v
    · have : fiber (⟨X a ^ 2, v⟩ :: L) R ρ = fiber L R ρ := by
        ext x
        simp only [fiber, solves_cons, Set.mem_ofPred_eq, map_pow, aeval_X]
        constructor
        · rintro ⟨⟨-, h1⟩, h2⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨by rw [h2 a ha]; exact hv, h1⟩, h2⟩
      rw [this]
      exact ih
    · left
      ext x
      simp only [fiber, solves_cons, Set.mem_ofPred_eq, map_pow, aeval_X, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h0, -⟩, h2⟩
      exact hv (by rw [← h2 a ha]; exact h0)
  | @masked L u c g v hL hc huR hug huL ih =>
    rcases ih with h | ⟨f, hf, hfr⟩
    · left
      apply Set.eq_empty_of_subset_empty
      intro x hx
      rw [← h]
      exact ⟨(solves_cons.mp hx.1).2, hx.2⟩
    · right
      let Ψ : (Cell → K) → (Cell → K) := fun x =>
        Function.update x u ((algebraMap F K v - aeval x g) / algebraMap F K c)
      have hcK : algebraMap F K c ≠ 0 := (map_ne_zero _).mpr hc
      have key : ∀ x, aeval (Ψ x) (MvPolynomial.C c * X u + g) = algebraMap F K v := by
        intro x
        simp only [Ψ, map_add, map_mul, aeval_C, aeval_X, Function.update_self,
          aeval_update_of_not_mem_vars _ _ _ _ hug]
        field_simp
        ring
      refine ⟨Ψ ∘ f, ?_, ?_⟩
      · obtain ⟨Φ, hΦ⟩ := hf
        obtain ⟨G, hG⟩ := IsPolyMap.aeval_comp (f := f) ⟨Φ, hΦ⟩ g
        refine ⟨fun c' => if c' = u then
            (MvPolynomial.C (algebraMap F K v) - G) * MvPolynomial.C (algebraMap F K c)⁻¹ else Φ c', fun t => ?_⟩
        funext c'
        simp only [Function.comp_apply, Ψ]
        by_cases hc' : c' = u
        · subst hc'
          simp [hG t, div_eq_mul_inv]
        · simp [hc', hΦ t]
      · ext x
        constructor
        · rintro ⟨hs, hr⟩
          have hx : x ∈ fiber L R ρ := ⟨(solves_cons.mp hs).2, hr⟩
          rw [hfr] at hx
          obtain ⟨t, rfl⟩ := hx
          refine ⟨t, ?_⟩
          simp only [Function.comp_apply, Ψ]
          funext c'
          by_cases hc' : c' = u
          · subst hc'
            rw [Function.update_self]
            have h0 := (solves_cons.mp hs).1
            simp only [map_add, map_mul, aeval_C, aeval_X] at h0
            rw [div_eq_iff hcK]
            linear_combination -h0
          · rw [Function.update_of_ne hc']
        · rintro ⟨t, rfl⟩
          have hft : f t ∈ fiber L R ρ := hfr ▸ Set.mem_range_self t
          refine ⟨solves_cons.mpr ⟨key _, (solves_update huL _ _).mpr hft.1⟩, fun a ha => ?_⟩
          simp only [Function.comp_apply, Ψ]
          rw [Function.update_of_ne (by rintro rfl; exact huR ha)]
          exact hft.2 a ha
  | @fixed L e hL he ih =>
    rcases ih with h | ⟨f, hf, hfr⟩
    · left
      apply Set.eq_empty_of_subset_empty
      intro x hx
      rw [← h]
      exact ⟨(solves_cons.mp hx.1).2, hx.2⟩
    · have h0 : f (fun _ => 0) ∈ fiber L R ρ := hfr ▸ Set.mem_range_self _
      by_cases hv : aeval (f (fun _ => 0)) e.poly = algebraMap F K e.value
      · right
        refine ⟨f, hf, ?_⟩
        rw [← hfr]
        ext x
        constructor
        · rintro ⟨hs, hr⟩
          exact ⟨(solves_cons.mp hs).2, hr⟩
        · rintro ⟨hs, hr⟩
          refine ⟨solves_cons.mpr ⟨?_, hs⟩, hr⟩
          rw [he x _ hs h0.1 (fun a ha => by rw [hr a ha, h0.2 a ha])]
          exact hv
      · left
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hs, hr⟩
        obtain ⟨h1, h2⟩ := solves_cons.mp hs
        apply hv
        rw [← he x _ h2 h0.1 (fun a ha => by rw [hr a ha, h0.2 a ha])]
        exact h1

/-- A polynomial that takes finitely many values over an infinite field is constant. -/
lemma const_of_finite_range [Infinite K] (P : MvPolynomial Cell K)
    (h : (Set.range fun t => eval t P).Finite) : ∃ k, ∀ t, eval t P = k := by
  classical
  have hQ : ∏ s ∈ h.toFinset, (P - MvPolynomial.C s) = 0 := by
    apply MvPolynomial.funext
    intro t
    rw [map_prod, map_zero]
    exact Finset.prod_eq_zero (i := eval t P) (by simp) (by simp)
  obtain ⟨s, -, hs⟩ := Finset.prod_eq_zero_iff.mp hQ
  exact ⟨s, fun t => by rw [sub_eq_zero.mp hs, eval_C]⟩

/-- The roots fix the nonce. -/
lemma nonce_fixed_by_roots [Infinite K] [DecidableEq Cell] {R : Set Cell} {L : List (Shown F Cell)}
    (hL : Triangular K R L) {n : ℕ} (y : Fin n → MvPolynomial Cell F)
    (hfin : {p : Fin n → K | ∃ x : Cell → K, Solves L x ∧ p = nonceAt y x}.Finite)
    {x x' : Cell → K} (hx : Solves L x) (hx' : Solves L x') (hr : ∀ a ∈ R, x a = x' a) :
    nonceAt y x = nonceAt y x' := by
  rcases fiber_poly hL x with h | ⟨f, hf, hfr⟩
  · exact absurd (show x ∈ fiber L R x from ⟨hx, fun _ _ => rfl⟩) (by rw [h]; exact id)
  have mx : x ∈ Set.range f := hfr ▸ (show x ∈ fiber L R x from ⟨hx, fun _ _ => rfl⟩)
  have mx' : x' ∈ Set.range f := hfr ▸ (show x' ∈ fiber L R x from ⟨hx', fun a ha => (hr a ha).symm⟩)
  obtain ⟨t, rfl⟩ := mx
  obtain ⟨t', rfl⟩ := mx'
  funext i
  obtain ⟨P, hP⟩ := hf.aeval_comp (y i)
  have hfinP : (Set.range fun s => eval s P).Finite := by
    apply (hfin.image fun p => p i).subset
    rintro _ ⟨s, rfl⟩
    have hs : f s ∈ fiber L R (f t) := hfr ▸ Set.mem_range_self s
    exact ⟨nonceAt y (f s), ⟨f s, hs.1, rfl⟩, by simp [nonceAt, hP s]⟩
  obtain ⟨k, hk⟩ := const_of_finite_range P hfinP
  simp only [nonceAt, hP, hk]

theorem count_K [Infinite K] (R : Finset Cell) (L : List (Shown F Cell)) (n : ℕ)
    (y : Fin n → MvPolynomial Cell F) (hL : Triangular K (R : Set Cell) L)
    (hsq : ∀ a ∈ R, ∃ v : F, (⟨X a ^ 2, v⟩ : Shown F Cell) ∈ L)
    (hfin : {p : Fin n → K | ∃ x : Cell → K, Solves L x ∧ p = nonceAt y x}.Finite) :
    {p : Fin n → K | ∃ x : Cell → K, Solves L x ∧ p = nonceAt y x}.ncard ≤ 2 ^ R.card := by
  classical
  choose v hv using hsq
  let S : R → Finset K := fun a =>
    (Polynomial.X ^ 2 - Polynomial.C (algebraMap F K (v a.1 a.2))).roots.toFinset
  have hS : ∀ a, (S a).card ≤ 2 := by
    intro a
    refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
    rw [Polynomial.natDegree_X_pow_sub_C]
  have hroot : ∀ x : Cell → K, Solves L x → ∀ a : R, x a ∈ S a := by
    intro x hx a
    have h := hx _ (hv a.1 a.2)
    simp only [map_pow, aeval_X] at h
    simp only [S, Multiset.mem_toFinset]
    rw [Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (by norm_num) _)]
    simp [h]
  let g : (R → K) → (Fin n → K) := fun r =>
    if h : ∃ x : Cell → K, Solves L x ∧ ∀ a : R, x a = r a then nonceAt y h.choose else 0
  have hsub : {p : Fin n → K | ∃ x : Cell → K, Solves L x ∧ p = nonceAt y x} ⊆
      g '' (Fintype.piFinset S : Set (R → K)) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun a => x a, by simpa [Fintype.mem_piFinset] using hroot x hx, ?_⟩
    have hex : ∃ x' : Cell → K, Solves L x' ∧ ∀ a : R, x' a = x a := ⟨x, hx, fun _ => rfl⟩
    simp only [g, dif_pos hex]
    exact nonce_fixed_by_roots hL y hfin hex.choose_spec.1 hx (fun a ha => hex.choose_spec.2 ⟨a, ha⟩)
  calc _ ≤ (g '' (Fintype.piFinset S : Set (R → K))).ncard :=
        Set.ncard_le_ncard hsub ((Finset.finite_toSet _).image _)
    _ ≤ (Fintype.piFinset S : Set (R → K)).ncard := Set.ncard_image_le (Finset.finite_toSet _)
    _ = ∏ a, (S a).card := by rw [Set.ncard_coe_finset, Fintype.card_piFinset]
    _ ≤ 2 ^ R.card := by
        calc _ ≤ ∏ _a : R, 2 := Finset.prod_le_prod' fun a _ => hS a
          _ = 2 ^ R.card := by simp

theorem count_F [Infinite K] (R : Finset Cell) (L : List (Shown F Cell)) (n : ℕ)
    (y : Fin n → MvPolynomial Cell F) (hL : Triangular K (R : Set Cell) L)
    (hsq : ∀ a ∈ R, ∃ v : F, (⟨X a ^ 2, v⟩ : Shown F Cell) ∈ L)
    (hfin : {p : Fin n → K | ∃ x : Cell → K, Solves L x ∧ p = nonceAt y x}.Finite) :
    {p : Fin n → F | ∃ x : Cell → F, Solves L x ∧ p = nonceAt y x}.ncard ≤ 2 ^ R.card := by
  refine le_trans ?_ (count_K R L n y hL hsq hfin)
  refine Set.ncard_le_ncard_of_injOn (fun p => algebraMap F K ∘ p) ?_ ?_ hfin
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨algebraMap F K ∘ x, fun e he => ?_, ?_⟩
    · rw [aeval_algebraMap_apply, hx e he]
      rfl
    · funext i
      simp [nonceAt, aeval_algebraMap_apply]
  · intro p _ p' _ h
    funext i
    exact (algebraMap F K).injective (congrFun h i)

theorem finite_F (L : List (Shown F Cell)) (n : ℕ) (y : Fin n → MvPolynomial Cell F)
    (hfin : (nonces K L y).Finite) : (nonces F L y).Finite := by
  refine Set.Finite.of_injOn (f := fun p => algebraMap F K ∘ p) ?_ ?_ hfin
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨algebraMap F K ∘ x, fun e he => ?_, ?_⟩
    · rw [aeval_algebraMap_apply, hx e he]
      rfl
    · funext i
      simp [nonceAt, aeval_algebraMap_apply]
  · intro p _ p' _ h
    funext i
    exact (algebraMap F K).injective (congrFun h i)

theorem count_holds : CountClaim := fun _ _ _ _ _ _ _ R L n y hL hsq hfin =>
  ⟨count_K R L n y hL hsq hfin, finite_F L n y hfin, count_F R L n y hL hsq hfin⟩

end LowerBounds.Squares

end
