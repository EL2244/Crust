import LowerBounds.Reductions.Statement.Lock
/-! # The bound on one line

One square matrix of polynomials in `t` is built from columns of `M` and unit vectors, with a determinant `f ≠ 0` of degree
at most `D |I|`. Its first columns come from the kernel of `Θ`. Where the lock hides much, `M(t)` loses rank. Where it hides
little, `M(t)` loses rank on the kernel of `Θ`. In both cases `f` has a root of high multiplicity. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace LowerBounds.Reductions
open Polynomial Matrix Module Finset Submodule Classical
variable {F : Type} [Field F] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem map_C_eval {A B : Type} (V : Matrix A B F) (t : F) : (V.map C).map (eval t) = V := by
  ext; simp

theorem map_eval_mul {A B C' : Type} [Fintype B] (V : Matrix A B F[X]) (W : Matrix B C' F[X]) (t : F) :
    (V * W).map (eval t) = V.map (eval t) * W.map (eval t) := Matrix.map_mul (f := evalRingHom t)

/-- A drop of rank at `t` is a root of the determinant of at least that multiplicity. -/
theorem pow_dvd_det (S : Matrix I I F[X]) (t : F) :
    (X - C t) ^ (Fintype.card I - (S.map (eval t)).rank) ∣ S.det := by
  obtain ⟨V, U, e, hV, hU, h⟩ := exists_rank_normal_form (S.map (eval t))
  set T : Matrix I I F[X] := V.map C * S * U.map C with hTd
  have hT : T.map (eval t) = (fromBlocks 1 0 0 0).submatrix e e := by
    rw [← h, hTd, map_eval_mul, map_eval_mul, map_C_eval, map_C_eval]
  let w : I → F[X] := fun i => if (e i).isRight then X - C t else 1
  let T' : Matrix I I F[X] := fun i j => if (e i).isRight then T i j /ₘ (X - C t) else T i j
  have hTT : T = of fun i j => w i * T' i j := by
    ext1 i j
    simp only [of_apply, w, T']
    split_ifs with hi
    · refine (mul_divByMonic_eq_iff_isRoot.2 ?_).symm
      have := congrFun (congrFun hT i) j
      obtain ⟨a, ha⟩ := Sum.isRight_iff.1 hi
      simp only [map_apply, submatrix_apply, ha] at this
      rw [IsRoot, this]; cases e j <;> simp
    · simp
  have hw : ∏ i, w i = (X - C t) ^ (Fintype.card I - (S.map (eval t)).rank) := by
    rw [← e.symm.prod_comp w, Fintype.prod_sum_type]; simp [w]
  have hd : T.det = C (V.det * U.det) * S.det := by
    rw [hTd, det_mul, det_mul, map_mul, RingHom.map_det C V, RingHom.map_det C U]
    simp only [RingHom.mapMatrix_apply]; ring
  have hu : IsUnit (C (V.det * U.det) : F[X]) :=
    isUnit_C.2 (((isUnit_iff_isUnit_det _).1 hV).mul ((isUnit_iff_isUnit_det _).1 hU))
  rw [← hu.dvd_mul_left, ← hd, hTT, det_mul_column, hw]
  exact dvd_mul_right _ _

theorem natDegree_det_le (S : Matrix I I F[X]) (D : ℕ) (h : ∀ i j, (S i j).natDegree ≤ D) :
    S.det.natDegree ≤ D * Fintype.card I := by
  rw [det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact (sum_le_sum fun i _ => h _ i).trans (by simp [mul_comm])

theorem sum_rootMultiplicity_le (f : F[X]) (T : Finset F) : ∑ t ∈ T, rootMultiplicity t f ≤ f.natDegree := by
  refine le_trans ?_ (card_roots' f)
  simp only [← count_roots]
  rw [← Multiset.toFinset_sum_count_eq f.roots]
  calc ∑ t ∈ T, f.roots.count t = ∑ t ∈ T ∩ f.roots.toFinset, f.roots.count t := by
        refine (sum_subset inter_subset_left fun x hx hx' => Multiset.count_eq_zero.2 fun h => hx' ?_).symm
        exact mem_inter.2 ⟨hx, Multiset.mem_toFinset.2 h⟩
    _ ≤ _ := sum_le_sum_of_subset inter_subset_right

/-- Vectors of polynomials, read over the field of fractions. -/
def lift (p : I → F[X]) : I → FractionRing F[X] := fun i => algebraMap F[X] _ (p i)

/-- Columns that are independent at one point are independent over the field of fractions. -/
theorem lift_independent {A : Type} [Fintype A] (p : A → I → F[X]) (t : F)
    (h : LinearIndependent F fun a i => eval t (p a i)) : LinearIndependent (FractionRing F[X]) fun a => lift (p a) := by
  let P : Matrix I A F[X] := of fun i a => p a i
  have hi : Function.Injective (P.map (eval t)).mulVec := mulVec_injective_iff.2 h
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (P.map (eval t)).mulVecLin (LinearMap.ker_eq_bot.2 hi)
  have h1 : LinearMap.toMatrix' g * P.map (eval t) = 1 := by
    have := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, ← toLin'_apply', LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
  have h2 : ((LinearMap.toMatrix' g).map C * P).det ≠ 0 := fun h0 => by
    have := RingHom.map_det (evalRingHom t) ((LinearMap.toMatrix' g).map C * P)
    rw [h0, map_zero, RingHom.mapMatrix_apply, coe_evalRingHom, map_eval_mul, map_C_eval, h1, det_one] at this
    exact zero_ne_one this
  let φ := algebraMap F[X] (FractionRing F[X])
  have h3 : IsUnit (((LinearMap.toMatrix' g).map C).map φ * P.map φ) := by
    rw [← Matrix.map_mul, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff φ (IsFractionRing.injective _ _)).2 h2
  have h4 : Function.Injective (P.map φ).mulVec := fun x y e =>
    mulVec_injective_iff_isUnit.2 h3 (by rw [← mulVec_mulVec, ← mulVec_mulVec, e])
  exact mulVec_injective_iff.1 h4

variable (N : Matrix I J F[X])
/-- The columns on offer: `N v` for a constant vector `v`, or a unit vector. -/
def column : (J → F) ⊕ I → I → F[X]
  | .inl v => N.mulVec fun j => C (v j)
  | .inr i => Pi.single i 1

theorem eval_column (v : J → F) (t : F) : (fun i => eval t (column N (.inl v) i)) = (N.map (eval t)).mulVec v := by
  funext i; simp [column, mulVec, dotProduct, eval_finsetSum]

/-- The rank at a point, on a subspace, is at most the size of a set of columns that spans over the field of fractions. -/
theorem point_le (W : Submodule F (J → F)) (b : Finset ((J → F) ⊕ I)) (t : F)
    (hb : ∀ v ∈ W, lift (column N (.inl v)) ∈ span (FractionRing F[X]) ((fun x => lift (column N x)) '' b)) :
    finrank F (W.map (N.map (eval t)).mulVecLin) ≤ #b := by
  let β := finBasis F (W.map (N.map (eval t)).mulVecLin)
  choose v hv hv' using fun a => (β a).2
  have h1 : LinearIndependent F fun a i => eval t (column N (.inl (v a)) i) := by
    have := β.linearIndependent.map' _ (ker_subtype _)
    have e : (fun a i => eval t (column N (.inl (v a)) i)) = (W.map (N.map (eval t)).mulVecLin).subtype ∘ β :=
      funext fun a => by rw [eval_column]; exact hv' a
    rw [e]; exact this
  have h2 := lift_independent _ t h1
  have h3 := finrank_span_eq_card h2
  rw [Fintype.card_fin] at h3
  rw [← h3]
  refine (Submodule.finrank_mono (span_le.2 ?_ : _ ≤ span _ ((fun x => lift (column N x)) '' b))).trans ?_
  · rintro _ ⟨a, rfl⟩; exact hb _ (hv a)
  · rw [← coe_image]; exact (finrank_span_finset_le_card _).trans card_image_le

theorem exists_poly (W : Submodule F (J → F)) (D : ℕ) (hD : ∀ i j, (N i j).natDegree ≤ D) :
    ∃ (f : F[X]) (r r₀ : ℕ), f ≠ 0 ∧ f.natDegree ≤ D * Fintype.card I ∧ ∀ t,
      let M := (N.map (eval t)).mulVecLin
      finrank F ((⊤ : Submodule F _).map M) ≤ r ∧ finrank F (W.map M) ≤ r₀ ∧
        r ≤ finrank F ((⊤ : Submodule F _).map M) + rootMultiplicity t f ∧
        r₀ ≤ finrank F (W.map M) + rootMultiplicity t f := by
  let u : (J → F) ⊕ I → I → FractionRing F[X] := fun x => lift (column N x)
  obtain ⟨b₀, s₀, -, p₀, i₀⟩ := exists_linearIndepOn_extension (K := FractionRing F[X]) (v := u)
    (linearIndepOn_empty _ _) (Set.empty_subset (Sum.inl '' (W : Set (J → F))))
  obtain ⟨b₁, s₁, t₁, p₁, i₁⟩ := exists_linearIndepOn_extension i₀ (t := Sum.inl '' Set.univ)
    (s₀.trans (Set.image_mono (Set.subset_univ _)))
  obtain ⟨b₂, -, t₂, p₂, i₂⟩ := exists_linearIndepOn_extension i₁ (Set.subset_univ _)
  have f₂ : b₂.Finite := LinearIndependent.finite i₂
  lift b₂ to Finset ((J → F) ⊕ I) using f₂
  lift b₁ to Finset ((J → F) ⊕ I) using b₂.finite_toSet.subset t₂
  lift b₀ to Finset ((J → F) ⊕ I) using b₁.finite_toSet.subset t₁
  have hc : Fintype.card b₂ = Fintype.card I := by
    have top : span (FractionRing F[X]) (Set.range fun x : b₂ => u x) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun (FractionRing F[X]) I).span_eq, span_le]
      rintro _ ⟨i, rfl⟩
      have : u (.inr i) = Pi.basisFun _ I i := by
        funext j; simp [u, lift, column, Pi.single_apply]
      rw [← this]
      exact span_mono (Set.image_eq_range u _).subset (p₂ ⟨_, trivial, rfl⟩)
    rw [← finrank_span_eq_card (show LinearIndependent _ (fun x : b₂ => u x) from i₂), top]; simp
  let e : I ≃ b₂ := Fintype.equivOfCardEq hc.symm
  let S : Matrix I I F[X] := of fun i j => column N (e j) i
  have hS : S.det ≠ 0 := fun h0 => by
    let φ := algebraMap F[X] (FractionRing F[X])
    have : IsUnit (S.map φ) := mulVec_injective_iff_isUnit.1 (mulVec_injective_iff.2
      ((show LinearIndependent _ (fun x : b₂ => u x) from i₂).comp e e.injective))
    rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero] at this
    exact not_isUnit_zero this
  have drop : ∀ (t : F) (U : Submodule F (J → F)) (b : Finset ((J → F) ⊕ I)), b ⊆ b₂ →
      (b : Set ((J → F) ⊕ I)) ⊆ Sum.inl '' (U : Set (J → F)) →
      #b ≤ finrank F (U.map (N.map (eval t)).mulVecLin) + rootMultiplicity t S.det := fun t U b h h' => by
    have m := (le_rootMultiplicity_iff hS).2 (pow_dvd_det S t)
    have r : (S.map (eval t)).rank ≤ finrank F (U.map (N.map (eval t)).mulVecLin) + #(b₂ \ b) := by
      rw [rank_eq_finrank_span_cols]
      refine (Submodule.finrank_mono (span_le.2 ?_ : _ ≤ U.map (N.map (eval t)).mulVecLin ⊔
        span F ((b₂ \ b).image fun x i => eval t (column N x i)))).trans ((finrank_add_le_finrank_add_finrank _ _).trans
        (Nat.add_le_add_left ((finrank_span_finset_le_card _).trans card_image_le) _))
      rintro _ ⟨j, rfl⟩
      by_cases hj : (e j : (J → F) ⊕ I) ∈ b
      · obtain ⟨v, hv, hv'⟩ := h' hj
        refine mem_sup_left ⟨v, hv, ?_⟩
        rw [mulVecLin_apply, ← eval_column, hv']; rfl
      · exact mem_sup_right (subset_span (mem_coe.2 (mem_image.2 ⟨_, mem_sdiff.2 ⟨(e j).2, hj⟩, rfl⟩)))
    have c := card_sdiff_add_card_eq_card h
    rw [Fintype.card_coe] at hc
    omega
  refine ⟨S.det, #b₁, #b₀, hS, natDegree_det_le S D fun i j => ?_, fun t => ⟨point_le N ⊤ b₁ t fun v _ => p₁ ⟨_, ⟨v, trivial, rfl⟩, rfl⟩,
    point_le N W b₀ t fun v hv => p₀ ⟨_, ⟨v, hv, rfl⟩, rfl⟩, drop t ⊤ b₁ t₂ s₁, drop t W b₀ (t₁.trans t₂) s₀⟩⟩
  simp only [S, of_apply]
  rcases (e j : (J → F) ⊕ I) with v | k
  · exact natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_mul_C_le _ _).trans (hD i l)
  · simp only [column, Pi.single_apply]; split_ifs <;> simp

theorem finrank_map_add {V V' : Type} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V'] [Module.Finite F V]
    (f : V →ₗ[F] V') (W : Submodule F V) : finrank F (W.map f) + finrank F (LinearMap.ker f ⊓ W : Submodule F V) = finrank F W := by
  rw [← (f.domRestrict W).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← finrank_map_subtype_eq W, map_comap_subtype, inf_comm]

theorem line_bound (Θ : Matrix K J F) (D g b : ℕ) (G B : Finset F) (hD : ∀ i j, (N i j).natDegree ≤ D)
    (hG : ∀ t ∈ G, finrank F ((LinearMap.ker (N.map (eval t)).mulVecLin).map Θ.mulVecLin) ≤ g)
    (hB : ∀ t ∈ B, b ≤ finrank F ((LinearMap.ker (N.map (eval t)).mulVecLin).map Θ.mulVecLin)) :
    (b - g) * min #G #B ≤ D * Fintype.card I := by
  rcases le_or_gt b g with h | h
  · simp [Nat.sub_eq_zero_of_le h]
  obtain ⟨f, r, r₀, -, hf, H⟩ := exists_poly N (LinearMap.ker Θ.mulVecLin) D hD
  set k := finrank F (LinearMap.ker Θ.mulVecLin)
  set d := finrank F (⊤ : Submodule F (J → F))
  have key : ∀ t, let γ := finrank F ((LinearMap.ker (N.map (eval t)).mulVecLin).map Θ.mulVecLin)
      r + k + γ ≤ d + r₀ + rootMultiplicity t f ∧ d + r₀ ≤ r + k + γ + rootMultiplicity t f := fun t => by
    obtain ⟨h1, h2, h3, h4⟩ := H t
    have e1 := finrank_map_add (N.map (eval t)).mulVecLin ⊤
    have e2 := finrank_map_add (N.map (eval t)).mulVecLin (LinearMap.ker Θ.mulVecLin)
    have e3 := finrank_map_add Θ.mulVecLin (LinearMap.ker (N.map (eval t)).mulVecLin)
    rw [inf_top_eq] at e1
    rw [inf_comm] at e3
    intro γ
    omega
  have hd : Disjoint G B := disjoint_left.2 fun t a c => by have := hG t a; have := hB t c; omega
  have s := (sum_rootMultiplicity_le f (G ∪ B)).trans hf
  rw [sum_union hd] at s
  have sG : #G * (d + r₀ - (r + k + g)) ≤ ∑ t ∈ G, rootMultiplicity t f :=
    card_nsmul_le_sum _ _ _ fun t a => by have := hG t a; have := (key t).2; omega
  have sB : #B * (r + k + b - (d + r₀)) ≤ ∑ t ∈ B, rootMultiplicity t f :=
    card_nsmul_le_sum _ _ _ fun t a => by have := hB t a; have := (key t).1; omega
  calc (b - g) * min #G #B ≤ ((d + r₀ - (r + k + g)) + (r + k + b - (d + r₀))) * min #G #B :=
        Nat.mul_le_mul_right _ (by omega)
    _ ≤ #G * (d + r₀ - (r + k + g)) + #B * (r + k + b - (d + r₀)) := by
        rw [add_mul, mul_comm _ (min _ _), mul_comm _ (min _ _)]
        exact add_le_add (Nat.mul_le_mul_right _ (min_le_left _ _)) (Nat.mul_le_mul_right _ (min_le_right _ _))
    _ ≤ _ := by omega

theorem lockOnLine : LockOnLine := fun F _ n I J K _ _ _ L D g b a v G B hD hG hB => by
  let ℓ : Fin n → F[X] := fun i => C (a i) + C (v i) * X
  have e : ∀ t, (L.M.map (MvPolynomial.aeval ℓ)).map (eval t) = L.M.map (MvPolynomial.eval (a + t • v)) := fun t => by
    ext i j
    simp only [map_apply]
    rw [← coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have : (fun i => aeval t (ℓ i)) = a + t • v := by
      funext l; simp only [ℓ, map_add, map_mul, aeval_C, aeval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm t]; rfl
    rw [this]; rfl
  refine line_bound (L.M.map (MvPolynomial.aeval ℓ)) L.Θ D g b G B (fun i j => ?_) (fun t h => by rw [e]; exact hG t h)
    fun t h => by rw [e]; exact hB t h
  refine (MvPolynomial.aeval_natDegree_le _ (hD i j) ℓ (n := 1) fun l => ?_).trans (by simp)
  simp only [ℓ]; compute_degree

end LowerBounds.Reductions
