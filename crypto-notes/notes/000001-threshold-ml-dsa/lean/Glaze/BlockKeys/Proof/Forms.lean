import Glaze.BlockKeys.Statement
import LowerBounds.FewVectors.Proof.Design
/-! # Forms, the target vectors and a sharing from a matrix -/
noncomputable section
namespace Glaze.BlockKeys.Proof
open Finset Matrix LowerBounds.FewVectors WithLp
open scoped InnerProductSpace MatrixOrder
variable {N T : ℕ} {cut : Fin N → Fin 2} {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Matrix ι ι ℝ}

theorem root (h : Γ.PosSemidef) : ∃ B : Matrix ι ι ℝ, Γ = Bᵀ * B := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.nonneg
theorem through (B : Matrix ι ι ℝ) (x y : ι → ℝ) : x ⬝ᵥ (Bᵀ * B) *ᵥ y = B *ᵥ x ⬝ᵥ B *ᵥ y := by rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
/-- A vector lies in the range with a form of at most `F` exactly if `F Γ` covers its square. -/
theorem reads_iff (h : Γ.PosSemidef) {F : ℝ} (hF : 0 ≤ F) (a : ι → ℝ) : (∃ x, Γ *ᵥ x = a ∧ x ⬝ᵥ a ≤ F) ↔ ∀ y, (a ⬝ᵥ y) ^ 2 ≤ F * (y ⬝ᵥ Γ *ᵥ y) := by
  obtain ⟨B, rfl⟩ := root h
  constructor
  · rintro ⟨x, rfl, le⟩ y
    rw [through] at le
    rw [dotProduct_comm, through, through]
    refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans ?_
    simp only [sq]; rw [mul_comm]
    exact mul_le_mul_of_nonneg_right le (sum_nonneg fun _ _ => mul_self_nonneg _)
  · intro le
    have sym : (toEuclideanLin (Bᵀ * B)).IsSymmetric := isHermitian_iff_isSymmetric.1 h.1
    have mem : toLp 2 a ∈ (toEuclideanLin (Bᵀ * B)).range := by
      rw [← Submodule.orthogonal_orthogonal (LinearMap.range _), sym.orthogonal_range]
      intro y hy
      have z : (Bᵀ * B) *ᵥ y.ofLp = 0 := congrArg ofLp hy
      have := le y.ofLp
      rw [z, dotProduct_zero, mul_zero] at this
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      exact pow_eq_zero_iff two_ne_zero |>.1 (this.antisymm (sq_nonneg _))
    obtain ⟨x, hx⟩ := mem
    have e : (Bᵀ * B) *ᵥ x.ofLp = a := congrArg ofLp hx
    have := le x.ofLp
    rw [e, dotProduct_comm] at this
    exact ⟨_, e, by nlinarith⟩
theorem entry_le (h : Γ.PosSemidef) (d : ∀ i, Γ i i ≤ 1) (i j) : |Γ i j| ≤ 1 := by
  have one := (reads_iff h zero_le_one (Γ *ᵥ Pi.single i 1)).1 ⟨_, rfl, by simpa using d i⟩ (Pi.single j 1)
  have s : Γ j i = Γ i j := by simpa using h.1.apply i j
  simp only [mulVec_single_one, dotProduct_single, single_dotProduct, one_mul, mul_one, col_apply, s] at one
  exact abs_le_one_iff_mul_self_le_one.2 (by linarith [d j])

theorem sides_add (S : Finset (Fin N)) : #(side cut S 0) + #(side cut S 1) = #S := by
  rw [← card_filter_add_card_filter_not (s := S) (cut · = 0)]
  exact congrArg₂ _ rfl (congrArg _ (filter_congr fun i _ => by omega))
theorem sum_sides {β : Type} [AddCommMonoid β] (S : Finset (Fin N)) (f : Fin N → β) : ∑ i ∈ S, f i = ∑ i ∈ side cut S 0, f i + ∑ i ∈ side cut S 1, f i := by
  rw [← sum_filter_add_sum_filter_not S (cut · = 0)]
  exact congrArg₂ _ rfl (sum_congr (filter_congr fun i _ => by omega) fun _ _ => rfl)
/-- Values on `S_b` that vanish on `J`, agree outside it and have the right sum are the target. -/
theorem pin (S : Sets N T) (J : Sets N (T - 1)) {i} (hi : i ∈ S.1) {q : Fin N → ℝ} {r : ℝ} (zero : ∀ j ∈ side cut S.1 (cut i), j ∈ J.1 → q j = 0)
    (same : ∀ j ∈ side cut S.1 (cut i) \ J.1, i ∉ J.1 → q j = q i) (sum : ∑ j ∈ side cut S.1 (cut i), q j = if #(side cut J.1 (cut i)) < #(side cut S.1 (cut i)) then r else 0) :
    q i = r * target cut S i J := by
  have m : i ∈ side cut S.1 (cut i) := mem_filter.2 ⟨hi, rfl⟩
  by_cases h : i ∈ J.1
  · rw [zero i m h, target, if_neg fun a => a.2 h, mul_zero]
  have p : (#(side cut S.1 (cut i) \ J.1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero_of_mem (mem_sdiff.2 ⟨m, h⟩))
  rw [← sum_sdiff (inter_subset_left (s₂ := J.1)), sum_eq_zero (s := _ ∩ _) fun j hj => zero j (mem_inter.1 hj).1 (mem_inter.1 hj).2, add_zero, sdiff_inter_self_left,
    sum_congr rfl fun j hj => same j hj h, sum_const, nsmul_eq_mul] at sum
  rw [eq_div_of_mul_eq p ((mul_comm ..).trans sum), target]
  simp only [h, not_false_iff, and_true]
  split_ifs <;> simp [div_eq_mul_inv]
theorem sum_target (h : 1 ≤ T) (S : Sets N T) (J : Sets N (T - 1)) : ∑ i ∈ S.1, target cut S i J = 1 := by
  have one (b) : ∑ i ∈ side cut S.1 b, target cut S i J = if #(side cut J.1 b) < #(side cut S.1 b) then 1 else 0 := by
    rw [sum_congr rfl fun i hi => by rw [target, (mem_filter.1 hi).2]]
    split_ifs with lt
    · obtain ⟨i, a, b'⟩ := exists_mem_notMem_of_card_lt_card lt
      have p : (#(side cut S.1 b \ J.1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero_of_mem (mem_sdiff.2 ⟨a, fun j => b' (mem_filter.2 ⟨j, (mem_filter.1 a).2⟩)⟩))
      simp only [lt, true_and]
      rw [← sum_filter, ← sdiff_eq_filter, sum_const, nsmul_eq_mul, mul_inv_cancel₀ p]
    · simp [lt]
  have a := sides_add (cut := cut) S.1; have b := sides_add (cut := cut) J.1
  rw [S.2] at a; rw [J.2] at b
  rw [sum_sides (cut := cut), one, one]
  split_ifs <;> first | omega | norm_num
theorem target_congr {S S' : Sets N T} {i} (e : side cut S.1 (cut i) = side cut S'.1 (cut i)) : target cut S i = target cut S' i := funext fun J => by rw [target, target, e]

/-- A sharing from a matrix. Party `i` holds the lifts of the vectors `Φ i`, which vanish at each coalition with `i`. -/
theorem build (h₁ : 1 ≤ T) (h₂ : T ≤ N) {Γ : Matrix (Sets N (T - 1)) (Sets N (T - 1)) ℝ} (h : Γ.PosSemidef) (d : ∀ J, Γ J J ≤ 1) {F : ℝ}
    (reads : ∀ S : Sets N T, ∀ i ∈ S.1, ∃ x, Γ *ᵥ x = target cut S i ∧ x ⬝ᵥ target cut S i ≤ F) (Φ : Fin N → Set (Sets N (T - 1) → ℝ))
    (range : ∀ i, ∀ f ∈ Φ i, (∃ x, Γ *ᵥ x = f) ∧ ∀ J, i ∈ J.1 → f J = 0) (span : ∀ S : Sets N T, ∀ i ∈ S.1, target cut S i ∈ Submodule.span ℝ (Φ i)) :
    ∃ (y : (Sets N (T - 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Sets N (T - 1))) (s : Sharing ℝ (EuclideanSpace ℝ (Sets N (T - 1))) N T),
      (∀ i, s.held i = Submodule.span ℝ (y '' Φ i)) ∧ (∀ S i, s.part S i = y (target cut S i)) ∧ TwoBlock cut s ∧ 1 ≤ s.hidden ∧ Under s F := by
  obtain ⟨B, hB⟩ := root h
  obtain ⟨g, hg⟩ := Γ.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective Γ.mulVecLin.range_rangeRestrict
  obtain ⟨G, hG⟩ := g.exists_extend
  have back (x) : Γ *ᵥ G (Γ *ᵥ x) = Γ *ᵥ x := by
    have a := congrArg Subtype.val (LinearMap.congr_fun hg ⟨Γ *ᵥ x, x, rfl⟩)
    rwa [← hG] at a
  let y : (Sets N (T - 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Sets N (T - 1)) := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ B.mulVecLin ∘ₗ G
  have pair (x z) : ⟪toLp 2 (B *ᵥ z), y (Γ *ᵥ x)⟫_ℝ = z ⬝ᵥ Γ *ᵥ x := by
    refine (EuclideanSpace.inner_toLp_toLp (B *ᵥ z) (B *ᵥ G (Γ *ᵥ x))).trans ?_
    rw [star_trivial, dotProduct_comm, ← through, ← hB, back]
  let s : Sharing ℝ (EuclideanSpace ℝ (Sets N (T - 1))) N T := ⟨y 1, fun i => Submodule.span ℝ (y '' Φ i), fun S i => y (target cut S i),
    fun S i hi => Submodule.span_image y ▸ Submodule.mem_map_of_mem (span S i hi), fun S => by rw [← map_sum]; exact congrArg y (funext fun J => by rw [Finset.sum_apply, sum_target h₁]; rfl)⟩
  obtain ⟨x₁, e₁⟩ : ∃ x, Γ *ᵥ x = 1 := by
    obtain ⟨S⟩ := sets_nonempty h₂
    choose x hx using reads S
    refine ⟨∑ i ∈ S.1.attach, x i i.2, funext fun J => ?_⟩
    rw [mulVec_sum, Finset.sum_apply, sum_congr rfl fun i _ => by rw [(hx i i.2).1], sum_attach S.1 fun i => target cut S i J, sum_target h₁]; rfl
  refine ⟨y, s, fun _ => rfl, fun _ _ => rfl, fun S S' i _ e => congrArg y (target_congr e), s.le_hidden h₂ fun J hJ u hu => ?_, fun S i hi => ?_⟩
  · let ψ : EuclideanSpace ℝ (Sets N (T - 1)) := toLp 2 (B *ᵥ Pi.single ⟨J, hJ⟩ 1)
    have short : ‖ψ‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg _), ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial, ← through, ← hB]
      simpa using d ⟨J, hJ⟩
    have le : (⨆ j ∈ J, s.held j) ≤ (ℝ ∙ ψ)ᗮ := iSup₂_le fun j hj => Submodule.span_le.2 <| by
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨⟨x, rfl⟩, z⟩ := range j f hf
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, pair, single_dotProduct, one_mul]
      exact z _ hj
    have e : ⟪ψ, s.key - u⟫_ℝ = 1 := by
      rw [inner_sub_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 (le hu), sub_zero]
      exact (congrArg (fun f => ⟪ψ, y f⟫_ℝ) e₁.symm).trans ((pair ..).trans (by rw [e₁]; simp))
    have := real_inner_le_norm ψ (s.key - u)
    nlinarith [norm_nonneg (s.key - u), norm_nonneg ψ]
  · obtain ⟨x, e, le⟩ := reads S i hi
    refine le_of_eq_of_le ?_ le
    rw [← real_inner_self_eq_norm_sq]
    change ⟪y (target cut S i), y (target cut S i)⟫_ℝ = _
    rw [← e]
    refine (pair x (G (Γ *ᵥ x))).trans ?_
    generalize hz : G (Γ *ᵥ x) = z
    have b := back x
    rw [hz] at b
    rw [hB, through, dotProduct_comm, ← through, ← hB, b]

end Glaze.BlockKeys.Proof
