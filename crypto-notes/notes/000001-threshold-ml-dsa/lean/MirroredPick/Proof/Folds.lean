import MirroredPick.Statement.Folds
import PooledBatch.Proof.Field
import Common.Tools.Mean
import Common.Ladder.Proof.Convolve
/-! # Covers and folds -/
noncomputable section
namespace MirroredPick
open Classical Finset Function Common Polynomial
open scoped ENNReal

/-- An additive map onto a finite group carries the uniform distribution to the uniform one. -/
theorem unif_map_hom {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] (f : G → H)
    (add : ∀ a b, f (a + b) = f a + f b) (hf : Surjective f) : (unif G).map f = unif H := by
  refine ext_mean fun g => ?_
  have shift (t : H) : mean (unif G) (fun x => g (t + f x)) = mean (unif G) fun x => g (f x) := by
    obtain ⟨a, rfl⟩ := hf t
    rw [← mean_unif_equiv (Equiv.addLeft a) fun x => g (f x)]
    simp only [Equiv.coe_addLeft, add]
  rw [mean_map, ← mean_const (unif H) (mean (unif G) fun x => g (f x))]
  calc mean (unif H) (fun _ => mean (unif G) fun x => g (f x))
      = mean (unif H) fun t => mean (unif G) fun x => g (t + f x) := by simp only [shift]
    _ = mean (unif G) fun x => mean (unif H) fun t => g (t + f x) := mean_comm ..
    _ = mean (unif H) g := by
      have (x : G) : (mean (unif H) fun t => g (t + f x)) = mean (unif H) g := mean_unif_equiv (Equiv.addRight (f x)) g
      simp only [this, mean_const]

instance : Fact (∀ r : ZMod P, r ^ 2 ≠ 3 + 0 * r) := ⟨fun r => by simpa using PooledBatch.three_not_square r⟩

theorem card_Ext : Fintype.card Ext = P ^ 2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd 3 0), Fintype.card_prod, ZMod.card, sq]

theorem unif_Ext (a : Ext) : unif Ext a = (P : ℝ≥0∞)⁻¹ ^ 2 := by
  rw [unif_apply, card_Ext, Nat.cast_pow, ENNReal.inv_pow]

theorem pair_omega (y : ZMod P × ZMod P) : pair .omega y = ⟨y.1, y.2⟩ := by
  ext <;> simp [pair]

theorem pair_injective : Injective (pair .omega) := fun y y' h => by
  rw [pair_omega, pair_omega] at h
  exact Prod.ext (congrArg (·.re) h) (congrArg (·.im) h)

theorem trueVector : TrueVector := fun m p Δ φ γ y => by
  funext x
  rcases x with j | i <;> simp [vector, covered]

/-- One linear equation on a uniform key holds with chance `P^-2`. -/
theorem guess {c : Ext} (hc : c ≠ 0) (k : Ext) : mean (unif Ext) (fun Δ => ind (Δ * c = k)) = (P : ℝ≥0∞)⁻¹ ^ 2 := by
  rw [← unif_Ext (k / c), ← mean_ind_eq]
  exact mean_congr _ fun Δ _ => ind_congr (eq_div_iff hc).symm

/-- Two weighted sums of a nonzero list of errors vanish together with chance `P^-4`. -/
theorem weights_vanish {m : ℕ} {e : Fin m → ZMod P} (he : e ≠ 0) :
    mean (unif (Fin 2 → Fin m → Ext)) (fun γ => ind ((fun j => ∑ i, γ j i * .C (e i)) = 0)) = (P : ℝ≥0∞)⁻¹ ^ 4 := by
  obtain ⟨i₀, hi⟩ := ne_iff.1 he
  have hC : (QuadraticAlgebra.C (e i₀) : Ext) ≠ 0 := by rwa [ne_eq, QuadraticAlgebra.C_eq_zero_iff]
  have h := unif_map_hom (G := Fin 2 → Fin m → Ext) (H := Fin 2 → Ext) (fun γ j => ∑ i, γ j i * .C (e i))
    (fun a b => by funext j; simp [add_mul, sum_add_distrib])
    (fun t => ⟨fun j => Pi.single i₀ (t j / .C (e i₀)), by
      funext j
      simp only
      rw [sum_eq_single i₀ (fun i _ h => by simp [h]) (by simp), Pi.single_eq_same, div_mul_cancel₀ _ hC]⟩)
  refine (mean_map (unif _) (fun (γ : Fin 2 → Fin m → Ext) j => ∑ i, γ j i * QuadraticAlgebra.C (e i))
    fun t => ind (t = 0)).symm.trans ?_
  rw [h, mean_ind_eq, unif_apply, Fintype.card_fun, card_Ext, Fintype.card_fin, ← pow_mul, Nat.cast_pow, ENNReal.inv_pow]

theorem cover_eq {m p : ℕ} (ω : Ext) (e : Fin m → ZMod P) (y : Fin p → ZMod P × ZMod P) (adversary)
    (E : (Places p → Ext) × (Fin p → ZMod P × ZMod P) → Prop) :
    (cover ω e y adversary).toOuterMeasure {z | E z} =
      mean (unif (Fin 2 → Fin m → Ext)) fun γ => mean (unif (Places p → Ext)) fun o =>
        mean (adversary γ o) fun r => mean (unif Ext) fun Δ =>
          ind (E (vector ω Δ (covered ω Δ γ e y - o) r.1 r.2, r.2)) := by
  rw [← mean_ind]
  simp only [cover, mean_bind', mean_pure']
  have step (Δ : Ext) (γ : Fin 2 → Fin m → Ext) :
      (mean (unif (Places p → Ext)) fun φ => mean (adversary γ (covered ω Δ γ e y - φ)) fun r =>
        ind (E (vector ω Δ φ r.1 r.2, r.2))) =
      mean (unif (Places p → Ext)) fun o => mean (adversary γ o) fun r =>
        ind (E (vector ω Δ (covered ω Δ γ e y - o) r.1 r.2, r.2)) := by
    rw [← mean_unif_equiv (Equiv.subLeft (covered ω Δ γ e y))]
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
  calc _ = mean (unif Ext) fun Δ => mean (unif (Fin 2 → Fin m → Ext)) fun γ => mean (unif (Places p → Ext)) fun o =>
        mean (adversary γ o) fun r => ind (E (vector ω Δ (covered ω Δ γ e y - o) r.1 r.2, r.2)) := by
        refine mean_congr _ fun Δ _ => ?_
        rw [mean_comm]
        exact mean_congr _ fun γ _ => step Δ γ
    _ = _ := by
        rw [mean_comm]
        refine mean_congr _ fun γ _ => ?_
        rw [mean_comm]
        exact mean_congr _ fun o _ => mean_comm ..

theorem coords_eq_zero {p : ℕ} {x : Places p → Ext} : coords x = 0 ↔ x = 0 := by
  refine ⟨fun h => funext fun i => ?_, fun h => funext fun k => by simp [coords, h]⟩
  have part (b : Fin 2) := congrFun h (finProdFinEquiv (finSumFinEquiv i, b))
  have d (b : Fin 2) : (finProdFinEquiv (finSumFinEquiv i, b)).divNat = finSumFinEquiv i :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (finSumFinEquiv i, b))
  have m (b : Fin 2) : (finProdFinEquiv (finSumFinEquiv i, b)).modNat = b :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (finSumFinEquiv i, b))
  have h0 := part 0
  have h1 := part 1
  simp only [coords, d, m, Equiv.symm_apply_apply, if_true, one_ne_zero, if_false, Pi.zero_apply] at h0 h1
  exact QuadraticAlgebra.ext h0 h1

theorem own_eq_zero {p : ℕ} {x : Places p → Ext} {i : Fin p} : own x i = 0 ↔ (∀ j, x (.inl j) = 0) ∧ x (.inr i) = 0 := by
  refine ⟨fun h => ⟨fun j => ?_, QuadraticAlgebra.ext (congrFun h 4) (congrFun h 5)⟩, fun ⟨h1, h2⟩ => ?_⟩
  · fin_cases j
    · exact QuadraticAlgebra.ext (congrFun h 0) (congrFun h 1)
    · exact QuadraticAlgebra.ext (congrFun h 2) (congrFun h 3)
  · funext k
    fin_cases k <;> simp [own, h1, h2]

section
variable {m p : ℕ} (e : Fin m → ZMod P) (y y' : Fin p → ZMod P × ZMod P) (γ : Fin 2 → Fin m → Ext) (o r : Places p → Ext)

/-- One guess for the check. -/
theorem check_guess : (mean (unif Ext) fun Δ => ind (e ≠ 0 ∧ ∀ j, vector .omega Δ (covered .omega Δ γ e y - o) r y' (.inl j) = 0)) ≤
    (if e = 0 then 0 else (P : ℝ≥0∞)⁻¹ ^ 2) + ind (e ≠ 0 ∧ (fun j => ∑ i, γ j i * (.C (e i) : Ext)) = 0) := by
  split_ifs with he
  · exact le_trans ((mean_ind_eq_zero _ _).2 fun _ _ h => h.1 he).le zero_le
  by_cases h2 : (fun j => ∑ i, γ j i * (.C (e i) : Ext)) = 0
  · exact (mean_le _ fun Δ _ => ind_mono fun h => ⟨h.1, h2⟩).trans le_add_self
  · obtain ⟨j, hj⟩ := ne_iff.1 h2
    refine le_trans (mean_ind_mono _ fun Δ _ h => ?_) ((guess hj (o (.inl j) - r (.inl j))).le.trans le_self_add)
    have := h.2 j
    simp only [vector, covered, Pi.sub_apply] at this
    linear_combination this

/-- One guess for a travelling place. -/
theorem place_guess (i : Fin p) :
    (mean (unif Ext) fun Δ => ind (y' i ≠ y i ∧ vector .omega Δ (covered .omega Δ γ e y - o) r y' (.inr i) = 0)) ≤
      (P : ℝ≥0∞)⁻¹ ^ 2 := by
  by_cases hi : y' i = y i
  · exact le_trans ((mean_ind_eq_zero _ _).2 fun _ _ h => h.1 hi).le zero_le
  have hc : pair .omega (y i) - pair .omega (y' i) ≠ 0 := sub_ne_zero.2 fun h => hi (pair_injective h).symm
  refine le_trans (mean_ind_mono _ fun Δ _ h => ?_) (guess hc (o (.inr i) - r (.inr i))).le
  have := h.2
  simp only [vector, covered, Pi.sub_apply] at this
  linear_combination this

theorem weights_term : (mean (unif (Fin 2 → Fin m → Ext)) fun γ =>
    ind (e ≠ 0 ∧ (fun j => ∑ i, γ j i * (.C (e i) : Ext)) = 0)) = if e = 0 then 0 else (P : ℝ≥0∞)⁻¹ ^ 4 := by
  split_ifs with he
  · simp [he, ind]
  · simp only [ne_eq, he, not_false_eq_true, true_and, weights_vanish he]

end

theorem falseVector : FalseVector := fun m p e y adversary => by
  rw [cover_eq]
  have inner (γ : Fin 2 → Fin m → Ext) (o : Places p → Ext) (r : (Places p → Ext) × (Fin p → ZMod P × ZMod P)) :
      (mean (unif Ext) fun Δ => ind ((e ≠ 0 ∨ r.2 ≠ y) ∧
        coords (vector .omega Δ (covered .omega Δ γ e y - o) r.1 r.2) = 0)) ≤
        (P : ℝ≥0∞)⁻¹ ^ 2 + ind (e ≠ 0 ∧ (fun j => ∑ i, γ j i * (.C (e i) : Ext)) = 0) := by
    by_cases h1 : r.2 = y
    · refine le_trans (mean_ind_mono _ fun Δ _ h => ⟨h.1.resolve_right (not_not.2 h1),
        fun j => congrFun (coords_eq_zero.1 h.2) _⟩) ((check_guess e y r.2 γ o r.1).trans ?_)
      gcongr
      split_ifs
      exacts [zero_le, le_rfl]
    · obtain ⟨i, hi⟩ := ne_iff.1 h1
      exact le_trans (mean_ind_mono _ fun Δ _ h => ⟨hi, congrFun (coords_eq_zero.1 h.2) _⟩)
        ((place_guess e y r.2 γ o r.1 i).trans le_self_add)
  refine (mean_mono _ fun γ _ => mean_le _ fun o _ => mean_le _ fun r _ => inner γ o r).trans ?_
  rw [mean_add, mean_const, weights_term]

theorem falsePlace : FalsePlace := fun m p e y adversary => by
  rw [cover_eq]
  have inner (γ : Fin 2 → Fin m → Ext) (o : Places p → Ext) (r : (Places p → Ext) × (Fin p → ZMod P × ZMod P)) :
      (mean (unif Ext) fun Δ => ind (∃ i, (e ≠ 0 ∨ r.2 i ≠ y i) ∧
        own (vector .omega Δ (covered .omega Δ γ e y - o) r.1 r.2) i = 0)) ≤
        p * (P : ℝ≥0∞)⁻¹ ^ 2 + ((if e = 0 then 0 else (P : ℝ≥0∞)⁻¹ ^ 2) +
          ind (e ≠ 0 ∧ (fun j => ∑ i, γ j i * (.C (e i) : Ext)) = 0)) := by
    refine le_trans (mean_ind_mono _ fun Δ _ ⟨i, h1, h2⟩ => ?_) ((mean_ind_or_le _ _ _).trans (add_le_add
      ((mean_ind_exists_le univ _ _).trans ((sum_le_sum fun i _ => place_guess e y r.2 γ o r.1 i).trans (by simp)))
      (check_guess e y r.2 γ o r.1)))
    obtain ⟨a, b⟩ := own_eq_zero.1 h2
    exact h1.elim (fun h => .inr ⟨h, a⟩) fun h => .inl ⟨i, mem_univ i, h, b⟩
  refine (mean_mono _ fun γ _ => mean_le _ fun o _ => mean_le _ fun r _ => inner γ o r).trans ?_
  rw [mean_add, mean_add, mean_const, mean_const, weights_term]
  split_ifs <;> simp

/-- The points `1, …, n` are distinct modulo `P`. -/
theorem points_injective {n : ℕ} (hn : n ≤ P) : Injective fun j : Fin n => ((j.val + 1 : ℕ) : ZMod P) := fun a b h => by
  have h' : ((a.val : ℕ) : ZMod P) = b.val := by simpa using h
  have := (ZMod.natCast_eq_natCast_iff' ..).1 h'
  rw [Nat.mod_eq_of_lt (a.2.trans_le hn), Nat.mod_eq_of_lt (b.2.trans_le hn)] at this
  exact Fin.ext this

/-- A nonzero vector vanishes at fewer than `d` points. -/
theorem dead_points {n d : ℕ} (hn : n ≤ P) {x : Fin d → ZMod P} (hx : x ≠ 0) :
    #{j : Fin n | atPoint x (j.val + 1) = 0} < d := by
  by_contra h
  obtain ⟨s, hs, hc⟩ := exists_subset_card_eq (not_lt.1 h)
  let e : Fin d ↪o Fin n := s.orderEmbOfFin hc
  refine hx (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (f := fun i => (((e i).val + 1 : ℕ) : ZMod P))
    ((points_injective hn).comp e.injective) fun i => ?_)
  exact (mem_filter.1 (hs (s.orderEmbOfFin_mem hc i))).2

theorem fold_surjective {w n d : ℕ} (hn : n ≤ P) {x : Fin d → ZMod P} (live : w ≤ #{j : Fin n | atPoint x (j.val + 1) ≠ 0}) :
    Surjective fun (key : Fin n → ZMod P) (i : Fin w) =>
      ∑ j, ((j.val + 1 : ℕ) : ZMod P) ^ i.val * (key j * atPoint x (j.val + 1)) := fun t => by
  obtain ⟨s, hs, hc⟩ := exists_subset_card_eq live
  let e : Fin w ↪o Fin n := s.orderEmbOfFin hc
  have he (i) : atPoint x ((e i).val + 1) ≠ 0 := (mem_filter.1 (hs (s.orderEmbOfFin_mem hc i))).2
  let v : Fin w → ZMod P := fun i => (((e i).val + 1 : ℕ) : ZMod P)
  have hv : IsUnit (Matrix.vandermonde v) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    exact (points_injective hn).comp e.injective
  obtain ⟨z, hz⟩ := Matrix.vecMul_surjective_iff_isUnit.2 hv t
  refine ⟨fun j => ∑ k, if j = e k then z k / atPoint x ((e k).val + 1) else 0, ?_⟩
  funext i
  rw [← hz]
  simp only [sum_mul, mul_sum, Matrix.vecMul, dotProduct, Matrix.vandermonde_apply]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single (e k) (fun j _ h => by simp [h]) (by simp), if_pos rfl, div_mul_cancel₀ _ (he k), mul_comm]

theorem masks_eq (c w n : ℕ) {d : ℕ} (x : Fin d → ZMod P) : masks c w n x = (unif (Fin c → Fin n → ZMod P)).map
    fun key l (i : Fin w) => ∑ j, ((j.val + 1 : ℕ) : ZMod P) ^ i.val * (key l j * atPoint x (j.val + 1)) := rfl

theorem fold : Fold := fun c w d h x => by
  rw [masks_eq]
  split_ifs with hx
  · subst hx
    refine ext_mean fun g => ?_
    simp only [mean_map, mean_pure', atPoint, Pi.zero_apply, zero_mul, sum_const_zero, mul_zero]
    exact mean_const _ _
  have hn : w + d - 1 ≤ P := by omega
  have h1 := dead_points hn hx
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (w + d - 1)))) fun j => atPoint x (j.val + 1) = 0
  rw [card_univ, Fintype.card_fin] at h2
  have hs := fold_surjective (w := w) hn (x := x) (by simp only [ne_eq]; omega)
  refine unif_map_hom _ (fun a b => ?_) fun t => ?_
  · funext l i
    simp [add_mul, mul_add, sum_add_distrib]
  · choose k hk using fun l => hs (t l)
    exact ⟨k, funext hk⟩

theorem keys : Keys := fun w x => by
  have : keyed x = (unif (Fin w → Fin 6 → ZMod P)).map fun key v => ∑ i, key v i * x v i := rfl
  rw [this, ← Ladder.each_unif, ← Ladder.each_map w _ fun v (k : Fin 6 → ZMod P) => ∑ i, k i * x v i]
  congr 1
  funext v
  split_ifs with hx
  · refine ext_mean fun g => ?_
    simp only [mean_map, mean_pure', hx, Pi.zero_apply, mul_zero, sum_const_zero]
    exact mean_const _ _
  obtain ⟨i₀, hi⟩ := ne_iff.1 hx
  refine unif_map_hom _ (fun a b => by simp [add_mul, sum_add_distrib]) fun t => ⟨Pi.single i₀ (t / x v i₀), ?_⟩
  rw [sum_eq_single i₀ (fun i _ h => by simp [h]) (by simp), Pi.single_eq_same, div_mul_cancel₀ _ hi]

end MirroredPick
