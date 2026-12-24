import Quantum.Proof.RangeDepthCountLeft
/-! # The part of GenNear on addresses that a removal leaves behind, and GenNear -/
noncomputable section
namespace Quantum.Deep.Count
open Classical Finset Matrix Function
open scoped ComplexConjugate
variable {B C Y U A G : Type} [Fintype B] [Fintype C] [Fintype Y] [Fintype U] [Fintype A] [Fintype G]

theorem resample {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Nonempty U] (z : A) (F : (A → U) → 𝕜) :
    ∑ Γ, F Γ = ∑ Γ, (∑ u, F (update Γ z u)) / Fintype.card U := by
  have hU : (Fintype.card U : 𝕜) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let e : (A → U) × U ≃ (A → U) × U := Involutive.toPerm (fun w => (update w.1 z w.2, w.1 z)) fun w => by simp
  have := e.sum_comp fun w => F w.1
  simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at this
  rw [← sum_div, eq_div_iff hU, mul_comm, ← this]
  rfl
theorem sum_sub_mid [Nonempty U] (g : U → ℂ) : ∑ u, (g u - mid g) = 0 := by
  have hU : (Fintype.card U : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mid, mul_div_cancel₀ _ hU, sub_self]
theorem spread_le [Nonempty U] (g : U → ℂ) : ∑ u, ‖g u - mid g‖ ^ 2 ≤ ∑ u, ‖g u‖ ^ 2 := by
  have e (u : U) : ‖g u‖ ^ 2 = ‖g u - mid g‖ ^ 2 + ‖mid g‖ ^ 2 + 2 * ((g u - mid g) * conj (mid g)).re := by
    simp only [← Complex.normSq_eq_norm_sq]; rw [← Complex.normSq_add, sub_add_cancel]
  simp only [e, sum_add_distrib, ← mul_sum, ← Complex.re_sum, ← sum_mul, sum_sub_mid, zero_mul, Complex.zero_re]
  have : 0 ≤ ∑ _u : U, ‖mid g‖ ^ 2 := by positivity
  linarith
theorem pythagoras (h : Y → G → ℂ) (o : ∀ y y', y ≠ y' → ∑ w, h y w * conj (h y' w) = 0) :
    ∑ w, ‖∑ y, h y w‖ ^ 2 = ∑ y, ∑ w, ‖h y w‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', map_sum, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm, sum_eq_single y (fun y' _ hy => o y y' hy.symm) (by simp)]
variable {T : B → Finset C} {m k s : ℕ} {b : B} {a : C → Y → A} {ω : Ideal B C Y U → ℂ} {D : DB C Y} {x : C} {y : Y}
omit [Fintype C] [Fintype Y] [Fintype U] [Fintype A] in
theorem lift_fresh (ha : Addr a) (n : ¬ ∃ c, D c = some y) (Γ : A → U) (u : U) :
    lift a D (update Γ (a x y) u) = lift a D Γ := by
  funext c; unfold lift
  cases h : D c with
  | none => rfl
  | some v => rw [Option.map_some, Option.map_some, update_of_ne fun e => n ⟨c, by rw [h, ha _ _ _ _ e]⟩]
omit [Fintype B] [Fintype Y] [Fintype A] in
theorem bit_held (hω : On (Good T m) ω) (hx : D x = none) (h : ∃ c, D c = some y) (Γ : A → U) : bit a ω b D x y Γ = 0 := by
  obtain ⟨c, hc⟩ := h
  have ne : c ≠ x := by rintro rfl; exact absurd (hx.symm.trans hc) nofun
  have (u : U) : ω (b, update (lift a D Γ) x (some (y, u))) = 0 := by
    by_contra e
    refine ne ((hω _ e).1 c x (y, Γ (a c y)) (y, u) ?_ (by simp) rfl)
    show update (lift a D Γ) x _ c = _
    rw [update_of_ne ne]; unfold lift; rw [hc]; rfl
  simp [bit, mid, this]
omit [Fintype B] [Fintype Y] in
theorem bit_orth [Nonempty U] (ha : Addr a) (hω : On (Good T m) ω) (hx : D x = none) {y y' : Y} (ne : y ≠ y') :
    ∑ Γ, bit a ω b D x y Γ * conj (bit a ω b D x y' Γ) = 0 := by
  by_cases h : ∃ c, D c = some y
  · simp [bit_held hω hx h]
  rw [resample (a x y)]
  refine sum_eq_zero fun Γ _ => ?_
  have e : a x y' ≠ a x y := fun e => ne (ha _ _ _ _ e).symm
  simp only [bit, lift_fresh ha h, update_self, update_of_ne e]
  rw [← sum_mul, sum_sub_mid fun u => ω (b, update (lift a D Γ) x (some (y, u))), zero_mul, zero_div]
omit [Fintype B] [Fintype Y] in
theorem bit_le [Nonempty U] (ha : Addr a) (hω : On (Good T m) ω) (hx : D x = none) (y : Y) :
    ∑ Γ, ‖bit a ω b D x y Γ‖ ^ 2 ≤ ∑ Γ, ‖ω (b, lift a (update D x (some y)) Γ)‖ ^ 2 := by
  by_cases h : ∃ c, D c = some y
  · simp only [bit_held hω hx h, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    positivity
  rw [resample (a x y), resample (a x y) fun Γ => ‖ω (b, lift a (update D x (some y)) Γ)‖ ^ 2]
  refine sum_le_sum fun Γ _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simp only [bit, lift_update, Option.map_some, lift_fresh ha h, update_self]
  exact spread_le fun u => ω (b, update (lift a D Γ) x (some (y, u)))
omit [Fintype B] in
theorem right_cell [Nonempty U] (ha : Addr a) (hω : On (Good T m) ω) (x : C) :
    ∑ D, ∑ Γ, ‖right a ω b D Γ x‖ ^ 2 ≤ (Fintype.card Y : ℝ)⁻¹ * ∑ E, ‖ω (b, E)‖ ^ 2 := by
  rw [← lift_sum ha (fun E => ‖ω (b, E)‖ ^ 2) fun E h => (hω (b, E) fun e => h (by simp [e])).1]
  let H (D : DB C Y) : ℝ := ∑ Γ, wt U A D ^ 2 * ‖ω (b, lift a D Γ)‖ ^ 2
  have H0 (D) : 0 ≤ H D := by positivity
  calc _ ≤ ∑ D, (Fintype.card Y : ℝ)⁻¹ * if D x = none then ∑ y, H (update D x (some y)) else 0 := by
        refine sum_le_sum fun D _ => ?_
        unfold right
        split_ifs with h
        · simp only [norm_neg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, tt_sq, ← mul_sum, H,
            wt_put h, mul_assoc]
          rw [pythagoras (fun y Γ => bit a ω b D x y Γ) fun y y' ne => bit_orth ha hω h ne]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (sum_le_sum fun y _ => bit_le ha hω h y) (by positivity)) (by positivity)) (by positivity)
        · simp
    _ ≤ _ := by
        rw [← mul_sum, ← sum_filled x H]
        gcongr with D
        split_ifs
        exacts [H0 D, le_rfl]
omit [Fintype B] in
theorem right_le [Nonempty U] (ha : Addr a) (hω : On (Good T m) ω) (hk : #(T b) ≤ k) :
    ∑ D, ∑ Γ, ‖∑ x ∈ T b, right a ω b D Γ x‖ ^ 2 ≤ k * k / Fintype.card Y * ∑ E, ‖ω (b, E)‖ ^ 2 := by
  calc _ ≤ ∑ D, ∑ Γ, (k : ℝ) * ∑ x ∈ T b, ‖right a ω b D Γ x‖ ^ 2 :=
        sum_le_sum fun D _ => sum_le_sum fun Γ _ => norm_sum_sq (T b) _ _ (fun _ hx _ => hx) hk
    _ = k * ∑ x ∈ T b, ∑ D, ∑ Γ, ‖right a ω b D Γ x‖ ^ 2 := by
        simp only [← mul_sum]
        rw [sum_congr rfl fun D _ => sum_comm, sum_comm]
    _ ≤ k * (k * ((Fintype.card Y : ℝ)⁻¹ * ∑ E, ‖ω (b, E)‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ((sum_le_sum fun x _ => right_cell ha hω x).trans ?_) (Nat.cast_nonneg _)
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
    _ = _ := by ring
theorem diff_le [Nonempty U] (ha : Addr a) (hω : On (Good T m) ω) (hk : ∀ b, #(T b) ≤ k) (hs : m + k ≤ s) :
    ∑ i, ‖(genR T *ᵥ (iota a *ᵥ ω)) i - (iota a *ᵥ (genI T m *ᵥ ω)) i‖ ^ 2 ≤
      k * (2 * s + k) / Fintype.card Y * ∑ j, ‖ω j‖ ^ 2 := by
  simp only [Fintype.sum_prod_type, diff_apply T m ω hω]
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  have e (D : DB C Y) (Γ : A → U) : ‖∑ x ∈ T b, left a T m ω b D Γ x + ∑ x ∈ T b, right a ω b D Γ x‖ ^ 2 =
      ‖∑ x ∈ T b, left a T m ω b D Γ x‖ ^ 2 + ‖∑ x ∈ T b, right a ω b D Γ x‖ ^ 2 := by
    by_cases g : Good T m (b, lift a D Γ)
    · simp [left, g]
    · simp [sum_eq_zero fun x hx => right_bad (a := a) (D := D) (Γ := Γ) hω hx g]
  simp only [e, sum_add_distrib]
  refine (add_le_add (left_le ha hω (hk b) hs) (right_le ha hω (hk b))).trans (le_of_eq ?_)
  ring
end Count
open Classical Matrix in
theorem genNear : GenNear := by
  intro B C Y U A _ _ _ _ _ _ _ a T k m s ω ha hk hs hω
  have e (P Q : Matrix (Real B C Y U A) (Ideal B C Y U) ℂ) (hP : P = Matrix.of fun i j => ∑ l, genR T i l * iota a l j)
      (hQ : Q = Matrix.of fun i j => ∑ l, iota a i l * genI T m l j) :
      (P - Q) *ᵥ ω = fun i => (genR T *ᵥ (iota a *ᵥ ω)) i - (iota a *ᵥ (genI T m *ᵥ ω)) i := by
    rw [sub_mulVec, mulVec_mulVec, mulVec_mulVec, hP, hQ]; rfl
  refine (congrArg len (e _ _ rfl rfl)).trans_le ?_
  unfold len
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (Count.diff_le ha hω hk hs)
end Quantum.Deep
