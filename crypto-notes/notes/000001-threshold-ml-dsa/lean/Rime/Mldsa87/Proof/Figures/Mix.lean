import Rime.Mldsa87.Proof.Figures.Smooth
open Common Rime.Constants Rime.Lemmas
noncomputable section
namespace Rime.Mldsa87.Constants
open Classical Finset Shared.Games Real
open scoped ENNReal
open Rime.Constants (given_apply bind_pair_apply map_equiv_apply map_inj_apply)
variable {α β : Type} {c e : ℝ≥0∞}

theorem inv_le_of {a b : ℝ≥0∞} (h : b ≤ c * a) (b0 : b ≠ 0) (bt : b ≠ ⊤) : a⁻¹ ≤ c * b⁻¹ := by
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl b0) (.inl bt)]
  calc a⁻¹ * b ≤ a⁻¹ * (c * a) := by gcongr
    _ = c * (a / a) := by rw [ENNReal.div_eq_inv_mul]; ring
    _ ≤ c * 1 := by gcongr; exact ENNReal.div_self_le_one
    _ = c := mul_one c
theorem Within.symm {p q : PMF α} (h : Within c p q) : Within c q p := fun x => (h x).symm
theorem Within.trans {p q r : PMF α} (h : Within c p q) (h' : Within e q r) : Within (c * e) p r := fun x =>
  ⟨(h x).1.trans (by rw [mul_assoc]; gcongr; exact (h' x).1),
    (h' x).2.trans (by rw [mul_comm c, mul_assoc]; gcongr; exact (h x).2)⟩
theorem Within.map {p q : PMF α} (h : Within c p q) (f : α → β) : Within c (p.map f) (q.map f) := fun y =>
  ⟨map_le_map (fun x => (h x).1) f y, map_le_map (fun x => (h x).2) f y⟩
def massOf (p : PMF α) (E : α → Prop) : ℝ≥0∞ := ∑' y, if E y then p y else 0
theorem map_eq_massOf (φ : α → β) (X : PMF α) (w : β) : X.map φ w = massOf X (φ · = w) := by
  rw [PMF.map_apply, massOf]; exact tsum_congr fun x => by simp only [eq_comm]
theorem massOf_ne_top (p : PMF α) (E : α → Prop) : massOf p E ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.tsum_le_tsum fun y => by split_ifs <;> simp).trans_eq p.tsum_coe)
theorem massOf_ne_zero {p : PMF α} {E : α → Prop} (h : ∃ x, E x ∧ p x ≠ 0) : massOf p E ≠ 0 := fun z => by
  obtain ⟨x, hx, h0⟩ := h
  exact h0 (by simpa [hx] using ENNReal.tsum_eq_zero.1 z x)
theorem given_le {p q : PMF α} {E : α → Prop} (h : Within c p q) (hp : ∃ x, E x ∧ p x ≠ 0) (hq : ∃ x, E x ∧ q x ≠ 0) (x : α) :
    given p E x ≤ c ^ 2 * given q E x := by
  have m : massOf q E ≤ c * massOf p E := by
    rw [massOf, massOf, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun y => by split_ifs; exacts [(h y).2, zero_le]
  have i := inv_le_of m (massOf_ne_zero hq) (massOf_ne_top q E)
  rw [given_apply hp, given_apply hq]
  split_ifs
  · calc _ ≤ (c * (massOf q E)⁻¹) * (c * q x) := mul_le_mul' i (h x).1
      _ = _ := by rw [massOf]; ring
  · simp
theorem Within.given {p q : PMF α} {E : α → Prop} (h : Within c p q) (hq : ∃ x, E x ∧ q x ≠ 0) :
    Within (c ^ 2) (Common.given p E) (Common.given q E) := by
  have hp : ∃ x, E x ∧ p x ≠ 0 := let ⟨x, hx, h0⟩ := hq; ⟨x, hx, fun z => h0 (by simpa [z] using (h x).2)⟩
  exact fun x => ⟨given_le h hp hq x, given_le (Within.symm h) hq hp x⟩

section group
variable {P G : Type} [AddCommGroup P] [AddCommGroup G] (φ : P → G) (hφ : ∀ x y, φ (x + y) = φ x + φ y) {X : PMF P}
  (h0 : ∀ w, ∃ x, φ x = w ∧ X x ≠ 0) (flat : ∀ w w', X.map φ w ≤ e * X.map φ w')
include hφ h0 flat
theorem images_of (Γ : PMF P) (Y : Finset G) (h : Y.Nonempty) :
    Within e (given (X.bind fun x => Γ.map (x, ·)) fun z => φ (z.1 + z.2) ∈ Y)
      ((PMF.uniformOfFinset Y h).bind fun w => Γ.bind fun g => (given X (φ · = w - φ g)).map (·, g)) := by
  rintro ⟨x, g⟩
  obtain ⟨g₀, hg₀⟩ := Γ.support_nonempty
  obtain ⟨w₀, hw₀⟩ := id h
  obtain ⟨x₀, e₀, n₀⟩ := h0 (w₀ - φ g₀)
  have ex : ∃ z : P × P, φ (z.1 + z.2) ∈ Y ∧ (X.bind fun x => Γ.map (x, ·)) z ≠ 0 :=
    ⟨(x₀, g₀), by rw [hφ, e₀, sub_add_cancel]; exact hw₀, by rw [bind_pair_apply]; exact mul_ne_zero n₀ hg₀⟩
  set S := massOf (X.bind fun x => Γ.map (x, ·)) fun z => φ (z.1 + z.2) ∈ Y with hS
  have sum : S = ∑' b, Γ b * ∑ w ∈ Y, X.map φ (w - φ b) := by
    rw [hS, massOf, ENNReal.tsum_prod', ENNReal.tsum_comm]
    refine tsum_congr fun b => ?_
    simp only [bind_pair_apply, PMF.map_apply (f := φ)]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => ?_
    simp only [sub_eq_iff_eq_add, ← hφ, sum_ite_eq']
    split_ifs <;> simp [mul_comm]
  have c0 : (#Y : ℝ≥0∞) ≠ 0 := by exact_mod_cast (card_pos.2 h).ne'
  have up : S ≤ e * (#Y * X.map φ (φ x)) := by
    rw [sum]
    refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (sum_le_card_nsmul _ _ _ fun w _ => flat _ (φ x)) _).trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_right, Γ.tsum_coe, one_mul, nsmul_eq_mul]; ring
  have down : #Y * X.map φ (φ x) ≤ e * S := by
    rw [sum, ← ENNReal.tsum_mul_left, ← one_mul (_ * _), ← Γ.tsum_coe, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun b => ?_
    rw [mul_left_comm e, mul_sum, ← nsmul_eq_mul]
    exact mul_le_mul_right (card_nsmul_le_sum _ _ _ fun w _ => flat _ _) _
  have m0 : X.map φ (φ x) ≠ 0 := by rw [map_eq_massOf]; exact massOf_ne_zero (h0 _)
  have mt := PMF.apply_ne_top (X.map φ) (φ x)
  have R : ((PMF.uniformOfFinset Y h).bind fun w => Γ.bind fun g => (given X (φ · = w - φ g)).map (·, g)) (x, g) =
      (#Y * X.map φ (φ x))⁻¹ * if φ (x + g) ∈ Y then X x * Γ g else 0 := by
    have one : ∀ w, (Γ.bind fun g => (given X (φ · = w - φ g)).map (·, g)) (x, g) = Γ g * given X (φ · = w - φ g) x := fun w => by
      rw [PMF.bind_apply, tsum_eq_single g fun b hb => by rw [PMF.map_apply]; simp [Ne.symm hb]]
      exact congrArg _ (map_inj_apply (f := (·, g)) (fun _ _ h => congrArg Prod.fst h) _ x)
    rw [PMF.bind_apply, tsum_eq_single (φ (x + g)) fun w hw => by
      rw [one, given_apply (h0 _), if_neg fun z => hw (by rw [hφ, z, sub_add_cancel]), mul_zero, mul_zero, mul_zero]]
    rw [one, given_apply (h0 _), hφ, add_sub_cancel_right, if_pos rfl, PMF.uniformOfFinset_apply, map_eq_massOf,
      ENNReal.mul_inv (.inl c0) (.inl (ENNReal.natCast_ne_top _)), massOf]
    split_ifs <;> ring
  rw [R, given_apply ex, bind_pair_apply]
  dsimp only
  split_ifs
  · rw [← mul_assoc e, ← mul_assoc e]
    exact ⟨mul_le_mul_left (inv_le_of down (mul_ne_zero c0 m0) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) mt)) _,
      mul_le_mul_left (inv_le_of up (massOf_ne_zero ex) (massOf_ne_top _ _)) _⟩
  · simp
end group

theorem given_map {p : PMF α} (f : α → β) {E : β → Prop} (h : ∃ x, E (f x) ∧ p x ≠ 0) :
    (given p fun x => E (f x)).map f = given (p.map f) E := by
  ext y
  have h' : ∃ y, E y ∧ p.map f y ≠ 0 := let ⟨x, hx, h0⟩ := h
    ⟨f x, hx, (PMF.mem_support_iff _ _).1 ((PMF.mem_support_map_iff _ _ _).2 ⟨x, h0, rfl⟩)⟩
  have m : (∑' y, if E y then p.map f y else 0) = ∑' x, if E (f x) then p x else 0 := by
    have : ∀ y, (if E y then p.map f y else 0) = ∑' x, if y = f x then (if E (f x) then p x else 0) else 0 := fun y => by
      rw [PMF.map_apply]; split_ifs with e
      · exact tsum_congr fun x => by split_ifs <;> simp_all
      · exact (ENNReal.tsum_eq_zero.2 fun x => by split_ifs <;> simp_all).symm
    rw [tsum_congr this, ENNReal.tsum_comm]
    exact tsum_congr fun x => tsum_ite_eq _ _
  rw [given_apply h', m, PMF.map_apply, PMF.map_apply]
  simp only [given_apply h]
  split_ifs with e
  · rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun x => by split_ifs <;> simp_all
  · rw [mul_zero]; exact ENNReal.tsum_eq_zero.2 fun x => by split_ifs <;> simp_all

variable {s₁ s₂ ε u₁ u₂ : ℝ} {A : Mat} (hA : Smooth s₁ s₂ ε A) (h₁ : 0 < s₁) (h₂ : 0 < s₂) (e₀ : 0 ≤ ε) (e₁ : ε < 1)
  (l₁ : s₁ ^ 2 ≤ u₁) (l₂ : s₂ ^ 2 ≤ u₂) (m : RealPair)
theorem onto {t₁ t₂ : ℝ} (p₁ : 0 < t₁) (p₂ : 0 < t₂) (A : Mat) (m : RealPair) (w : Vec 8 Fq) :
    ∃ x, image A x = w ∧ gaussAt t₁ t₂ m x ≠ 0 := let ⟨x, hx⟩ := image_surjective A w; ⟨x, hx, gaussAt_ne_zero p₁ p₂ m x⟩
include hA h₁ h₂ e₀ e₁ l₁ l₂
theorem images (G : PMF Pair) (Y : Finset (Vec 8 Fq)) (h : Y.Nonempty) : let X := gaussAt √u₁ √u₂ m
    Within (.ofReal (Renyi.Resp.e1 ε)) (given (X.bind fun x => G.map (x, ·)) fun z => image A (z.1 + z.2) ∈ Y)
      ((PMF.uniformOfFinset Y h).bind fun w => G.bind fun g => (onCoset A X (w - image A g)).map (·, g)) := by
  refine images_of (image A) (image_add A) (onto (h₁.trans_le (le_sqrt_of_sq_le l₁)) (h₂.trans_le (le_sqrt_of_sq_le l₂)) A m)
    (fun w w' => ?_) G Y h
  have u : ∀ w, (gaussAt √u₁ √u₂ m).map (image A) w = ((gaussAt √u₁ √u₂ m).map ix).map (abar A) (vq w) := fun w => by
    rw [PMF.map_comp, ← map_inj_apply vq.injective, PMF.map_comp]; exact congrArg (PMF.map · _ _) (funext (vq_image A))
  rw [u, u]; exact flat_ratio hA h₁ h₂ e₀ e₁ l₁ l₂ m _ _
theorem cell (Y : Finset (Vec 8 Fq)) (h : Y.Nonempty) : Within (.ofReal (Renyi.Resp.e1 ε))
    (given (gaussAt √u₁ √u₂ m) (image A · ∈ Y)) ((PMF.uniformOfFinset Y h).bind (onCoset A (gaussAt √u₁ √u₂ m))) := by
  have I := Within.map (images hA h₁ h₂ e₀ e₁ l₁ l₂ m (PMF.pure 0) Y h) fun z => z.1 + z.2
  obtain ⟨w, hw⟩ := h
  obtain ⟨x, ex, n⟩ := onto (h₁.trans_le (le_sqrt_of_sq_le l₁)) (h₂.trans_le (le_sqrt_of_sq_le l₂)) A m w
  have z : image A 0 = 0 := by simpa using image_add A 0 0
  rw [given_map (fun z : Pair × Pair => z.1 + z.2) (E := (image A · ∈ Y))
    ⟨(x, 0), by simpa [ex] using hw, by rw [bind_pair_apply]; simpa using n⟩] at I
  have i : ∀ p : PMF Pair, p.map (fun x => x) = p := PMF.map_id
  simpa only [PMF.map_bind, PMF.pure_map, PMF.pure_bind, PMF.map_comp, Function.comp_def, add_zero, z, sub_zero, PMF.bind_pure,
    i] using I
theorem mixed {v₁ v₂ : ℝ} (m' : RealPair) (w : Vec 8 Fq) (a₁ : 72 ≤ u₁) (a₂ : 72 ≤ u₂) (b₁ : 72 ≤ v₁) (b₂ : 72 ≤ v₂) :
    Within (.ofReal (Renyi.Resp.e1 ε) * .ofReal (exp (2 ^ (-990 : ℤ))) ^ 2)
      ((gaussAt √v₁ √v₂ m').bind fun g => (onCoset A (gaussAt √u₁ √u₂ m) (w - image A g)).map (· + g))
      (onCoset A (gaussAt √(u₁ + v₁) √(u₂ + v₂) (m + m')) w) := by
  have p : ∀ {u : ℝ}, 72 ≤ u → 0 < √u := fun h => sqrt_pos.2 (by linarith)
  have I := Within.map (images hA h₁ h₂ e₀ e₁ l₁ l₂ m (gaussAt √v₁ √v₂ m') {w} (singleton_nonempty w)) fun z => z.1 + z.2
  obtain ⟨x, ex, n⟩ := onto (p a₁) (p a₂) A m w
  rw [given_map (fun z : Pair × Pair => z.1 + z.2) (E := (image A · ∈ ({w} : Finset _))) ⟨(x, 0), by simp [ex], by
    rw [bind_pair_apply]; exact mul_ne_zero n (gaussAt_ne_zero (p b₁) (p b₂) _ _)⟩] at I
  simp only [PMF.map_bind, uniform_single, PMF.pure_bind, PMF.map_comp, Function.comp_def, mem_singleton] at I
  exact Within.trans (Within.symm I) (Within.given (conv_near a₁ a₂ b₁ b₂ m m') (onto (p (by linarith)) (p (by linarith)) A _ w))
end Rime.Mldsa87.Constants
