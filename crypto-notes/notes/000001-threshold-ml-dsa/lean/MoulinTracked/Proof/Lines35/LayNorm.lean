import Mathlib

open Finset

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Lay

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma shift1 (u : F) (f : F → ℝ) : ∑ p, f (p + u) = ∑ p, f p := Equiv.sum_comp (Equiv.addRight u) f

lemma shift2 (u v : F) (f : F → F → ℝ) : ∑ p, ∑ q, f (p + u) (q + v) = ∑ p, ∑ q, f p q :=
  (sum_congr rfl fun p _ => shift1 v (f (p + u))).trans (shift1 u fun p => ∑ q, f p q)

lemma comm2 {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A] (f : X → Y → A → ℝ) :
    ∑ x, ∑ y, ∑ a, f x y a = ∑ a, ∑ x, ∑ y, f x y a := (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

lemma comm3 {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] (f : X → Y → Z → A → ℝ) :
    ∑ x, ∑ y, ∑ z, ∑ a, f x y z a = ∑ a, ∑ x, ∑ y, ∑ z, f x y z a := (sum_congr rfl fun _ _ => comm2 _).trans sum_comm

def sl (φ : F → F → ℝ) (σ j : F) : ℝ := ∑ b, φ b (j + σ * b)

lemma slopes {φ : F → F → ℝ} (h : ∑ b, ∑ c, φ b c = 0) : ∑ σ, ∑ j, sl φ σ j ^ 2 ≤ Fintype.card F * ∑ b, ∑ c, φ b c ^ 2 := by
  have e : ∀ b b', ∑ σ, ∑ j, φ b (j + σ * b) * φ b' (j + σ * b') ≤
      (if b = b' then Fintype.card F * ∑ c, φ b c ^ 2 else 0) + (∑ c, φ b c) * ∑ c, φ b' c := fun b b' => by
    split_ifs with hb
    · subst hb
      have : ∀ σ, ∑ j, φ b (j + σ * b) * φ b (j + σ * b) = ∑ c, φ b c * φ b c := fun σ => shift1 _ fun c => φ b c * φ b c
      simp only [this, sum_const, card_univ, nsmul_eq_mul, pow_two]
      exact le_add_of_nonneg_right (mul_self_nonneg _)
    · have inj : Function.Injective fun s : F × F => (s.2 + s.1 * b, s.2 + s.1 * b') := fun s t e => by
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        have : s.1 = t.1 := mul_right_cancel₀ (sub_ne_zero.2 hb) (by linear_combination e1 - e2)
        exact Prod.ext this (by rw [this] at e1; exact add_right_cancel e1)
      have := (Finite.injective_iff_bijective.1 inj).sum_comp fun s => φ b s.1 * φ b' s.2
      simp only [Fintype.sum_prod_type] at this
      rw [this, zero_add, sum_mul_sum]
  calc _ = ∑ b, ∑ b', ∑ σ, ∑ j, φ b (j + σ * b) * φ b' (j + σ * b') := by
        simp only [sl, pow_two, sum_mul_sum]
        exact (comm2 _).trans (sum_congr rfl fun b _ => comm2 _)
    _ ≤ _ := by
        refine (sum_le_sum fun b _ => sum_le_sum fun b' _ => e b b').trans (le_of_eq ?_)
        simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum, h, mul_zero, add_zero]

lemma cross {α α' : F} (h : α ≠ α') (φ φ' : F → F → ℝ) :
    ∑ x, ∑ p, ∑ q, φ (p - α * x) (q - α * α * x) * φ' (p - α' * x) (q - α' * α' * x) = ∑ j, sl φ (α + α') j * sl φ' (α + α') j := by
  have inj : Function.Injective fun s : F × F × F =>
      (s.2.2 - α * α * s.1 - (α + α') * (s.2.1 - α * s.1), s.2.1 - α * s.1, s.2.1 - α' * s.1) := fun s t e => by
    obtain ⟨e1, e⟩ := Prod.mk.inj e
    obtain ⟨e2, e3⟩ := Prod.mk.inj e
    have h1 : s.1 = t.1 := mul_left_cancel₀ (sub_ne_zero.2 h) (by linear_combination e3 - e2)
    have h2 : s.2.1 = t.2.1 := by linear_combination e2 + α * h1
    exact Prod.ext h1 (Prod.ext h2 (by linear_combination e1 + (α + α') * e2 + α * α * h1))
  have := (Finite.injective_iff_bijective.1 inj).sum_comp
    fun s => φ s.2.1 (s.1 + (α + α') * s.2.1) * φ' s.2.2 (s.1 + (α + α') * s.2.2)
  simp only [Fintype.sum_prod_type] at this
  simp only [sl, sum_mul_sum, ← this]
  refine sum_congr rfl fun x _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  congr 2 <;> ring

lemma sum_inj {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] {e : A → B} (he : Function.Injective e) {f : B → ℝ}
    (hf : ∀ b, 0 ≤ f b) : ∑ a, f (e a) ≤ ∑ b, f b := by
  rw [← sum_image (s := univ) (g := e) (f := f) fun _ _ _ _ h => he h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => hf b

variable {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] {d : A → F} {cx : X → F}

def nt (d : A → F) (ψ : A → F → F → ℝ) (x p q : F) : ℝ := ∑ a, ψ a (p - d a * x) (q - d a * d a * x)

theorem nt_le (hd : Function.Injective d) {ψ : A → F → F → ℝ} (h : ∀ a, ∑ b, ∑ c, ψ a b c = 0) :
    ∑ x, ∑ p, ∑ q, nt d ψ x p q ^ 2 ≤ 2 * Fintype.card F * ∑ a, ∑ b, ∑ c, ψ a b c ^ 2 := by
  let G : A → F → ℝ := fun a σ => ∑ j, sl (ψ a) σ j ^ 2
  have G0 : ∀ a σ, 0 ≤ G a σ := fun a σ => sum_nonneg fun _ _ => sq_nonneg _
  have e : ∀ a a', ∑ x, ∑ p, ∑ q, ψ a (p - d a * x) (q - d a * d a * x) * ψ a' (p - d a' * x) (q - d a' * d a' * x) ≤
      (if a = a' then Fintype.card F * ∑ b, ∑ c, ψ a b c ^ 2 else 0) + (G a (d a + d a') / 2 + G a' (d a' + d a) / 2) :=
    fun a a' => by
    split_ifs with ha
    · subst ha
      have : ∀ u v, ∑ p, ∑ q, ψ a (p + u) (q + v) * ψ a (p + u) (q + v) = ∑ p, ∑ q, ψ a p q * ψ a p q := fun u v =>
        shift2 u v fun b c => ψ a b c * ψ a b c
      simp only [sub_eq_add_neg, this, sum_const, card_univ, nsmul_eq_mul, pow_two]
      exact le_add_of_nonneg_right (by linarith [G0 a (d a + d a)])
    · rw [cross (fun e => ha (hd e)), zero_add, add_comm (d a'), ← add_div, ← sum_add_distrib, sum_div]
      exact sum_le_sum fun j _ => by nlinarith [sq_nonneg (sl (ψ a) (d a + d a') j - sl (ψ a') (d a + d a') j)]
  have s : ∀ a, ∑ a', G a (d a + d a') ≤ Fintype.card F * ∑ b, ∑ c, ψ a b c ^ 2 := fun a =>
    (sum_inj (e := fun a' => d a + d a') (fun _ _ e => hd (add_left_cancel e)) (G0 a)).trans (slopes (h a))
  calc _ = ∑ a, ∑ a', ∑ x, ∑ p, ∑ q, ψ a (p - d a * x) (q - d a * d a * x) * ψ a' (p - d a' * x) (q - d a' * d a' * x) := by
        simp only [nt, pow_two, sum_mul_sum]
        exact (comm3 _).trans (sum_congr rfl fun a _ => comm3 _)
    _ ≤ _ := by
        refine (sum_le_sum fun a _ => sum_le_sum fun a' _ => e a a').trans ?_
        simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← sum_div]
        rw [sum_comm (f := fun a a' => G a' (d a' + d a)), add_halves, two_mul, add_mul, mul_sum]
        exact add_le_add le_rfl (sum_le_sum fun a _ => s a)

theorem pure_le (hd : Function.Injective d) (hx : Function.Injective cx) (τ : A → Prop) [DecidablePred τ] {v0 v1 : X → ℝ}
    {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hv : ∀ x s t, (v0 x * s + v1 x * t) ^ 2 ≤ a * (s + t) ^ 2 + b * (s ^ 2 + t ^ 2))
    {y : X → F → F → ℝ} (hy : ∀ x, ∑ p, ∑ q, y x p q = 0) :
    ∑ i, ∑ p, ∑ q, (∑ x, (if τ i then v0 x else v1 x) * y x (p + d i * cx x) (q + d i * d i * cx x)) ^ 2 ≤
      2 * Fintype.card F * (a + b) * ∑ x, ∑ p, ∑ q, y x p q ^ 2 := by
  set ψ : A → F → F → ℝ := fun i p q => ∑ x, (if τ i then v0 x else v1 x) * y x (p + d i * cx x) (q + d i * d i * cx x) with hψ
  let ψ0 : A → F → F → ℝ := fun i p q => if τ i then ψ i p q else 0
  let ψ1 : A → F → F → ℝ := fun i p q => if τ i then 0 else ψ i p q
  have z : ∀ i, ∑ p, ∑ q, ψ i p q = 0 := fun i => by
    simp only [hψ]
    rw [comm2]
    exact sum_eq_zero fun x _ => by simp only [← mul_sum]; rw [shift2 _ _ (y x), hy, mul_zero]
  have z0 : ∀ i, ∑ p, ∑ q, ψ0 i p q = 0 := fun i => by by_cases h : τ i <;> simp [ψ0, h, z]
  have z1 : ∀ i, ∑ p, ∑ q, ψ1 i p q = 0 := fun i => by by_cases h : τ i <;> simp [ψ1, h, z]
  set Y := ∑ i, ∑ p, ∑ q, ψ i p q ^ 2 with hY
  let T : X × F × F → ℝ := fun s => v0 s.1 * nt d ψ0 (cx s.1) s.2.1 s.2.2 + v1 s.1 * nt d ψ1 (cx s.1) s.2.1 s.2.2
  have dual : Y = ∑ s, T s * y s.1 s.2.1 s.2.2 := by
    have e1 : ∀ i, ∑ p, ∑ q, ψ i p q ^ 2 = ∑ x, ∑ p, ∑ q,
        (if τ i then v0 x else v1 x) * ψ i (p - d i * cx x) (q - d i * d i * cx x) * y x p q := fun i => by
      refine Eq.trans ?_ (sum_congr rfl fun x _ => shift2 (d i * cx x) (d i * d i * cx x) fun p q =>
        (if τ i then v0 x else v1 x) * ψ i (p - d i * cx x) (q - d i * d i * cx x) * y x p q)
      simp only [add_sub_cancel_right]
      refine Eq.trans (sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_) (comm2 _)
      rw [pow_two]
      nth_rewrite 2 [hψ]
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    rw [hY, sum_congr rfl fun i _ => e1 i, ← comm3]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    simp only [T, nt, mul_sum, ← sum_add_distrib, sum_mul, ψ0, ψ1]
    exact sum_congr rfl fun i _ => by split_ifs <;> ring
  have pl : ∀ φ : A → F → F → ℝ, (∀ i, ∑ p, ∑ q, φ i p q = 0) → ∑ x, ∑ p, ∑ q, nt d φ (cx x) p q ^ 2 ≤
      2 * Fintype.card F * ∑ i, ∑ p, ∑ q, φ i p q ^ 2 := fun φ h =>
    (sum_inj (f := fun x => ∑ p, ∑ q, nt d φ x p q ^ 2) hx fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans
      (nt_le hd h)
  have hT : ∑ s, T s ^ 2 ≤ 2 * Fintype.card F * (a + b) * Y := by
    have e1 : ∀ x p q, nt d ψ0 x p q + nt d ψ1 x p q = nt d ψ x p q := fun x p q => by
      simp only [nt, ← sum_add_distrib, ψ0, ψ1]
      exact sum_congr rfl fun i _ => by split_ifs <;> ring
    have e2 : ∑ i, ∑ p, ∑ q, ψ0 i p q ^ 2 + ∑ i, ∑ p, ∑ q, ψ1 i p q ^ 2 = Y := by
      simp only [hY, ← sum_add_distrib, ψ0, ψ1]
      exact sum_congr rfl fun i _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> ring
    refine (sum_le_sum fun s _ => hv _ _ _).trans ?_
    simp only [e1, Fintype.sum_prod_type, sum_add_distrib, ← mul_sum]
    have k0 := mul_le_mul_of_nonneg_left (pl ψ z) a0
    have k1 := mul_le_mul_of_nonneg_left (add_le_add (pl ψ0 z0) (pl ψ1 z1)) b0
    rw [← mul_add (2 * (Fintype.card F : ℝ)), e2] at k1
    rw [← hY] at k0
    linarith
  have cs := sum_mul_sq_le_sq_mul_sq univ T fun s => y s.1 s.2.1 s.2.2
  rw [← dual] at cs
  simp only [Fintype.sum_prod_type (f := fun s : X × F × F => y s.1 s.2.1 s.2.2 ^ 2),
    Fintype.sum_prod_type (f := fun s : F × F => y _ s.1 s.2 ^ 2)] at cs
  have Y0 : 0 ≤ Y := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have y0 : 0 ≤ ∑ x, ∑ p, ∑ q, y x p q ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rcases Y0.eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_left ((pow_two Y).symm.le.trans (cs.trans ((mul_le_mul_of_nonneg_right hT y0).trans_eq (by ring)))) h

theorem plane_le {v0 v1 g φ : X → ℝ} {m n0 n1 η C R : ℝ} (hm : ∑ x, g x * g x = m) (m0 : 0 < m) (h0 : ∑ x, v0 x * g x = 1)
    (h1 : ∑ x, v1 x * g x = 1) (p0 : 0 ≤ n0) (p1 : 0 ≤ n1) (η0 : 0 < η)
    (hC : n0 * ∑ x, (v0 x - g x / m) ^ 2 + n1 * ∑ x, (v1 x - g x / m) ^ 2 ≤ C)
    (hR : ∑ x, (n0 * (v0 x - g x / m) + n1 * (v1 x - g x / m)) ^ 2 ≤ R) :
    n0 * (∑ x, v0 x * φ x) ^ 2 + n1 * (∑ x, v1 x * φ x) ^ 2 ≤
      (n0 + n1 + R / η) * ((∑ x, g x * φ x) / m) ^ 2 + (C + η) * (∑ x, φ x ^ 2 - (∑ x, g x * φ x) ^ 2 / m) := by
  set σ := (∑ x, g x * φ x) / m with hσ
  have s : ∑ x, g x * φ x = σ * m := by rw [hσ]; field_simp
  have e : ∀ v : X → ℝ, ∑ x, v x * g x = 1 → ∑ x, v x * φ x = σ + ∑ x, (v x - g x / m) * (φ x - σ * g x) := fun v hv => by
    rw [sum_congr rfl (f := fun x => (v x - g x / m) * (φ x - σ * g x))
      (g := fun x => v x * φ x - σ * (v x * g x) - g x * φ x / m + σ / m * (g x * g x)) fun x _ => by ring]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div, hv, hm, s]
    field_simp; ring
  have eY : ∑ x, φ x ^ 2 - (∑ x, g x * φ x) ^ 2 / m = ∑ x, (φ x - σ * g x) ^ 2 := by
    rw [sum_congr rfl (f := fun x => (φ x - σ * g x) ^ 2) (g := fun x => φ x ^ 2 - 2 * σ * (g x * φ x) + σ ^ 2 * (g x * g x))
      fun x _ => by ring]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hm, s]
    field_simp; ring
  rw [e v0 h0, e v1 h1, eY]
  have c0 := sum_mul_sq_le_sq_mul_sq univ (fun x => v0 x - g x / m) fun x => φ x - σ * g x
  have c1 := sum_mul_sq_le_sq_mul_sq univ (fun x => v1 x - g x / m) fun x => φ x - σ * g x
  have c2 := sum_mul_sq_le_sq_mul_sq univ (fun x => n0 * (v0 x - g x / m) + n1 * (v1 x - g x / m)) fun x => φ x - σ * g x
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum] at c2
  have Y0 : 0 ≤ ∑ x, (φ x - σ * g x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  replace c2 := c2.trans (mul_le_mul_of_nonneg_right hR Y0)
  have R0 : 0 ≤ R := (sum_nonneg fun _ _ => sq_nonneg _).trans hR
  have k := mul_le_mul_of_nonneg_right hC Y0
  generalize ∑ x, (φ x - σ * g x) ^ 2 = Y at *
  generalize ∑ x, (v0 x - g x / m) * (φ x - σ * g x) = u0 at *
  generalize ∑ x, (v1 x - g x / m) * (φ x - σ * g x) = u1 at *
  have am : 2 * σ * (n0 * u0 + n1 * u1) ≤ R / η * σ ^ 2 + η * Y := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have e1 : R / η * σ ^ 2 * (η * Y) = σ ^ 2 * (R * Y) := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left c2 (sq_nonneg σ), sq_nonneg (R / η * σ ^ 2 - η * Y)]
  nlinarith [mul_le_mul_of_nonneg_left c0 p0, mul_le_mul_of_nonneg_left c1 p1]

lemma psd {a b A T : ℝ} (h1 : a ^ 2 ≤ T) (h2 : b ^ 2 ≤ T) (h3 : (A - a * b) ^ 2 ≤ (T - a ^ 2) * (T - b ^ 2)) (s t : ℝ) :
    (a * s + b * t) ^ 2 ≤ A * (s + t) ^ 2 + (T - A) * (s ^ 2 + t ^ 2) := by
  have : 0 ≤ (T - a ^ 2) * s ^ 2 + 2 * (A - a * b) * s * t + (T - b ^ 2) * t ^ 2 := by
    rcases (sub_nonneg.2 h1).eq_or_lt with h | h
    · rw [← h, zero_mul] at h3
      rw [← h, pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h3 (sq_nonneg _))]
      have := mul_nonneg (sub_nonneg.2 h2) (sq_nonneg t)
      linarith
    · refine nonneg_of_mul_nonneg_right ?_ h
      nlinarith [sq_nonneg ((T - a ^ 2) * s + (A - a * b) * t), mul_nonneg (sub_nonneg.2 h3) (sq_nonneg t)]
  nlinarith

theorem norm_le (hd : Function.Injective d) (hx : Function.Injective cx) (τ : A → Prop) [DecidablePred τ] {v0 v1 g : X → ℝ}
    {a b m n0 n1 η C R ξ μ : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (hv : ∀ x s t, (v0 x * s + v1 x * t) ^ 2 ≤ a * (s + t) ^ 2 + b * (s ^ 2 + t ^ 2))
    (hm : ∑ x, g x * g x = m) (m0 : 0 < m) (h0 : ∑ x, v0 x * g x = 1) (h1 : ∑ x, v1 x * g x = 1)
    (e0 : ((univ.filter τ).card : ℝ) = n0) (e1 : ((univ.filter fun i => ¬ τ i).card : ℝ) = n1) (η0 : 0 < η)
    (hC : n0 * ∑ x, (v0 x - g x / m) ^ 2 + n1 * ∑ x, (v1 x - g x / m) ^ 2 ≤ C)
    (hR : ∑ x, (n0 * (v0 x - g x / m) + n1 * (v1 x - g x / m)) ^ 2 ≤ R)
    (k1 : 2 * Fintype.card F * (a + b) ≤ μ) (k2 : C + η ≤ μ) (k3 : (n0 + n1 + R / η) / m ≤ ξ) (z : X → F → F → ℝ) :
    ∑ i, ∑ p, ∑ q, (∑ x, (if τ i then v0 x else v1 x) * z x (p + d i * cx x) (q + d i * d i * cx x)) ^ 2 ≤
      ξ * ((∑ x, g x * ∑ p, ∑ q, z x p q) ^ 2 / (m * Fintype.card F ^ 2)) +
        μ * (∑ x, ∑ p, ∑ q, z x p q ^ 2 - (∑ x, g x * ∑ p, ∑ q, z x p q) ^ 2 / (m * Fintype.card F ^ 2)) := by
  have Q0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  set Q : ℝ := (Fintype.card F : ℝ) with hQ
  obtain ⟨φ, hφ⟩ : ∃ φ : X → ℝ, ∀ x, ∑ p, ∑ q, z x p q = Q ^ 2 * φ x := ⟨fun x => (∑ p, ∑ q, z x p q) / Q ^ 2, fun x => by field_simp⟩
  obtain ⟨y, rfl⟩ : ∃ y : X → F → F → ℝ, z = fun x p q => φ x + y x p q := ⟨fun x p q => z x p q - φ x, by funext x p q; ring⟩
  have sq : ∀ (u : ℝ) (f : F → F → ℝ), ∑ p, ∑ q, f p q = 0 → ∑ p, ∑ q, (u + f p q) ^ 2 = Q ^ 2 * u ^ 2 + ∑ p, ∑ q, f p q ^ 2 :=
    fun u f hf => by
      simp only [add_sq, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hf, ← hQ]; ring
  have hy : ∀ x, ∑ p, ∑ q, y x p q = 0 := fun x => by
    have := hφ x
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hQ] at this
    linarith
  have k := pure_le hd hx τ a0 b0 hv hy
  rw [← hQ] at k
  dsimp only at hφ
  have pl := plane_le (φ := φ) hm m0 h0 h1 (e0 ▸ Nat.cast_nonneg _) (e1 ▸ Nat.cast_nonneg _) η0 hC hR
  have s1 : ∀ i, ∑ p, ∑ q, (∑ x, (if τ i then v0 x else v1 x) * (φ x + y x (p + d i * cx x) (q + d i * d i * cx x))) ^ 2 =
      Q ^ 2 * (if τ i then (∑ x, v0 x * φ x) ^ 2 else (∑ x, v1 x * φ x) ^ 2) +
        ∑ p, ∑ q, (∑ x, (if τ i then v0 x else v1 x) * y x (p + d i * cx x) (q + d i * d i * cx x)) ^ 2 := fun i => by
    simp only [mul_add, sum_add_distrib]
    rw [sq _ _ (by
      rw [comm2]
      exact sum_eq_zero fun x _ => by simp only [← mul_sum]; rw [shift2 _ _ (y x), hy, mul_zero])]
    split_ifs <;> rfl
  have cs : (∑ x, g x * φ x) ^ 2 / m ≤ ∑ x, φ x ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq univ g φ
    simp only [pow_two (g _), hm] at this
    rwa [div_le_iff₀' m0]
  have y0 : 0 ≤ ∑ x, ∑ p, ∑ q, y x p q ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  simp only [s1, hφ, sq _ _ (hy _)]
  simp only [sum_add_distrib, ← mul_sum, sum_ite, sum_const, nsmul_eq_mul, e0, e1, mul_left_comm (g _)]
  generalize ∑ x, g x * φ x = s at *
  have j1 := mul_le_mul_of_nonneg_right k1 y0
  have j2 := mul_le_mul_of_nonneg_right k2 (sub_nonneg.2 cs)
  have j3 := mul_le_mul_of_nonneg_right k3 (show 0 ≤ s ^ 2 / m by positivity)
  have j4 : (Q ^ 2 * s) ^ 2 / (m * Q ^ 2) = Q ^ 2 * (s ^ 2 / m) := by field_simp
  have j5 : (n0 + n1 + R / η) * (s / m) ^ 2 = (n0 + n1 + R / η) / m * (s ^ 2 / m) := by field_simp
  rw [j5] at pl
  rw [j4]
  nlinarith [mul_le_mul_of_nonneg_left (pl.trans (add_le_add j3 j2)) (sq_nonneg Q)]

end MoulinTracked.Proof.Lines35.Lay
