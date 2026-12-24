import Mathlib
/-! The shift lemma, its blinder form, an example showing that a marginal hypothesis does not suffice,
and the leftover-hash chi^2 bound for a universal digest family B. -/
open Finset
namespace ShiftedCoins
noncomputable section
open Classical

/-- total variation distance of two weight functions on a finite type -/
def TV {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ := (1/2) * ∑ a, |p a - q a|
/-- law of f(a), a ~ p -/
def push {A B : Type*} [Fintype A] (f : A → B) (p : A → ℝ) (b : B) : ℝ :=
  ∑ a, if f a = b then p a else 0
/-- uniform weight -/
def unif (A : Type*) [Fintype A] : ℝ := 1 / (Fintype.card A : ℝ)

section shift
variable {Ω F : Type*} [AddGroup F] {n : ℕ}
/-- H i sees omega and the coins before i; it is an arbitrary function. -/
abbrev Hash (Ω F : Type*) (n : ℕ) := (i : Fin n) → Ω → ({j : Fin n // j < i} → F) → F

def coins (H : Hash Ω F n) (ω : Ω) (sg : Fin n → F) (i : Fin n) : F :=
  H i ω (fun j => coins H ω sg j.1) + sg i
termination_by i.val
decreasing_by exact j.2

lemma coins_eq (H : Hash Ω F n) (ω : Ω) (sg : Fin n → F) (i : Fin n) :
    coins H ω sg i = H i ω (fun j => coins H ω sg j.1) + sg i := by rw [coins]

def unshift (H : Hash Ω F n) (ω : Ω) (c : Fin n → F) (i : Fin n) : F :=
  -H i ω (fun j => c j.1) + c i

lemma unshift_coins (H : Hash Ω F n) (ω : Ω) (sg : Fin n → F) :
    unshift H ω (coins H ω sg) = sg := by
  funext i; unfold unshift; rw [coins_eq H ω sg i]; simp

lemma coins_unshift (H : Hash Ω F n) (ω : Ω) (c : Fin n → F) :
    coins H ω (unshift H ω c) = c := by
  have : ∀ k : ℕ, ∀ i : Fin n, i.val < k → coins H ω (unshift H ω c) i = c i := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      rw [coins_eq]
      have : (fun j : {j : Fin n // j < i} => coins H ω (unshift H ω c) j.1) = fun j => c j.1 := by
        funext j; apply ih; have := j.2; rw [Fin.lt_def] at this; omega
      rw [this]; simp [unshift]
  funext i; exact this _ i (Nat.lt_succ_self _)

/-- (omega, sg) -> (omega, coins) is a bijection, for every H. -/
def shiftEquiv (H : Hash Ω F n) : Ω × (Fin n → F) ≃ Ω × (Fin n → F) where
  toFun x := (x.1, coins H x.1 x.2)
  invFun y := (y.1, unshift H y.1 y.2)
  left_inv x := by simp [unshift_coins]
  right_inv y := by simp [coins_unshift]

lemma push_equiv {A B : Type*} [Fintype A] (e : A ≃ B) (p : A → ℝ) (a : A) :
    push e p (e a) = p a := by
  simp [push]

variable [Fintype Ω] [Fintype F]

/-- **Shift lemma.** mu any joint law of (omega, sg), nu any law of omega: the distance of
(omega, coins) from nu x uniform EQUALS that of (omega, sg). -/
theorem shift_tv_eq (H : Hash Ω F n) (μ : Ω × (Fin n → F) → ℝ) (ν : Ω → ℝ) :
    TV (push (fun x => (x.1, coins H x.1 x.2)) μ) (fun y => ν y.1 * unif (Fin n → F))
      = TV μ (fun x => ν x.1 * unif (Fin n → F)) := by
  unfold TV
  congr 1
  rw [← Equiv.sum_comp (shiftEquiv H)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := push_equiv (shiftEquiv H) μ x
  congr 2

end shift

lemma push_comp {A B C : Type*} [Fintype A] [Fintype B] (f : A → B) (g : B → C) (p : A → ℝ) :
    push (fun a => g (f a)) p = push g (push f p) := by
  funext c
  unfold push
  have : ∀ b, (if g b = c then ∑ a, if f a = b then p a else 0 else 0)
      = ∑ a, if f a = b then (if g (f a) = c then p a else 0) else 0 := by
    intro b
    split_ifs with h
    · refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h1 h2 <;> simp_all
    · symm; refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with h1 h2 <;> simp_all
  simp only [this]
  rw [Finset.sum_comm]
  simp

section blinder
variable {Y Tp R F : Type*} [AddGroup F] [Fintype Y] [Fintype Tp] [Fintype R] [Fintype F] {n : ℕ}

/-- law of (h1, sg) for fixed tape t: sg uniform, rho ~ wR independent, h1 = f sg rho t -/
def lawHS (f : (Fin n → F) → R → Tp → Y) (wR : R → ℝ) (t : Tp) : Y × (Fin n → F) → ℝ :=
  push (fun x : (Fin n → F) × R => (f x.1 x.2 t, x.1)) (fun x => unif (Fin n → F) * wR x.2)

/-- **Shift lemma, the blinder form.** tape t ~ wT, sg uniform, rho ~ wR, independent;
h1 = f(sg, rho, t); rho enters h1 only; H reads (h1, t, earlier coins).
Distance of (h1, t, coins) from wT(t) kap_t(h1) x uniform = average over t of the distance of
(h1, sg) from kap_t x uniform. -/
theorem shift_blinder (f : (Fin n → F) → R → Tp → Y) (wT : Tp → ℝ) (hT : ∀ t, 0 ≤ wT t)
    (wR : R → ℝ) (κ : Tp → Y → ℝ) (H : Hash (Y × Tp) F n) :
    TV (push (fun x : Tp × (Fin n → F) × R =>
          ((f x.2.1 x.2.2 x.1, x.1), coins H (f x.2.1 x.2.2 x.1, x.1) x.2.1))
          (fun x => wT x.1 * (unif (Fin n → F) * wR x.2.2)))
       (fun y => (wT y.1.2 * κ y.1.2 y.1.1) * unif (Fin n → F))
      = ∑ t, wT t * TV (lawHS f wR t) (fun x => κ t x.1 * unif (Fin n → F)) := by
  have h1 := push_comp (fun x : Tp × (Fin n → F) × R => ((f x.2.1 x.2.2 x.1, x.1), x.2.1))
    (fun y : (Y × Tp) × (Fin n → F) => (y.1, coins H y.1 y.2))
    (fun x => wT x.1 * (unif (Fin n → F) * wR x.2.2))
  simp only at h1
  rw [h1]
  have h2 := shift_tv_eq H (push (fun x : Tp × (Fin n → F) × R => ((f x.2.1 x.2.2 x.1, x.1), x.2.1))
    (fun x => wT x.1 * (unif (Fin n → F) * wR x.2.2))) (fun y => wT y.2 * κ y.2 y.1)
  simp only at h2
  rw [h2]
  have h3 : ∀ y t s, push (fun x : Tp × (Fin n → F) × R => ((f x.2.1 x.2.2 x.1, x.1), x.2.1))
    (fun x => wT x.1 * (unif (Fin n → F) * wR x.2.2)) ((y, t), s) = wT t * lawHS f wR t (y, s) := by
    intro y t s
    unfold lawHS push
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Prod.mk.injEq, and_true]
      split_ifs <;> simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [hb]
    · simp
  unfold TV
  simp only [Fintype.sum_prod_type, h3, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun s _ => ?_
  rw [show wT t * lawHS f wR t (y, s) - wT t * κ t y * unif (Fin n → F)
      = wT t * (lawHS f wR t (y, s) - κ t y * unif (Fin n → F)) by ring, abs_mul,
      abs_of_nonneg (hT t)]
  ring

theorem shift_blinder_le (f : (Fin n → F) → R → Tp → Y) (wT : Tp → ℝ) (hT : ∀ t, 0 ≤ wT t)
    (hs : ∑ t, wT t = 1) (wR : R → ℝ) (κ : Tp → Y → ℝ) (H : Hash (Y × Tp) F n) (e : ℝ)
    (he : ∀ t, TV (lawHS f wR t) (fun x => κ t x.1 * unif (Fin n → F)) ≤ e) :
    TV (push (fun x : Tp × (Fin n → F) × R =>
          ((f x.2.1 x.2.2 x.1, x.1), coins H (f x.2.1 x.2.2 x.1, x.1) x.2.1))
          (fun x => wT x.1 * (unif (Fin n → F) * wR x.2.2)))
       (fun y => (wT y.1.2 * κ y.1.2 y.1.1) * unif (Fin n → F)) ≤ e := by
  rw [shift_blinder f wT hT]
  calc _ ≤ ∑ t, wT t * e := Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (he t) (hT t)
    _ = e := by rw [← Finset.sum_mul, hs, one_mul]
end blinder

/-! A marginal hypothesis does not suffice: sg, t uniform bits, h1 = sg + t (t = the blinder,
counted as other tape), one coin c = H(h1,t) + sg with H = 0. -/
section counter
abbrev B2 := ZMod 2
/-- (h1, sg) is EXACTLY uniform x uniform -/
theorem counter_hyp : TV (push (fun x : B2 × B2 => (x.1 + x.2, x.1)) (fun _ => 1/4))
    (fun _ => (1/2) * (1/2)) = 0 := by
  have e : ∀ y, push (fun x : B2 × B2 => (x.1 + x.2, x.1)) (fun _ => (1/4:ℝ)) y = 1/4 := by
    rintro ⟨a, b⟩
    unfold push
    rw [Finset.sum_eq_single (b, a - b)]
    · simp
    · rintro ⟨c, d⟩ _ h
      rw [if_neg]
      simp only [Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩
      simp at h
    · simp
  simp only [TV, e]; norm_num
/-- but ((h1,t), coin) is at distance >= 1/2 from nu x uniform for EVERY law nu -/
theorem counter_concl (ν : B2 × B2 → ℝ) :
    1/2 ≤ TV (push (fun x : B2 × B2 => ((x.1 + x.2, x.2), (0 : B2) + x.1)) (fun _ => 1/4))
      (fun y => ν y.1 * (1/2)) := by
  have e : ∀ a t c : B2, push (fun x : B2 × B2 => ((x.1 + x.2, x.2), (0 : B2) + x.1))
      (fun _ => (1/4:ℝ)) ((a, t), c) = if c = a - t then 1/4 else 0 := by
    intro a t c
    unfold push
    rw [Finset.sum_eq_single (a - t, t)]
    · simp [eq_comm]
    · rintro ⟨c, d⟩ _ h
      rw [if_neg]
      simp only [Prod.mk.injEq]
      rintro ⟨⟨rfl, rfl⟩, _⟩
      simp at h
    · simp
  have k : ∀ a t : B2, (1/4:ℝ) ≤ ∑ c : B2, |(if c = a - t then (1/4:ℝ) else 0) - ν (a,t) * (1/2)| := by
    intro a t
    have hu : (univ : Finset B2) = {a - t, a - t + 1} := by
      generalize a - t = u; revert u; decide
    have hne : a - t ≠ a - t + 1 := by simp
    rw [hu, Finset.sum_pair hne, if_pos rfl, if_neg hne.symm]
    have h1 := le_abs_self (1/4 - ν (a,t) * (1/2))
    have h2 := neg_le_abs (0 - ν (a,t) * (1/2))
    linarith
  unfold TV
  simp only [Fintype.sum_prod_type, e]
  have : ∑ a : B2, ∑ t : B2, (1/4:ℝ) ≤ _ :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun t _ => k a t
  simp [ZMod.card] at this ⊢
  linarith
end counter

section lhl
variable {K M R Y : Type*} [Fintype K] [Nonempty K] [Fintype M] [Fintype R] [Fintype Y] [Nonempty Y]
/-- chi^2 of a law p against uniform -/
def chi2 (p : Y → ℝ) : ℝ := ∑ y, (p y - unif Y)^2 / unif Y

lemma chi2_eq (p : Y → ℝ) (hs : ∑ y, p y = 1) :
    chi2 p = Fintype.card Y * ∑ y, p y ^ 2 - 1 := by
  have hc : (Fintype.card Y : ℝ) ≠ 0 := by simp
  have : ∀ y, (p y - unif Y)^2 / unif Y
      = Fintype.card Y * p y ^ 2 - 2 * p y + 1 / Fintype.card Y := by
    intro y; unfold unif; field_simp; ring
  simp only [chi2, this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  simp [hc]; ring

lemma chi2_nonneg (p : Y → ℝ) : 0 ≤ chi2 p :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by unfold unif; positivity)

/-- TV <= sqrt(chi^2)/2 -/
lemma TV_le_chi2 (p : Y → ℝ) : TV p (fun _ => unif Y) ≤ (1/2) * Real.sqrt (chi2 p) := by
  unfold TV
  gcongr
  apply Real.le_sqrt_of_sq_le
  have hc : (0:ℝ) < Fintype.card Y := by simp [Fintype.card_pos]
  have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun y => |p y - unif Y|)
  refine this.trans (le_of_eq ?_)
  unfold chi2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sq_abs]; simp [unif]; ring

lemma push_sum {A : Type*} [Fintype A] (f : A → Y) (p : A → ℝ) : ∑ y, push f p y = ∑ a, p a := by
  unfold push; rw [Finset.sum_comm]; simp

lemma push_sq (f : R → Y) (w : R → ℝ) :
    ∑ y, push f w y ^ 2 = ∑ a, ∑ b, if f a = f b then w a * w b else 0 := by
  unfold push
  simp only [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · by_cases h : f a = f b
    · simp [h]
    · simp [h, Ne.symm h]
  · intro y _ hy; simp [Ne.symm hy]
  · simp

/-- Leftover hashing: B universal over a uniform key k; E_k chi^2(B k rho) <= |Y| CP(w). -/
theorem lhl (B : K → R → Y) (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (hs : ∑ r, w r = 1)
    (hU : ∀ a b, a ≠ b → ∑ k, (if B k a = B k b then unif K else 0) ≤ unif Y) :
    ∑ k, unif K * chi2 (push (B k) w) ≤ Fintype.card Y * ∑ r, w r ^ 2 := by
  have hcY : (0:ℝ) < Fintype.card Y := by simp [Fintype.card_pos]
  have hcK : (Fintype.card K : ℝ) ≠ 0 := by simp
  have hK : ∑ _k : K, unif K = 1 := by simp [unif, hcK]
  have hK0 : 0 ≤ unif K := by unfold unif; positivity
  have hY0 : 0 ≤ unif Y := by unfold unif; positivity
  have h1 : ∑ k, unif K * ∑ y, push (B k) w y ^ 2 ≤ ∑ r, w r ^ 2 + unif Y := by
    simp only [push_sq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∑ r, w r ^ 2 + unif Y = ∑ a, ∑ b, ((if a = b then w a * w b else 0) + w a * w b * unif Y) := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs]
      simp [sq, hs]
    rw [this]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ => ?_
    have hab := mul_nonneg (hw a) (hw b)
    have e : ∑ k, unif K * (if B k a = B k b then w a * w b else 0)
        = w a * w b * ∑ k, (if B k a = B k b then unif K else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [e]
    by_cases h : a = b
    · subst h
      simp only [if_true, hK]
      nlinarith [mul_nonneg hab hY0]
    · simp only [h, if_false, zero_add]
      exact mul_le_mul_of_nonneg_left (hU a b h) hab
  have h2 : ∀ k, chi2 (push (B k) w) = Fintype.card Y * ∑ y, push (B k) w y ^ 2 - 1 :=
    fun k => chi2_eq _ (by rw [push_sum, hs])
  simp only [h2, mul_sub, Finset.sum_sub_distrib, mul_one, hK]
  have h3 : ∑ k, unif K * (Fintype.card Y * ∑ y, push (B k) w y ^ 2)
      = Fintype.card Y * ∑ k, unif K * ∑ y, push (B k) w y ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left h1 hcY.le
  have h5 : (Fintype.card Y : ℝ) * unif Y = 1 := by unfold unif; field_simp
  nlinarith

/-- Markov over the key. -/
theorem lhl_markov (B : K → R → Y) (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (hs : ∑ r, w r = 1)
    (hU : ∀ a b, a ≠ b → ∑ k, (if B k a = B k b then unif K else 0) ≤ unif Y)
    (δ : ℝ) (hδ : 0 < δ) :
    ∑ k, (if δ < chi2 (push (B k) w) then unif K else 0) ≤ Fintype.card Y * (∑ r, w r ^ 2) / δ := by
  rw [le_div_iff₀ hδ]
  refine le_trans ?_ (lhl B w hw hs hU)
  rw [Finset.sum_mul]
  have hK0 : 0 ≤ unif K := by unfold unif; positivity
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h.le hK0
  · simpa using mul_nonneg hK0 (chi2_nonneg _)

/-- For additive B (h = B1 m + B2 rho) chi^2 does not depend on the message m:
one good key serves every message, hence every sg and tape. -/
theorem chi2_shift [AddGroup Y] (g : R → Y) (w : R → ℝ) (m : Y) :
    chi2 (push (fun r => m + g r) w) = chi2 (push g w) := by
  unfold chi2
  rw [← Equiv.sum_comp (Equiv.addLeft m)]
  simp [push]

/-- Glue: h1 = a(sg,t) + g(rho) with chi^2(g rho) <= delta: hypothesis of shift_blinder_le
holds with kap = uniform and e = sqrt(delta)/2. -/
theorem lawHS_close {Tp F : Type*} [Fintype F] [Nonempty F] {n : ℕ} [AddGroup Y]
    (a : (Fin n → F) → Tp → Y) (g : R → Y) (w : R → ℝ) (δ : ℝ) (h : chi2 (push g w) ≤ δ) (t : Tp) :
    TV (lawHS (fun s r t => a s t + g r) w t) (fun _ => unif Y * unif (Fin n → F))
      ≤ (1/2) * Real.sqrt δ := by
  have hu : 0 ≤ unif (Fin n → F) := by unfold unif; positivity
  have hu1 : ∑ _s : Fin n → F, unif (Fin n → F) = 1 := by
    have : (Fintype.card (Fin n → F) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold unif; rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; field_simp
  have e : ∀ y s, lawHS (fun s r t => a s t + g r) w t (y, s)
      = unif (Fin n → F) * push (fun r => a s t + g r) w y := by
    intro y s
    unfold lawHS push
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Prod.mk.injEq, and_true]
      split_ifs <;> simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [hb]
    · simp
  have hs : ∀ s, TV (push (fun r => a s t + g r) w) (fun _ => unif Y) ≤ (1/2) * Real.sqrt δ := by
    intro s
    refine (TV_le_chi2 _).trans ?_
    rw [chi2_shift]; gcongr
  calc _ = ∑ s, unif (Fin n → F) * TV (push (fun r => a s t + g r) w) (fun _ => unif Y) := by
        unfold TV
        simp only [Fintype.sum_prod_type, e, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => ?_
        rw [show unif (Fin n → F) * push (fun r => a s t + g r) w y - unif Y * unif (Fin n → F)
          = unif (Fin n → F) * (push (fun r => a s t + g r) w y - unif Y) by ring, abs_mul,
          abs_of_nonneg hu]
        ring
    _ ≤ ∑ _s : Fin n → F, unif (Fin n → F) * ((1/2) * Real.sqrt δ) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hs s) hu
    _ = _ := by rw [← Finset.sum_mul, hu1, one_mul]
end lhl
end
end ShiftedCoins
#print axioms ShiftedCoins.shift_tv_eq
#print axioms ShiftedCoins.shift_blinder_le
#print axioms ShiftedCoins.counter_hyp
#print axioms ShiftedCoins.counter_concl
#print axioms ShiftedCoins.lhl_markov
#print axioms ShiftedCoins.lawHS_close
