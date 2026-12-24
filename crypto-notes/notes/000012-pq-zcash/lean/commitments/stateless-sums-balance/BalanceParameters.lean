import ShortVectorCount
/-! The parameters of Sections D.2, D.3 and D.5, and the bound δ ≤ 2^-149. -/
open Finset Ring256 ShortVectorCount Real
namespace OneMessageBalance

/-- g = g₀ - X + X^a and T² = Tf · T₀²; the other fields are named as on the page -/
structure Params where
  (g₀ a : ℕ) (βf η η' : ℚ) (tc : ℕ) (Γ α Tf : ℚ) (l₁ μ₁ q₁ K l₂ μ₂ ν q₂ : ℕ)

/-- the two sets of D.5, each at K = 2, 5 and 16 -/
def sets : List Params := [
  ⟨11, 15, 65, 1.51, 1.7, 24, 11.1, 4, 1.31, 6, 11, 20675789, 2, 7, 10, 6, 1445667989⟩,
  ⟨11, 15, 65, 1.51, 1.7, 24, 11.1, 4, 1.31, 6, 11, 20675789, 5, 7, 10, 6, 1602825517⟩,
  ⟨11, 15, 65, 1.51, 1.7, 24, 11.1, 4, 1.31, 6, 11, 20675789, 16, 7, 10, 6, 1819898669⟩,
  ⟨17, 2, 45, 2.2, 2.2, 62, 18.1, 5.6, 1.3, 8, 16, 37657973, 2, 9, 14, 6, 3939101461⟩,
  ⟨17, 2, 45, 2.2, 2.2, 62, 18.1, 5.6, 1.3, 8, 16, 37657973, 5, 9, 14, 6, 4253383733⟩,
  ⟨17, 2, 45, 2.2, 2.2, 62, 18.1, 5.6, 1.3, 8, 16, 37657973, 16, 10, 13, 6, 24674950477⟩]

namespace Params
variable (P : Params)
noncomputable section
/-- |g| -/
def gl : ℝ := √(P.g₀ ^ 2 + 2)
def τx : ℝ := √2 * P.η' * P.gl
def τ' : ℝ := √12 * P.η
def T₀ : ℝ := 1.15 * √(P.tc * (P.l₁ + P.μ₁) * 256)
def σ : ℝ := P.α * (√P.Tf * P.T₀)
def γf : ℝ := 3.5 * P.g₀ * P.Γ / (P.T₀ * √0.05)
def γκ : ℝ := 19.2 * P.Γ * P.τx * √(P.K - 1) / ((P.g₀ - 2) * P.T₀ * √0.1)
def γx : ℝ := 19.2 * P.Γ * P.τx * √(P.K - 2) / (P.T₀ * √0.15)
def σe : ℝ := √(1.75 * P.σ ^ 2 + P.tc * 4 ^ 9 / 12)
def wx : ℝ := √(P.σ ^ 2 * (P.γf ^ 2 + P.gl ^ 2 * P.γκ ^ 2 + (P.K - 2) * P.γx ^ 2))
def σo : ℝ := √(P.τ' ^ 2 * (2 * P.Γ ^ 2 + P.tc))
def σε : ℝ := √(1.75 * P.σo ^ 2 + P.tc * 4 ^ P.ν / 12)
def σY : ℝ := √(2 * (P.τ' ^ 2 + 4 ^ P.ν / 12))
def G : ℝ := 2 * P.Γ
/-- the radii of 𝓑₁ -/
def u₁ : ℝ := P.G * P.βf / 16 + 2.4 * P.γf * P.σ
def s₁ : ℝ := 2 * P.G + 2.1 * P.σ
def e₁ : ℝ := 158 * P.G + 2.1 * P.σe
/-- the radii of 𝓑₂ -/
def u₂ : ℝ := P.G * (4.8 * P.wx + 1.32 * √2 * P.G * P.τx)
def s₂ : ℝ := 1.11 * P.G * (4 * P.σo + √2 * P.G * P.τ')
def e₂ : ℝ := 1.10 * P.G * (4 * P.σε + P.G * P.σY)
end
end Params

/-- the bound of Lemma D2(ii) -/
noncomputable def bound (q μ l : ℕ) (Y₁ Y₂ Y₃ : ℝ) : ℝ :=
  n Y₁ 256 * n Y₂ (256 * l) * n Y₃ (256 * μ) / q ^ (256 * μ)
    + 2 * (n (Y₁ / √q) 256 * n (Y₂ / √q) (256 * l) * n (Y₃ / √q) (256 * μ)) / q ^ (128 * μ)

/-! ## Rational upper bounds -/
theorem n_mono {Y y : ℝ} (hY : 0 < Y) (h : Y ≤ y) (D : ℕ) : n Y D ≤ n y D := by
  have hy := hY.trans_le h
  rw [n_eq hY, n_eq hy]
  have : 0 ≤ ∑' k : ℤ, exp (-(1 / (2 * Y ^ 2)) * k ^ 2) := tsum_nonneg fun _ => (exp_pos _).le
  gcongr (_ * ?_) ^ _
  refine (gauss (a := 1 / (2 * Y ^ 2)) (by positivity)).1.tsum_le_tsum (fun k => ?_) (gauss (by positivity)).1
  gcongr

/-- √(2πe) (1 + 10^-13) is below this number -/
def c₀ : ℚ := 4.132731354124

theorem n_big {Y : ℝ} {y : ℚ} (hY : 0 < Y) (h : Y ≤ y) (hy : 1000 ≤ y) (D : ℕ) : n Y D ≤ ((c₀ * y) ^ D : ℚ) := by
  refine (n_mono hY h D).trans ?_
  have hy' : (1000 : ℝ) ≤ y := by exact_mod_cast hy
  have h1 : √(2 * π * exp 1) ≤ 4.132731354123 := by
    have := pi_lt_d20; have := pi_pos; have := exp_pos 1
    have he : exp 1 ≤ 2.7182818284590453 := by have := (abs_le.1 exp_one_near_20).2; norm_num at this ⊢; linarith
    rw [sqrt_le_iff]; exact ⟨by norm_num, (show _ ≤ 2 * 3.14159265358979323847 * (2.7182818284590453 : ℝ) by gcongr).trans (by norm_num)⟩
  have h2 : θ y ≤ 1 + 1 / 10 ^ 13 := by
    have ha : (18 * 10 ^ 6 : ℝ) ≤ 2 * π ^ 2 * y ^ 2 := by
      have := pi_gt_three
      calc (18 * 10 ^ 6 : ℝ) = 2 * 3 ^ 2 * 1000 ^ 2 := by norm_num
        _ ≤ _ := by gcongr
    have g := (gauss (a := 2 * π ^ 2 * y ^ 2) (by linarith)).2
    have q := quadratic_le_exp_of_nonneg (x := 18 * 10 ^ 6) (by norm_num)
    have m := q.trans (exp_le_exp.2 ha)
    refine le_trans (le_of_eq (by simp [θ])) (g.trans ?_)
    generalize exp (2 * π ^ 2 * y ^ 2) = E at m
    norm_num at m
    refine add_le_add le_rfl ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h0 : 0 ≤ θ y := tsum_nonneg fun _ => (exp_pos _).le
  rw [n]; push_cast; gcongr ?_ ^ _
  calc _ ≤ 4.132731354123 * (y : ℝ) * (1 + 1 / 10 ^ 13) := by gcongr
    _ ≤ _ := by norm_num [c₀]; linarith

theorem n_small {Y : ℝ} {y : ℚ} (hY : 0 < Y) (h : Y ≤ y) (D : ℕ) : n Y D ≤ ((5 / 3 * (1 + 4 * y ^ 2)) ^ D : ℚ) := by
  rw [n_eq hY]; push_cast
  have : 0 ≤ ∑' k : ℤ, exp (-(1 / (2 * Y ^ 2)) * k ^ 2) := tsum_nonneg fun _ => (exp_pos _).le
  gcongr
  · rw [exp_half, sqrt_le_iff]; exact ⟨by norm_num, exp_one_lt_d9.le.trans (by norm_num)⟩
  · refine (gauss (by positivity)).2.trans ?_
    have := add_one_le_exp (1 / (2 * Y ^ 2))
    calc _ ≤ 1 + 2 / (1 / (2 * Y ^ 2)) := by gcongr; linarith
      _ = 1 + 4 * Y ^ 2 := by field_simp; ring
      _ ≤ _ := by gcongr

/-- an upper bound on √r, to twelve decimal places -/
def up (r : ℚ) : ℚ := (Nat.sqrt ⌈r * 10 ^ 24⌉₊ + 1 : ℕ) / 10 ^ 12

theorem le_up {t : ℝ} {r : ℚ} (h : t ^ 2 = r) : t ≤ up r := by
  refine le_trans (le_abs_self t) (abs_le_of_sq_le_sq ?_ (by unfold up; positivity))
  have h1 : r * 10 ^ 24 ≤ ((Nat.sqrt ⌈r * 10 ^ 24⌉₊ + 1 : ℕ) : ℚ) ^ 2 :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_succ_sqrt' _).le)
  rw [h]; norm_cast
  rw [up, div_pow, le_div_iff₀ (by norm_num)]; exact le_trans (by norm_num) h1

/-- a rational upper bound on `bound` -/
def boundQ (q μ l : ℕ) (y₁ y₂ y₃ : ℚ) : ℚ :=
  let w := fun y : ℚ => 5 / 3 * (1 + 4 * (⌈y / Nat.sqrt q⌉₊ : ℚ) ^ 2)
  (c₀ * y₁) ^ 256 * (c₀ * y₂) ^ (256 * l) * (c₀ * y₃) ^ (256 * μ) / q ^ (256 * μ)
    + 2 * (w y₁ ^ 256 * w y₂ ^ (256 * l) * w y₃ ^ (256 * μ)) / q ^ (128 * μ)

theorem main_le {μ l : ℕ} {Y₁ Y₂ Y₃ : ℝ} {y₁ y₂ y₃ : ℚ} (h0 : 0 < Y₁ ∧ 0 < Y₂ ∧ 0 < Y₃)
    (h : Y₁ ≤ y₁ ∧ Y₂ ≤ y₂ ∧ Y₃ ≤ y₃) (hy : 1000 ≤ y₁ ∧ 1000 ≤ y₂ ∧ 1000 ≤ y₃) :
    n Y₁ 256 * n Y₂ (256 * l) * n Y₃ (256 * μ)
      ≤ ((c₀ * y₁) ^ 256 * (c₀ * y₂) ^ (256 * l) * (c₀ * y₃) ^ (256 * μ) : ℚ) := by
  have a1 := n_big h0.1 h.1 hy.1 256; have a2 := n_big h0.2.1 h.2.1 hy.2.1 (256 * l)
  have a3 := n_big h0.2.2 h.2.2 hy.2.2 (256 * μ)
  have b1 := n_nonneg h0.1 256; have b2 := n_nonneg h0.2.1 (256 * l); have b3 := n_nonneg h0.2.2 (256 * μ)
  rw [Rat.cast_mul, Rat.cast_mul]
  exact mul_le_mul (mul_le_mul a1 a2 b2 (b1.trans a1)) a3 b3 (mul_nonneg (b1.trans a1) (b2.trans a2))

theorem bound_le {q μ l : ℕ} (hq : 0 < q) {Y₁ Y₂ Y₃ : ℝ} {y₁ y₂ y₃ : ℚ} (h0 : 0 < Y₁ ∧ 0 < Y₂ ∧ 0 < Y₃)
    (h : Y₁ ≤ y₁ ∧ Y₂ ≤ y₂ ∧ Y₃ ≤ y₃) (hy : 1000 ≤ y₁ ∧ 1000 ≤ y₂ ∧ 1000 ≤ y₃) :
    bound q μ l Y₁ Y₂ Y₃ ≤ boundQ q μ l y₁ y₂ y₃ := by
  have hs : (0 : ℝ) < Nat.sqrt q := by exact_mod_cast Nat.sqrt_pos.2 hq
  have hs' : (Nat.sqrt q : ℝ) ≤ √q := nat_sqrt_le_real_sqrt
  have key : ∀ {Y : ℝ} {y : ℚ} (D : ℕ), 0 < Y → Y ≤ y → 0 ≤ n (Y / √q) D ∧
      n (Y / √q) D ≤ ((5 / 3 * (1 + 4 * (⌈y / Nat.sqrt q⌉₊ : ℚ) ^ 2)) ^ D : ℚ) := by
    intro Y y D hY h
    have p : 0 < Y / √q := div_pos hY (hs.trans_le hs')
    refine ⟨n_nonneg p D, n_small p ?_ D⟩
    calc Y / √q ≤ y / Nat.sqrt q := by gcongr; linarith
      _ ≤ _ := by exact_mod_cast Nat.le_ceil (y / Nat.sqrt q)
  obtain ⟨b1, a1⟩ := key 256 h0.1 h.1
  obtain ⟨b2, a2⟩ := key (256 * l) h0.2.1 h.2.1
  obtain ⟨b3, a3⟩ := key (256 * μ) h0.2.2 h.2.2
  have m := main_le (μ := μ) (l := l) h0 h hy
  have s := mul_le_mul (mul_le_mul a1 a2 b2 (b1.trans a1)) a3 b3 (mul_nonneg (b1.trans a1) (b2.trans a2))
  simp only [bound, boundQ, Rat.cast_add, Rat.cast_div _ (_ ^ _), Rat.cast_mul 2, Rat.cast_ofNat]
  rw [← Rat.cast_mul, ← Rat.cast_mul] at s
  have e : ∀ k, (((q : ℚ) ^ k : ℚ) : ℝ) = (q : ℝ) ^ k := fun k => by simp
  rw [e, e]; gcongr

namespace Params
variable (P : Params)
/-! the squares of the widths are rational -/
def σ2 : ℚ := P.α ^ 2 * P.Tf * (1.15 ^ 2 * (P.tc * (P.l₁ + P.μ₁) * 256))
def f2 : ℚ := P.α ^ 2 * P.Tf * (3.5 * P.g₀ * P.Γ) ^ 2 / 0.05
def τx2 : ℚ := 2 * P.η' ^ 2 * (P.g₀ ^ 2 + 2)
def τ2 : ℚ := 12 * P.η ^ 2
def w2 : ℚ := P.f2 + P.α ^ 2 * P.Tf * (19.2 * P.Γ) ^ 2 * P.τx2 *
  ((P.g₀ ^ 2 + 2) * (P.K - 1) / ((P.g₀ - 2) ^ 2 * 0.1) + (P.K - 2) ^ 2 / 0.15)
def o2 : ℚ := P.τ2 * (2 * P.Γ ^ 2 + P.tc)
def κ2 : ℚ := P.α ^ 2 * P.Tf * (19.2 * P.Γ) ^ 2 * P.τx2 * (P.K - 1) / ((P.g₀ - 2) ^ 2 * 0.1)
def x2 : ℚ := P.α ^ 2 * P.Tf * (19.2 * P.Γ) ^ 2 * P.τx2 * (P.K - 2) / 0.15
def σe2 : ℚ := 1.75 * P.σ2 + P.tc * 4 ^ 9 / 12
def σε2 : ℚ := 1.75 * P.o2 + P.tc * 4 ^ P.ν / 12
def σY2 : ℚ := 2 * (P.τ2 + 4 ^ P.ν / 12)
def u₁' : ℚ := 2 * P.Γ * P.βf / 16 + 2.4 * up P.f2
def s₁' : ℚ := 4 * P.Γ + 2.1 * up P.σ2
def e₁' : ℚ := 316 * P.Γ + 2.1 * up P.σe2
def u₂' : ℚ := 2 * P.Γ * (4.8 * up P.w2 + 1.32 * (2 * P.Γ) * up (2 * P.τx2))
def s₂' : ℚ := 1.11 * (2 * P.Γ) * (4 * up P.o2 + 2 * P.Γ * up (2 * P.τ2))
def e₂' : ℚ := 1.10 * (2 * P.Γ) * (4 * up P.σε2 + 2 * P.Γ * up P.σY2)

/-- what the kernel evaluates for each set -/
def Check : Prop :=
  (2 < P.g₀ ∧ 0 < P.βf ∧ 0 < P.η ∧ 0 < P.η' ∧ 0 < P.tc ∧ 0 < P.Γ ∧ 0 < P.α ∧ 0 < P.Tf ∧ 0 < P.μ₁ ∧ 2 ≤ P.K ∧ P.K ≤ 16) ∧
  (1000 ≤ P.u₁' ∧ 1000 ≤ P.s₁' ∧ 1000 ≤ P.e₁') ∧ (1000 ≤ P.u₂' ∧ 1000 ≤ P.s₂' ∧ 1000 ≤ P.e₂') ∧
  (P.q₁ % 8 = 5 ∧ P.q₂ % 8 = 5 ∧ 16 * P.u₁' < P.q₁ ∧ 16 * P.u₂' < P.q₂ ∧ 4 * P.tc < P.q₁) ∧
  boundQ P.q₁ P.μ₁ P.l₁ P.u₁' P.s₁' P.e₁' ≤ 1 / 2 ^ 149 ∧ boundQ P.q₂ P.μ₂ P.l₂ P.u₂' P.s₂' P.e₂' ≤ 1 / 2 ^ 149 ∧
  2 * (Nat.choose 256 P.tc * 2 ^ P.tc : ℕ) ^ 2 *
    ((c₀ * P.u₁') ^ 256 * (c₀ * P.s₁') ^ (256 * P.l₁) * (c₀ * P.e₁') ^ (256 * P.μ₁)) / P.q₁ ^ (256 * P.μ₁) ≤ (1 : ℚ) / 2 ^ 149
instance : Decidable P.Check := by unfold Check; infer_instance
end Params

theorem sets_check : ∀ P ∈ sets, P.Check := by decide +kernel

theorem squares {P : Params} (h : P.Check) :
    (P.γf * P.σ) ^ 2 = P.f2 ∧ P.σ ^ 2 = P.σ2 ∧ P.σe ^ 2 = P.σe2 ∧ (P.γκ * P.σ) ^ 2 = P.κ2 ∧ (P.γx * P.σ) ^ 2 = P.x2 ∧
    P.wx ^ 2 = P.w2 ∧ P.σo ^ 2 = P.o2 ∧ P.σε ^ 2 = P.σε2 ∧ P.τx ^ 2 = P.τx2 ∧ P.τ' ^ 2 = P.τ2 ∧ P.σY ^ 2 = P.σY2 := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩, -⟩ := h
  have g2 : (0 : ℝ) < P.g₀ - 2 := sub_pos.2 (by exact_mod_cast h1)
  have K2 : (0 : ℝ) ≤ P.K - 2 := sub_nonneg.2 (by exact_mod_cast h10)
  have K1 : (0 : ℝ) ≤ P.K - 1 := by linarith
  have T0 : 0 < P.T₀ := by unfold Params.T₀; positivity
  have Tf : (0 : ℝ) ≤ P.Tf := by positivity
  have eg : P.gl ^ 2 = P.g₀ ^ 2 + 2 := sq_sqrt (by positivity)
  have eσ : P.σ ^ 2 = P.σ2 := by
    simp only [Params.σ, Params.T₀, Params.σ2, mul_pow]; rw [sq_sqrt Tf, sq_sqrt (by positivity)]; push_cast; ring
  have eσ' : P.σ ^ 2 = P.α ^ 2 * P.Tf * P.T₀ ^ 2 := by rw [Params.σ, mul_pow, mul_pow, sq_sqrt Tf]; ring
  have ef : (P.γf * P.σ) ^ 2 = P.f2 := by
    rw [mul_pow, eσ', Params.γf, div_pow, mul_pow P.T₀, sq_sqrt (by norm_num), Params.f2]; push_cast; field_simp
  have ex : P.τx ^ 2 = P.τx2 := by
    rw [Params.τx, mul_pow, mul_pow, eg, sq_sqrt (by norm_num), Params.τx2]; push_cast; ring
  have eτ : P.τ' ^ 2 = P.τ2 := by rw [Params.τ', mul_pow, sq_sqrt (by norm_num), Params.τ2]; push_cast; ring
  have eκ : (P.γκ * P.σ) ^ 2 = P.κ2 := by
    simp only [Params.γκ, div_pow, mul_pow, ex, eσ', Params.κ2]
    rw [sq_sqrt K1, sq_sqrt (by norm_num)]; push_cast; field_simp
  have ex' : (P.γx * P.σ) ^ 2 = P.x2 := by
    simp only [Params.γx, div_pow, mul_pow, ex, eσ', Params.x2]
    rw [sq_sqrt K2, sq_sqrt (by norm_num)]; push_cast; field_simp
  have ew : P.wx ^ 2 = P.w2 := by
    rw [Params.wx, sq_sqrt (by positivity), eg]
    have : (P.w2 : ℝ) = P.f2 + (P.g₀ ^ 2 + 2) * P.κ2 + (P.K - 2) * P.x2 := by
      simp only [Params.w2, Params.κ2, Params.x2]; push_cast; ring
    rw [this, ← ef, ← eκ, ← ex']; ring
  have eo : P.σo ^ 2 = P.o2 := by rw [Params.σo, sq_sqrt (by positivity), eτ, Params.o2]; push_cast; ring
  refine ⟨ef, eσ, ?_, eκ, ex', ew, eo, ?_, ex, eτ, ?_⟩
  · rw [Params.σe, sq_sqrt (by positivity), eσ, Params.σe2]; push_cast; ring
  · rw [Params.σε, sq_sqrt (by positivity), eo, Params.σε2]; push_cast; ring
  · rw [Params.σY, sq_sqrt (by positivity), eτ, Params.σY2]; push_cast; ring

theorem radii {P : Params} (h : P.Check) :
    ((0 < P.u₁ ∧ 0 < P.s₁ ∧ 0 < P.e₁) ∧ P.u₁ ≤ P.u₁' ∧ P.s₁ ≤ P.s₁' ∧ P.e₁ ≤ P.e₁') ∧
    ((0 < P.u₂ ∧ 0 < P.s₂ ∧ 0 < P.e₂) ∧ P.u₂ ≤ P.u₂' ∧ P.s₂ ≤ P.s₂' ∧ P.e₂ ≤ P.e₂') ∧ P.γx * P.σ ≤ P.wx := by
  obtain ⟨ef, eσ, ee, -, -, ew, eo, eε, ex, eτ, eY⟩ := squares h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩, -⟩ := h
  have g2 : (0 : ℝ) < P.g₀ - 2 := sub_pos.2 (by exact_mod_cast h1)
  have g0 : (0 : ℝ) < P.g₀ := by linarith
  have a1 := le_up ef
  have a2 := le_up eσ
  have a3 := le_up ee
  have a4 := le_up ew
  have a5 := le_up (t := √2 * P.τx) (r := 2 * P.τx2) (by rw [mul_pow, sq_sqrt (by norm_num), ex]; push_cast; ring)
  have a6 := le_up eo
  have a7 := le_up (t := √2 * P.τ') (r := 2 * P.τ2) (by rw [mul_pow, sq_sqrt (by norm_num), eτ]; push_cast; ring)
  have a8 := le_up eε
  have a9 := le_up eY
  have Γ0 : (0 : ℝ) < P.Γ := by positivity
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold Params.u₁ Params.s₁ Params.e₁ Params.G Params.γf Params.σ Params.σe Params.T₀
    refine ⟨?_, ?_, ?_⟩ <;> positivity
  · simp only [Params.u₁, Params.u₁', Params.G]; push_cast; linarith
  · simp only [Params.s₁, Params.s₁', Params.G]; push_cast; linarith
  · simp only [Params.e₁, Params.e₁', Params.G]; push_cast; linarith
  · unfold Params.u₂ Params.s₂ Params.e₂ Params.G Params.wx Params.τx Params.gl Params.σo Params.τ' Params.σε Params.σY
    refine ⟨?_, ?_, ?_⟩ <;> positivity
  · simp only [Params.u₂, Params.u₂', Params.G]; push_cast; gcongr _ * ?_; nlinarith
  · simp only [Params.s₂, Params.s₂', Params.G]; push_cast; gcongr _ * ?_; nlinarith
  · simp only [Params.e₂, Params.e₂', Params.G]; push_cast; gcongr _ * ?_; nlinarith
  · rcases h10.eq_or_lt with e | e
    · rw [Params.γx, ← e]; simp [Params.wx]
    · have : (1 : ℝ) ≤ P.K - 2 := by have : (3 : ℝ) ≤ P.K := by exact_mod_cast e
                                     linarith
      refine le_sqrt_of_sq_le ?_
      rw [mul_pow, mul_comm]; gcongr
      nlinarith [sq_nonneg P.γf, sq_nonneg P.γx, mul_nonneg (sq_nonneg P.gl) (sq_nonneg P.γκ)]
end OneMessageBalance
#print axioms OneMessageBalance.sets_check
#print axioms OneMessageBalance.radii
