import LatticeCommitment.Distance
import LatticeCommitment.Limbs
import DiscreteGaussianTails

/-! The random limbs of Section A and Lemma 4. -/
open Real ENNReal

namespace LatticeCommitment

noncomputable def ρ (s z : ℝ) : ℝ := exp (-π * z ^ 2 / s ^ 2)

noncomputable def η (s : ℝ) : ℝ := 2 * ∑' t : ℕ, exp (-π * s ^ 2 * (t + 1) ^ 2)

noncomputable def γ (σ : ℝ) : ℝ := 6 * η (σ / √2) + 12 * η σ

/-- The weights ρ_s(x/β - c) on the coset w + βZ. -/
noncomputable def weight (s c : ℝ) (w x : ℤ) : ℝ≥0∞ := if β ∣ x - w then .ofReal (ρ s (x / β - c)) else 0

theorem η_nonneg (s : ℝ) : 0 ≤ η s := by unfold η; positivity

theorem η_eq {s : ℝ} (hs : 0 < s) : IntegerGaussian.eps (1 / s ^ 2) = η s := by
  have sm := IntegerGaussian.sm' (1 / s ^ 2) (by positivity)
  unfold IntegerGaussian.eps
  generalize hf : (fun n : ℤ => if n = 0 then 0 else exp (-π / (1 / s ^ 2) * (n : ℝ) ^ 2)) = f at sm ⊢
  have s1 : Summable fun n : ℕ => f n := sm.comp_injective Nat.cast_injective
  have s2 : Summable fun n : ℕ => f (-(n + 1)) := sm.comp_injective fun a b h => by simpa using h
  have e1 : ∀ n : ℕ, f ((n + 1 : ℕ) : ℤ) = exp (-π * s ^ 2 * (n + 1) ^ 2) := fun n => by
    rw [← hf]; simp only; rw [if_neg (by omega)]; congr 1; push_cast; field_simp
  have e2 : ∀ n : ℕ, f (-(n + 1)) = exp (-π * s ^ 2 * (n + 1) ^ 2) := fun n => by
    rw [← hf]; simp only; rw [if_neg (by omega)]; congr 1; push_cast; field_simp
  have e0 : f ((0 : ℕ) : ℤ) = 0 := by rw [← hf]; simp
  rw [tsum_of_nat_of_neg_add_one s1 s2, s1.tsum_eq_zero_add, e0, η, two_mul, zero_add, tsum_congr e1, tsum_congr e2]

/-- Poisson summation: the mass of a coset lies in s [1 - η(s), 1 + η(s)]. -/
theorem coset_mass {s : ℝ} (hs : 0 < s) (c : ℝ) (w : ℤ) :
    .ofReal (s * (1 - η s)) ≤ ∑' x, weight s c w x ∧ ∑' x, weight s c w x ≤ .ofReal (s * (1 + η s)) := by
  set c' : ℝ := c - w / β
  have hβ : (β : ℝ) ≠ 0 := by norm_num [β]
  have sm : Summable fun n : ℤ => IntegerGaussian.w (1 / s ^ 2) c' n := by
    refine .of_nonneg_of_le (fun n => (exp_pos _).le) (fun n => ?_)
      (summable_pow_mul_jacobiTheta₂_term_bound (1 / s ^ 2 * |c'|) (T := 1 / s ^ 2) (by positivity) 0)
    simp only [pow_zero, one_mul, IntegerGaussian.w, exp_le_exp, Int.cast_abs]
    have h1 : (n : ℝ) * c' ≤ |c'| * |(n : ℝ)| := by rw [← abs_mul, mul_comm]; exact le_abs_self _
    have h2 : 0 ≤ π * (1 / s ^ 2) * (2 * (|c'| * |(n : ℝ)| - n * c') + c' ^ 2) := by
      have := sub_nonneg.2 h1; positivity
    linarith
  have e : ∑' x, weight s c w x = .ofReal (IntegerGaussian.Z (1 / s ^ 2) c') := by
    rw [IntegerGaussian.Z, ofReal_tsum_of_nonneg (f := fun n : ℤ => IntegerGaussian.w _ c' n) (fun n => (exp_pos _).le) sm,
      ← Function.Injective.tsum_eq (g := fun n : ℤ => w + β * n) (fun a b h => by simpa [β] using h) fun x hx => by
        obtain ⟨n, hn⟩ : β ∣ x - w := by by_contra h; exact hx (if_neg h)
        exact ⟨n, by simp only; omega⟩]
    refine tsum_congr fun n => ?_
    rw [weight, if_pos (by simp), ρ, IntegerGaussian.w]
    congr 2; simp only [c']; push_cast; field_simp; ring
  have := abs_le.1 (IntegerGaussian.smooth (1 / s ^ 2) c' (by positivity))
  rw [η_eq hs, sqrt_div zero_le_one, sqrt_one, sqrt_sq hs.le, one_div_mul_eq_div, le_sub_iff_add_le, sub_le_iff_le_add,
    le_div_iff₀ hs, div_le_iff₀ hs] at this
  rw [e]
  constructor <;> apply ofReal_le_ofReal <;> linarith

variable (σ : ℝ) [hσ : Fact (0 < σ)]

/-- D_w: the distribution on w + βZ with weights ρ_σ(z/β). -/
noncomputable def D (w : ℤ) : PMF ℤ := PMF.normalize (weight σ 0 w)
  (fun h => by simpa [weight, ρ, (exp_pos _).not_ge] using ENNReal.tsum_eq_zero.1 h w)
  (ne_top_of_le_ne_top ofReal_ne_top (coset_mass hσ.out 0 w).2)

/-- Draw n lower limbs, each from the coset that the value forces, and let the top limb take what remains. -/
noncomputable def limbLaw : (n : ℕ) → ℤ → PMF (Fin (n + 1) → ℤ)
  | 0, w => .pure ![w]
  | n + 1, w => (D σ w).bind fun x => (limbLaw n ((w - x) / β)).map (Fin.cons x)

/-- P_v. -/
noncomputable def P (v : ℤ) : PMF (Fin 4 → ℤ) := limbLaw σ 3 v

/-- The sum of independent samples. -/
noncomputable def conv {G : Type*} [Add G] (p q : PMF G) : PMF G := p.bind fun x => q.map (x + ·)

variable {σ}

theorem D_dvd {w x : ℤ} (h : x ∈ (D σ w).support) : β ∣ x - w := by
  by_contra c; exact h (by simp [D, weight, c])

theorem weight_mul (v₁ v₂ x y : ℤ) : weight σ 0 v₁ x * weight σ 0 v₂ (y - x)
    = weight (σ * √2) 0 (v₁ + v₂) y * weight (σ / √2) (y / β / 2) v₁ x := by
  unfold weight
  by_cases h : β ∣ x - v₁
  · have : β ∣ y - x - v₂ ↔ β ∣ y - (v₁ + v₂) := by
      rw [show y - (v₁ + v₂) = (y - x - v₂) + (x - v₁) by ring, dvd_add_left h]
    simp only [h, this, if_true]
    split_ifs
    · unfold ρ
      rw [← ofReal_mul (exp_pos _).le, ← ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
      have := hσ.out
      congr 2; rw [mul_pow, div_pow σ, sq_sqrt zero_le_two]; push_cast; field_simp; ring
    · simp
  · simp [h]

/-- The two factors by which one limb of a sum can deviate from a weight that depends only on the net. -/
noncomputable def lo (σ : ℝ) : ℝ≥0∞ := .ofReal (σ / √2 * (1 - η (σ / √2)) / (σ * (1 + η σ)) ^ 2)
noncomputable def hi (σ : ℝ) : ℝ≥0∞ := .ofReal (σ / √2 * (1 + η (σ / √2)) / (σ * (1 - η σ)) ^ 2)

theorem one_limb (h1 : η σ < 1) (v₁ v₂ : ℤ) (Φ : ℤ → ℝ≥0∞) :
    lo σ * ∑' y, weight (σ * √2) 0 (v₁ + v₂) y * Φ y ≤ mean (D σ v₁) (fun x => mean (D σ v₂) fun x' => Φ (x + x')) ∧
    mean (D σ v₁) (fun x => mean (D σ v₂) fun x' => Φ (x + x')) ≤ hi σ * ∑' y, weight (σ * √2) 0 (v₁ + v₂) y * Φ y := by
  have h0 := hσ.out
  have e : mean (D σ v₁) (fun x => mean (D σ v₂) fun x' => Φ (x + x'))
      = ∑' y : ℤ, ((∑' x, weight (σ / √2) (y / β / 2) v₁ x) * (∑' x, weight σ 0 v₁ x)⁻¹ * (∑' x, weight σ 0 v₂ x)⁻¹)
        * (weight (σ * √2) 0 (v₁ + v₂) y * Φ y) := by
    simp only [mean, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm (f := fun y x => _ * (_ * Φ y))]
    refine tsum_congr fun x => ?_
    rw [← (Equiv.subRight x).tsum_eq]
    refine tsum_congr fun y => ?_
    simp only [D, PMF.normalize_apply, Equiv.subRight_apply, add_sub_cancel]
    calc _ = weight σ 0 v₁ x * weight σ 0 v₂ (y - x) * ((∑' x, weight σ 0 v₁ x)⁻¹ * (∑' x, weight σ 0 v₂ x)⁻¹ * Φ y) := by
          ring
      _ = _ := by rw [weight_mul]; ring
  have hη := η_nonneg σ
  have a := coset_mass h0 0 v₁
  have b := coset_mass h0 0 v₂
  rw [e, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  constructor <;> refine ENNReal.tsum_le_tsum fun y => mul_le_mul_left ?_ _
  all_goals have c := coset_mass (s := σ / √2) (by positivity) (y / β / 2) v₁
  · rw [lo, ofReal_div_of_pos (by positivity), ofReal_pow (by positivity), div_eq_mul_inv (ENNReal.ofReal _), ENNReal.inv_pow, sq,
      ← mul_assoc]
    gcongr; exacts [c.1, a.2, b.2]
  · have : 0 < 1 - η σ := by linarith
    rw [hi, ofReal_div_of_pos (by positivity), ofReal_pow (by positivity), div_eq_mul_inv (ENNReal.ofReal _), ENNReal.inv_pow, sq,
      ← mul_assoc]
    gcongr; exacts [c.2, a.1, b.1]

theorem sandwich (h1 : η σ < 1) (n : ℕ) : ∃ Ψ : ℤ → ((Fin (n + 1) → ℤ) → ℝ≥0∞) → ℝ≥0∞, ∀ v₁ v₂ g,
    lo σ ^ n * Ψ (v₁ + v₂) g ≤ mean (conv (limbLaw σ n v₁) (limbLaw σ n v₂)) g ∧
    mean (conv (limbLaw σ n v₁) (limbLaw σ n v₂)) g ≤ hi σ ^ n * Ψ (v₁ + v₂) g := by
  induction n with
  | zero => exact ⟨fun v g => g ![v], fun v₁ v₂ g => by simp [conv, limbLaw, PMF.pure_map, mean_pure]⟩
  | succ n ih =>
    obtain ⟨Ψ, hΨ⟩ := ih
    refine ⟨fun v g => ∑' y, weight (σ * √2) 0 v y * Ψ ((v - y) / β) fun t => g (Fin.cons y t), fun v₁ v₂ g => ?_⟩
    have e : mean (conv (limbLaw σ (n + 1) v₁) (limbLaw σ (n + 1) v₂)) g = mean (D σ v₁) fun x => mean (D σ v₂) fun x' =>
        mean (conv (limbLaw σ n ((v₁ - x) / β)) (limbLaw σ n ((v₂ - x') / β))) fun t => g (Fin.cons (x + x') t) := by
      simp only [conv, limbLaw, mean_bind, mean_map]
      congr 1; funext x; rw [mean_comm]
      congr 1; funext x'; congr 1; funext t; congr 1; funext t'; congr 1
      funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
    have carry : ∀ x ∈ (D σ v₁).support, ∀ x' ∈ (D σ v₂).support,
        (v₁ + v₂ - (x + x')) / β = (v₁ - x) / β + (v₂ - x') / β := fun x m x' m' => by
      have := D_dvd m; have := D_dvd m'; simp only [β] at *; omega
    have scale : ∀ (c : ℝ≥0∞) (Φ : ℤ → ℤ → ℝ≥0∞), c * mean (D σ v₁) (fun x => mean (D σ v₂) fun x' => Φ x x')
        = mean (D σ v₁) fun x => mean (D σ v₂) fun x' => c * Φ x x' := fun c Φ => by
      simp only [mean, ← ENNReal.tsum_mul_left, mul_left_comm c]
    obtain ⟨l, u⟩ := one_limb h1 v₁ v₂ fun y => Ψ ((v₁ + v₂ - y) / β) fun t => g (Fin.cons y t)
    rw [e, pow_succ, pow_succ, mul_assoc, mul_assoc]
    refine ⟨(mul_le_mul_right l _).trans ?_, le_trans ?_ (mul_le_mul_right u _)⟩ <;> rw [scale] <;>
      refine mean_mono fun x m => mean_mono fun x' m' => ?_ <;> rw [carry x m x' m']
    exacts [(hΨ ..).1, (hΨ ..).2]

theorem η_anti {s t : ℝ} (hs : 0 < s) (h : s ≤ t) : η t ≤ η s := by
  rw [← η_eq hs, ← η_eq (hs.trans_le h)]
  exact IntegerGaussian.eps_mono (by have := hs.trans_le h; positivity) (by gcongr)

/-- **Lemma 4(a).** The sum of two vectors of random limbs depends only on the net, up to γ. -/
theorem limbs_sum (h : η (σ / √2) < 1) {v₁ v₂ v₁' v₂' : ℤ} (hv : v₁ + v₂ = v₁' + v₂') :
    Near (γ σ) (conv (P σ v₁) (P σ v₂)) (conv (P σ v₁') (P σ v₂')) := by
  have h0 := hσ.out
  have h1 : η σ < 1 := (η_anti (by positivity) (div_le_self h0.le (one_le_sqrt.2 one_le_two))).trans_lt h
  obtain ⟨Ψ, hΨ⟩ := sandwich h1 3
  have a0 := η_nonneg (σ / √2); have b0 := η_nonneg σ
  generalize ha : η (σ / √2) = a at *
  generalize hb : η σ = b at *
  have ratio : .ofReal (1 - γ σ) * hi σ ^ 3 ≤ lo σ ^ 3 := by
    have f : ∀ z : ℝ, 0 ≤ z → (1 - 2 * z) * (1 + z) ≤ 1 - z := fun z hz => by nlinarith
    have b1 : 0 < 1 - b := by linarith
    have a1 : 0 < 1 - a := by linarith
    rw [hi, lo, γ, ha, hb, ← ofReal_pow (by positivity), ← ofReal_pow (by positivity)]
    rcases le_total (1 - (6 * a + 12 * b)) 0 with c | c
    · simp [ofReal_of_nonpos c]
    rw [← ofReal_mul c]
    refine ofReal_le_ofReal ?_
    have k1 : 1 - (2 * a + 4 * b) ≤ (1 - 2 * a) * (1 - 2 * b) ^ 2 := by nlinarith [mul_nonneg a0 b0, sq_nonneg b]
    have k2 : 1 - (6 * a + 12 * b) ≤ (1 - (2 * a + 4 * b)) ^ 3 := by
      have := one_add_mul_le_pow (a := -(2 * a + 4 * b)) (by linarith) 3
      push_cast at this; linarith
    have k3 : (1 - (2 * a + 4 * b)) * (σ / √2 * (1 + a) / (σ * (1 - b)) ^ 2) ≤ σ / √2 * (1 - a) / (σ * (1 + b)) ^ 2 := by
      have a2 : 0 ≤ 1 - 2 * a := by linarith
      have b2 : 0 ≤ 1 - 2 * b := by linarith
      calc _ ≤ ((1 - 2 * a) * (1 - 2 * b) ^ 2) * (σ / √2 * (1 + a) / (σ * (1 - b)) ^ 2) := by gcongr
        _ = σ / √2 * ((1 - 2 * a) * (1 + a)) / (σ * (1 + b)) ^ 2 * (((1 - 2 * b) * (1 + b)) / (1 - b)) ^ 2 := by
          field_simp
        _ ≤ σ / √2 * (1 - a) / (σ * (1 + b)) ^ 2 * 1 ^ 2 := by
          gcongr; exacts [f a a0, (div_le_one b1).2 (f b b0)]
        _ = _ := by ring
    calc _ ≤ (1 - (2 * a + 4 * b)) ^ 3 * (σ / √2 * (1 + a) / (σ * (1 - b)) ^ 2) ^ 3 := by gcongr
      _ ≤ _ := by rw [← mul_pow]; gcongr; exact mul_nonneg (by linarith) (by positivity)
  refine .of_dominated fun g => ?_
  calc _ ≤ .ofReal (1 - γ σ) * (hi σ ^ 3 * Ψ (v₁ + v₂) g) := mul_le_mul_right (hΨ ..).2 _
    _ ≤ lo σ ^ 3 * Ψ (v₁' + v₂') g := by rw [← mul_assoc, hv]; exact mul_le_mul_left ratio _
    _ ≤ _ := (hΨ ..).1

theorem P_val {v : ℤ} {x : Fin 4 → ℤ} (h : x ∈ (P σ v).support) : val x = v := by
  simp only [P, limbLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨a, ha, _, ⟨b, hb, _, ⟨c, hc, _, rfl, rfl⟩, rfl⟩, rfl⟩ := h
  have := D_dvd ha; have := D_dvd hb; have := D_dvd hc
  rw [val_eq]
  simp only [β] at *
  show a + 2 ^ 16 * b + 2 ^ 32 * c + 2 ^ 48 * ((((v - a) / 2 ^ 16 - b) / 2 ^ 16 - c) / 2 ^ 16) = v
  omega

noncomputable def τ₀ (σ : ℝ) : ℝ := 6 * ρ σ 128 / (σ * (1 - η σ) * (1 - exp (-256 * π / σ ^ 2)))

theorem D_tail (h1 : η σ < 1) (w : ℤ) : mean (D σ w) (fun x => if Xb < |x| then 1 else 0) ≤ .ofReal (τ₀ σ / 3) := by
  have h0 := hσ.out
  set t := exp (-256 * π / σ ^ 2)
  have t0 : 0 < t := exp_pos _
  have t1 : t < 1 := exp_lt_one_iff.2 (by rw [neg_mul, neg_div, neg_lt_zero]; positivity)
  have r0 : 0 < ρ σ 128 := exp_pos _
  let S := {x : ℤ | β ∣ x - w ∧ Xb < |x|}
  let ix (x : S) : Bool × ℕ := (decide (0 < x.1), ((|x.1| - Xb) / β).toNat)
  have inj : Function.Injective ix := fun ⟨x, h, h'⟩ ⟨y, k, k'⟩ e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    simp only [decide_eq_decide, Subtype.mk.injEq] at e1 e2 ⊢
    unfold Xb β at *
    rcases abs_cases x with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases y with ⟨b, _⟩ | ⟨b, _⟩ <;> omega
  have sum : ∑' x, weight σ 0 w x * (if Xb < |x| then 1 else 0) ≤ .ofReal (2 * (ρ σ 128 * (1 - t)⁻¹)) :=
    calc _ = ∑' x : S, weight σ 0 w x * (if Xb < |x.1| then 1 else 0) :=
          (tsum_subtype_eq_of_support_subset fun x hx => by
            by_contra c; apply hx; rcases not_and_or.1 c with c | c <;> simp [weight, c]).symm
      _ ≤ ∑' x : S, ENNReal.ofReal (ρ σ 128 * t ^ (ix x).2) := ENNReal.tsum_le_tsum fun ⟨x, h, h'⟩ => by
          rw [weight, if_pos h, if_pos h', mul_one]
          refine ofReal_le_ofReal ?_
          simp only [ix]
          obtain ⟨i, hi⟩ : ∃ i : ℕ, (|x| - Xb) / β = i := ⟨_, (Int.toNat_of_nonneg (by simp only [β]; omega)).symm⟩
          have hx : ((128 + i) * 65536 : ℝ) ≤ |(x : ℝ)| := by
            have : (128 + i) * 65536 ≤ |x| := by simp only [Xb, β] at *; omega
            exact_mod_cast this
          have hx2 : ((128 + i) * 65536 : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 := by rw [← sq_abs (x : ℝ)]; gcongr
          rw [hi, Int.toNat_natCast, ρ, ρ, ← exp_nat_mul, ← exp_add, exp_le_exp, ← mul_div_assoc, ← add_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have : (128 : ℝ) ^ 2 + 256 * i ≤ (x / β - 0) ^ 2 := by
            rw [sub_zero, div_pow, le_div_iff₀ (by norm_num [β])]
            norm_num [β]; nlinarith [sq_nonneg (i : ℝ)]
          nlinarith [pi_pos]
      _ ≤ ∑' p : Bool × ℕ, ENNReal.ofReal (ρ σ 128 * t ^ p.2) :=
          ENNReal.tsum_comp_le_tsum_of_injective inj fun p => ENNReal.ofReal (ρ σ 128 * t ^ p.2)
      _ = _ := by
          rw [ENNReal.tsum_prod', tsum_fintype, ← tsum_geometric_of_lt_one t0.le t1, ← _root_.tsum_mul_left,
            ofReal_mul zero_le_two, ofReal_tsum_of_nonneg (fun _ => by positivity)
              ((summable_geometric_of_lt_one t0.le t1).mul_left _)]
          simp [two_mul]
  have b1 : 0 < 1 - η σ := by linarith
  have t2 : 0 < 1 - t := by linarith
  calc _ = (∑' x, weight σ 0 w x * (if Xb < |x| then 1 else 0)) * (∑' x, weight σ 0 w x)⁻¹ := by
        rw [mean, ← ENNReal.tsum_mul_right]; simp only [D, PMF.normalize_apply, mul_right_comm]
    _ ≤ .ofReal (2 * (ρ σ 128 * (1 - t)⁻¹)) * (ENNReal.ofReal (σ * (1 - η σ)))⁻¹ := by
        gcongr; exact (coset_mass h0 0 w).1
    _ = _ := by
        rw [← div_eq_mul_inv, ← ofReal_div_of_pos (by positivity), τ₀]; congr 1
        show _ = 6 * _ / (σ * _ * (1 - t)) / 3
        field_simp; ring

open Classical in
/-- **Lemma 4(b).** For |v| ≤ 2^67, some limb exceeds X with probability at most τ₀. -/
theorem limbs_tail (h1 : η σ < 1) {v : ℤ} (hv : |v| ≤ 2 ^ 67) :
    mean (P σ v) (fun x => if Bdd Xb x then 0 else 1) ≤ .ofReal (τ₀ σ) := by
  let big (x : ℤ) : ℝ≥0∞ := if Xb < |x| then 1 else 0
  set c := ENNReal.ofReal (τ₀ σ / 3)
  have t0 : 0 ≤ τ₀ σ / 3 := by
    have := hσ.out
    have : exp (-256 * π / σ ^ 2) < 1 := exp_lt_one_iff.2 (by rw [neg_mul, neg_div, neg_lt_zero]; positivity)
    unfold τ₀ ρ
    have : 0 < 1 - η σ := by linarith
    have : 0 < 1 - exp (-256 * π / σ ^ 2) := by linarith
    positivity
  simp only [P, limbLaw, mean_bind, mean_map, mean_pure]
  calc _ ≤ mean (D σ v) fun a => mean (D σ ((v - a) / β)) fun b => mean (D σ (((v - a) / β - b) / β)) fun d =>
          big d + (big b + big a) := by
        refine mean_mono fun a _ => mean_mono fun b _ => mean_mono fun d _ => ?_
        by_cases ha : Xb < |a|; · simp only [big, ha]; split_ifs <;> simp [le_add_left]
        by_cases hb : Xb < |b|; · simp only [big, hb]; split_ifs <;> simp [le_add_left]
        by_cases hd : Xb < |d|; · simp only [big, hd]; split_ifs <;> simp
        rw [if_pos]; · simp
        intro j
        fin_cases j
        exacts [not_lt.1 ha, not_lt.1 hb, not_lt.1 hd, by
          show |(((v - a) / β - b) / β - d) / β| ≤ Xb
          simp only [not_lt, abs_le, Xb, β] at *; omega]
    _ ≤ mean (D σ v) fun a => big a + (c + c) := mean_mono fun a _ => by
        refine (mean_mono (h := fun b => big b + (big a + c)) fun b _ => ?_).trans ?_
        · rw [mean_add, mean_const, add_comm, add_assoc]; gcongr; exact D_tail h1 _
        · rw [mean_add, mean_const, add_comm, add_assoc]; gcongr; exact D_tail h1 _
    _ ≤ c + (c + c) := by rw [mean_add, mean_const]; gcongr; exact D_tail h1 _
    _ = _ := by rw [← ofReal_add t0 t0, ← ofReal_add t0 (by positivity)]; congr 1; ring

variable (σ) in
/-- A sampler with error τ, given by the law of its output. -/
def IsSampler (τ : ℝ) (samp : ℤ → PMF (Fin 4 → ℤ)) : Prop :=
  ∀ v, |v| ≤ 2 ^ 67 → (∀ x ∈ (samp v).support, val x = v ∧ Bdd Xb x) ∧ Near τ (samp v) (P σ v)

/-- Replacing oversized limbs by digits gives a sampler with error τ₀. -/
theorem exists_sampler (h1 : η σ < 1) : ∃ samp, IsSampler σ (τ₀ σ) samp := by
  classical
  refine ⟨fun v => (P σ v).map fun x => if Bdd Xb x then x else
    ![v % 2 ^ 16, v / 2 ^ 16 % 2 ^ 16, v / 2 ^ 32 % 2 ^ 16, v / 2 ^ 48], fun v hv => ⟨fun y hy => ?_, fun g hg => ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    split_ifs with c
    · exact ⟨P_val hx, c⟩
    · rw [abs_le] at hv
      refine ⟨by simp [val_eq]; omega, fun j => ?_⟩
      rw [abs_le]; fin_cases j <;> simp [Xb, β] <;> omega
  · rw [mean_map]
    refine le_trans (mean_mono fun x _ => ?_) ((mean_add ..).le.trans (add_le_add le_rfl (limbs_tail h1 hv)))
    split_ifs <;> simp [le_add_left, hg]

#print axioms limbs_sum
#print axioms P_val
#print axioms limbs_tail
#print axioms exists_sampler
end LatticeCommitment
