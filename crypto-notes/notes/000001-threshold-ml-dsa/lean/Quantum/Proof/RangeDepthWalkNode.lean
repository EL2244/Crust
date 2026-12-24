import Quantum.Proof.RangeDepthWalkAlg
import Quantum.Proof.BaseFormTop
import Quantum.Proof.RangeDeg
/-! # Sums over outcomes and draws, and one step of the walk -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep.Walk
open Classical Common Matrix Finset
variable {B C Y U A A' O α : Type} [Fintype B] [Fintype C] [Fintype Y] [Fintype U] [Fintype A] [Fintype A'] [Fintype O]

theorem outcomes (x y d d' l : O → ℝ) {G D D' L : ℝ} (hy : ∀ o, 0 ≤ y o) (hd : ∀ o, 0 ≤ d o) (hd' : ∀ o, 0 ≤ d' o)
    (hl : ∀ o, 0 ≤ l o) (hG : 0 ≤ G) (hL : 0 ≤ L) (h : ∀ o, √(x o) ≤ √(y o) + d o + d' o + G * l o)
    (h1 : √(∑ o, d o ^ 2) ≤ D) (h2 : √(∑ o, d' o ^ 2) ≤ D') (h3 : ∑ o, l o ^ 2 ≤ L ^ 2) :
    √(∑ o, x o) ≤ √(∑ o, y o) + D + D' + G * L := by
  have a := sqrt_sum_le_of_sqrt_le univ x y (fun o => (d o + d' o + G * l o) ^ 2) (fun o _ => hy o) (fun o _ => sq_nonneg _)
    fun o _ => by
      rw [Real.sqrt_sq (by have := hd o; have := hd' o; have := hl o; positivity)]; linarith [h o]
  have b := sqrt_sum_add_sq_le univ (fun o => d o + d' o) fun o => G * l o
  have c := sqrt_sum_add_sq_le univ d d'
  have e : √(∑ o, (G * l o) ^ 2) ≤ G * L := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    simp only [mul_pow, ← mul_sum]
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  linarith
theorem draws {β : Type} (p : PMF β) (x y : β → ℝ) {c X X' : ℝ} (hc : 0 ≤ c) (hx : ∀ b ∈ p.support, 0 ≤ x b ∧ x b ≤ X)
    (hy : ∀ b ∈ p.support, 0 ≤ y b ∧ y b ≤ X') (h : ∀ b ∈ p.support, √(x b) ≤ √(y b) + c) :
    √(∑' b, (p b).toReal * x b) ≤ √(∑' b, (p b).toReal * y b) + c := by
  have sx := summable_pmf p (c := X) (fun b hb => (hx b hb).1) fun b hb => (hx b hb).2
  have sy := summable_pmf p (c := X') (fun b hb => (hy b hb).1) fun b hb => (hy b hb).2
  have s1 : HasSum (fun b => (p b).toReal) 1 := by
    have := ENNReal.hasSum_toReal p.tsum_coe_ne_top
    rwa [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one] at this
  have pos : 0 ≤ ∑' b, (p b).toReal * y b := tsum_nonneg fun b => by
    by_cases hb : p b = 0
    · simp [hb]
    · exact mul_nonneg ENNReal.toReal_nonneg (hy b hb).1
  have := sqrt_le_of_linear (x := ∑' b, (p b).toReal * x b) pos (sq_nonneg c) fun t ht => by
    refine hasSum_le (fun b => ?_) sx.hasSum (by
      simpa using (sy.hasSum.mul_left (1 + t)).add (s1.mul_left ((1 + 1 / t) * c ^ 2)))
    by_cases hb : p b = 0
    · simp [hb]
    · have k : x b ≤ (1 + t) * y b + (1 + 1 / t) * c ^ 2 := by
        have := sq_add_le_linear (x := √(y b)) (y := c) ht
        rw [Real.sq_sqrt (hy b hb).1] at this
        exact (Real.sqrt_le_iff.1 (h b hb)).2.trans this
      have := mul_le_mul_of_nonneg_left k (ENNReal.toReal_nonneg (a := p b))
      rw [one_div] at this
      linarith
  rwa [Real.sqrt_sq hc] at this

theorem dist_nonneg' (a : C → Y → A) (Ψ : Joint B C Y U A) (ω) : 0 ≤ dist a Ψ ω := len_nonneg _
/-- One measured step in both worlds. -/
theorem node [Nonempty Y] [Nonempty U] (hS : Step) {a : C → Y → A} {a' : C → Y → A'} (ha : Addr a) (ha' : Addr a')
    {T : B → Finset C} {κ : O → DB C (Y × U) → Matrix B B ℂ} (hκ : Local T κ) {k m s : ℕ} (hk : ∀ b, #(T b) ≤ k)
    (hs : m + k ≤ s) {G : ℝ} (hG : 0 ≤ G) (x : O → Joint B C Y U A → ℝ) (y : O → Joint B C Y U A' → ℝ)
    (hy : ∀ o Ψ, 0 ≤ y o Ψ)
    (ih : ∀ o Ψ Ψ' ω, Thin (m + k) ω → √(x o Ψ) ≤ √(y o Ψ') + dist a Ψ ω + dist a' Ψ' ω + G * len ω)
    (Ψ Ψ' ω) (hω : Thin m ω) :
    √(∑ o, x o (actF a (κ o) Ψ)) ≤ √(∑ o, y o (actF a' (κ o) Ψ')) + dist a Ψ ω + dist a' Ψ' ω +
      (G + 2 * Real.pi * √(3 * s / Fintype.card Y) * √k) * len ω := by
  obtain ⟨ω', t, n, h⟩ := hS B C Y U O T κ k m s ω hκ hk hs hω
  have := outcomes _ _ _ _ (fun o => len (ω' o)) (fun o => hy o _) (fun o => dist_nonneg' a _ _) (fun o => dist_nonneg' a' _ _)
    (fun o => len_nonneg _) hG (len_nonneg ω) (fun o => ih o _ _ _ (t o)) (h A a Ψ ha) (h A' a' Ψ' ha') n
  have e : √((k : ℝ) * (2 * s + k) / Fintype.card Y) ≤ √(3 * s / Fintype.card Y) * √k := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have : (k : ℝ) ≤ s := by exact_mod_cast le_of_add_le_right hs
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e Real.pi_pos.le) (len_nonneg ω)
  linarith
theorem len_add_le {n : Type} [Fintype n] (u v : n → ℂ) : len (u + v) ≤ len u + len v :=
  le_trans (Real.sqrt_le_sqrt (sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2))
    (sqrt_sum_add_sq_le univ (fun z => ‖u z‖) fun z => ‖v z‖)
theorem len_neg {n : Type} [Fintype n] (u : n → ℂ) : len (-u) = len u := by simp [len]
/-- At a leaf both norms lie within dist of the ideal norm. -/
theorem leaf [Nonempty U] (hR : RotBasic) (hI : IotaNorm) {a : C → Y → A} (ha : Addr a) (Ψ : Joint B C Y U A) {m ω}
    (hω : Thin m ω) : len (emb Ψ) ≤ len ω + dist a Ψ ω ∧ len ω ≤ len (emb Ψ) + dist a Ψ ω := by
  have e : len (comp Ψ) = len (emb Ψ) := (hR _ _ 0 0 _).1 (genR_skew _) _
  have i := hI B C Y U A a ω ha fun j hj => (hω j hj).1
  have h1 := len_add_le (iota a *ᵥ ω) (comp Ψ - iota a *ᵥ ω)
  have h2 := len_add_le (comp Ψ) (-(comp Ψ - iota a *ᵥ ω))
  rw [add_sub_cancel] at h1
  rw [len_neg, neg_sub, add_sub_cancel] at h2
  unfold dist
  exact ⟨by linarith, by linarith⟩
theorem roots {k q d : ℕ} (hk : k ≤ q) (hd : 1 ≤ d) : √((d - 1 : ℕ) * (q - k : ℕ)) + √k ≤ √(d * q) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [Nat.add_sub_cancel_left]
  push_cast
  refine Real.le_sqrt_of_sq_le ?_
  have a := Real.sq_sqrt (show (0 : ℝ) ≤ e by positivity); have b := Real.sq_sqrt (show (0 : ℝ) ≤ r by positivity)
  have c := Real.sq_sqrt (show (0 : ℝ) ≤ k by positivity)
  rw [Real.sqrt_mul (by positivity)]
  generalize √(e : ℝ) = u at *; generalize √(r : ℝ) = v at *; generalize √(k : ℝ) = w at *
  rw [← a, ← b, ← c]
  nlinarith [sq_nonneg (v - u * w)]
end Quantum.Deep.Walk
