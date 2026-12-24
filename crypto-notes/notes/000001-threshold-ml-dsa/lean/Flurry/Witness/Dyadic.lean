import Common.Tools.StatDist
import Common.Laws
/-! # Distributions of finite precision, as images of uniform bits -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset
open scoped ENNReal

/-- A distribution with masses `w x / 2^k` on a finite set is the image of `k` uniform bits. -/
theorem dyadic_map {β : Type} (S : Finset β) (w : β → ℕ) (k : ℕ) (hw : ∑ x ∈ S, w x = 2 ^ k) (p : PMF β)
    (hp : ∀ x, p x = if x ∈ S then (w x : ℝ≥0∞) / 2 ^ k else 0) :
    ∃ g : (Fin k → Bool) → β, PMF.map g (PMF.uniformOfFintype (Fin k → Bool)) = p := by
  let T := Σ x : S, Fin (w x)
  have cT : Fintype.card T = Fintype.card (Fin k → Bool) := by
    rw [Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp only [Fintype.card_fin]
    rw [← hw]; exact (Finset.sum_coe_sort S w)
  let e : (Fin k → Bool) ≃ T := (Fintype.equivOfCardEq cT).symm
  refine ⟨fun b => (e b).1.1, PMF.ext fun x => ?_⟩
  rw [PMF.map_apply, hp]
  have hb : ∀ b : Fin k → Bool, (PMF.uniformOfFintype (Fin k → Bool)) b = (2 ^ k : ℝ≥0∞)⁻¹ := fun b => by
    rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  simp only [hb]
  rw [tsum_fintype]
  rw [show (∑ b : Fin k → Bool, if x = (e b).1.1 then (2 ^ k : ℝ≥0∞)⁻¹ else 0) =
      (#{b | (e b).1.1 = x} : ℝ≥0∞) * (2 ^ k)⁻¹ by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    simp only [eq_comm]]
  have cnt : #{b | (e b).1.1 = x} = #{t : T | t.1.1 = x} := by
    refine Finset.card_bij (fun b _ => e b) (fun b hb => by simpa using hb) (fun _ _ _ _ h => e.injective h) fun t ht =>
      ⟨e.symm t, by simpa using ht, by simp⟩
  rw [cnt]
  split_ifs with hx
  · have : #{t : T | t.1.1 = x} = w x := by
      rw [show ({t : T | t.1.1 = x} : Finset T) = (Finset.univ.filter fun t : T => t.1 = ⟨x, hx⟩) by ext t; simp [Subtype.ext_iff]]
      rw [Finset.card_filter, Fintype.sum_sigma]
      simp only [Finset.sum_boole]
      rw [Finset.sum_eq_single ⟨x, hx⟩ (fun y _ hy => by simp [hy]) (by simp)]
      simp
    rw [this, div_eq_mul_inv]
  · have : #{t : T | t.1.1 = x} = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ h => hx (h ▸ t.1.2))
    simp [this]

theorem finset_sum_toReal {β : Type} (χ : PMF β) (S : Finset β) (hS : ∀ x, χ x ≠ 0 → x ∈ S) :
    ∑ x ∈ S, (χ x).toReal = 1 := by
  have e : ∑' x, χ x = ∑ x ∈ S, χ x := tsum_eq_sum (s := S) fun x hx => by by_contra h; exact hx (hS x h)
  rw [← ENNReal.toReal_sum fun x _ => PMF.apply_ne_top χ x, ← e, PMF.tsum_coe, ENNReal.toReal_one]
/-- A finitely supported distribution has a dyadic one near it, with masses `w x / 2^k` on the same set. -/
theorem dyadic_near {β : Type} (χ : PMF β) (S : Finset β) (hS : ∀ x, χ x ≠ 0 → x ∈ S) (k : ℕ) :
    ∃ (w : β → ℕ) (p : PMF β), ∑ x ∈ S, w x = 2 ^ k ∧ (∀ x, p x = if x ∈ S then (w x : ℝ≥0∞) / 2 ^ k else 0) ∧
      excess χ p ≤ (#S : ℝ≥0∞) / 2 ^ k := by
  obtain ⟨x₀, h₀⟩ := χ.support_nonempty
  have x0S : x₀ ∈ S := hS x₀ h₀
  have one := finset_sum_toReal χ S hS
  have pos : (0 : ℝ) < 2 ^ k := by positivity
  let a (y : β) : ℕ := ⌊(χ y).toReal * 2 ^ k⌋₊
  have ale (y : β) : (a y : ℝ) ≤ (χ y).toReal * 2 ^ k := Nat.floor_le (by positivity)
  have agt (y : β) : (χ y).toReal * 2 ^ k < a y + 1 := Nat.lt_floor_add_one _
  let A := ∑ y ∈ S.erase x₀, a y
  have Ale : (A : ℝ) ≤ (1 - (χ x₀).toReal) * 2 ^ k := by
    have e := Finset.add_sum_erase S (fun y => (χ y).toReal) x0S
    calc (A : ℝ) = ∑ y ∈ S.erase x₀, (a y : ℝ) := by push_cast [A]; rfl
      _ ≤ ∑ y ∈ S.erase x₀, (χ y).toReal * 2 ^ k := Finset.sum_le_sum fun y _ => ale y
      _ = (1 - (χ x₀).toReal) * 2 ^ k := by rw [← Finset.sum_mul]; congr 1; linarith
  have Ale' : A ≤ 2 ^ k := by
    have : (A : ℝ) ≤ 2 ^ k := Ale.trans (by nlinarith [ENNReal.toReal_nonneg (a := χ x₀)])
    exact_mod_cast this
  let w (y : β) : ℕ := if y = x₀ then 2 ^ k - A else a y
  have wsum : ∑ x ∈ S, w x = 2 ^ k := by
    rw [← Finset.add_sum_erase S w x0S]
    simp only [w, if_true]
    rw [Finset.sum_congr rfl fun y hy => if_neg (Finset.ne_of_mem_erase hy)]
    exact Nat.sub_add_cancel Ale'
  let f (x : β) : ℝ≥0∞ := if x ∈ S then (w x : ℝ≥0∞) / 2 ^ k else 0
  have fsum : ∑ x ∈ S, f x = 1 := by
    rw [Finset.sum_congr rfl fun x hx => if_pos hx]
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, show (∑ x ∈ S, (w x : ℝ≥0∞)) = ((∑ x ∈ S, w x : ℕ) : ℝ≥0∞) by push_cast; rfl, wsum]
    push_cast; exact ENNReal.mul_inv_cancel (by positivity) (by simp)
  let p : PMF β := PMF.ofFinset f S fsum fun x hx => if_neg hx
  refine ⟨w, p, wsum, fun x => rfl, ?_⟩
  unfold excess
  have term (x : β) : χ x - p x ≤ if x ∈ S.erase x₀ then (1 : ℝ≥0∞) / 2 ^ k else 0 := by
    show χ x - f x ≤ _
    by_cases hx : x ∈ S
    · by_cases e : x = x₀
      · subst e
        rw [if_neg (by simp), nonpos_iff_eq_zero, tsub_eq_zero_iff_le]
        simp only [f, if_pos hx, w, if_true]
        rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), ← ENNReal.ofReal_toReal (PMF.apply_ne_top χ x)]
        rw [show ((2 : ℝ≥0∞) ^ k) = ENNReal.ofReal (2 ^ k) by rw [ENNReal.ofReal_pow (by norm_num)]; simp,
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, show ((2 ^ k - A : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 ^ k - A : ℕ) : ℝ) by simp]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Nat.cast_sub Ale']; push_cast; nlinarith
      · rw [if_pos (Finset.mem_erase.2 ⟨e, hx⟩)]
        simp only [f, if_pos hx, w, if_neg e]
        rw [tsub_le_iff_right, ← ENNReal.add_div, ENNReal.le_div_iff_mul_le (by simp) (by simp),
          ← ENNReal.ofReal_toReal (PMF.apply_ne_top χ x),
          show ((2 : ℝ≥0∞) ^ k) = ENNReal.ofReal (2 ^ k) by rw [ENNReal.ofReal_pow (by norm_num)]; simp,
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, show ((1 : ℝ≥0∞) + (a x : ℝ≥0∞)) = ENNReal.ofReal (1 + a x) by
            rw [ENNReal.ofReal_add (by norm_num) (by positivity)]; simp]
        exact ENNReal.ofReal_le_ofReal (by linarith [agt x])
    · rw [if_neg (fun h => hx (Finset.mem_of_mem_erase h))]
      have : χ x = 0 := by by_contra h; exact hx (hS x h)
      simp [this]
  calc ∑' x, (χ x - p x) ≤ ∑' x, (if x ∈ S.erase x₀ then (1 : ℝ≥0∞) / 2 ^ k else 0) := ENNReal.tsum_le_tsum term
    _ = ∑ x ∈ S.erase x₀, (1 : ℝ≥0∞) / 2 ^ k := by rw [tsum_eq_sum (s := S.erase x₀) fun x hx => if_neg hx]; exact Finset.sum_congr rfl fun x hx => if_pos hx
    _ ≤ (#S : ℝ≥0∞) / 2 ^ k := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      exact ENNReal.div_le_div_right (by exact_mod_cast Finset.card_erase_le) _
end Flurry.Wit
