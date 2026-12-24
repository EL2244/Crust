import Common.Tools.SpectrumChain
import Glaze.Finer.Game.Rate.Proof.Load
-- A copy of `Glaze.Game.Rate.Proof.Rounded` for cells of 11 bits and more signers.
/-! # The rounding of a rule keeps its forms below their levels -/
noncomputable section
namespace Glaze.Game.Rate
open Common Common.Spectrum Finset Real
variable {ι : Type} [Fintype ι] (y : Fin 128 → ℝ) (b : ι → Fin 128 → ℝ) (θ : ι → ℝ)

theorem rounded_step (k : ℕ) : (∀ t, ⌊y t⌋ ≤ rounded y b θ k t ∧ rounded y b θ k t ≤ ⌈y t⌉) ∧ (∀ t, k ≤ t.val → rounded y b θ k t = ⌊y t⌋) ∧
    (k ≤ 128 → ∑ i, exp (∑ t, (if t.val < k then b i t * (rounded y b θ k t - y t) else b i t ^ 2 / 8) - θ i) ≤
      ∑ i, exp (∑ t, b i t ^ 2 / 8 - θ i)) := by
  induction k with
  | zero => exact ⟨fun t => ⟨le_rfl, Int.floor_le_ceil _⟩, fun _ _ => rfl, fun _ => by simp⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    set z := rounded y b θ k
    set z' : Fin 128 → ℤ := fun t => if t.val = k then ⌈y t⌉ else z t with hz'
    let Φ (z : Fin 128 → ℤ) := ∑ i, exp (∑ t, (if t.val ≤ k then b i t * (z t - y t) else b i t ^ 2 / 8) - θ i)
    have e : rounded y b θ (k + 1) = if Φ z ≤ Φ z' then z else z' := rfl
    refine ⟨fun t => ?_, fun t ht => ?_, fun hk => le_trans ?_ (h3 (by omega))⟩
    · rw [e]; split_ifs
      · exact h1 t
      · simp only [z']; split_ifs; exacts [⟨Int.floor_le_ceil _, le_rfl⟩, h1 t]
    · rw [e]; split_ifs
      · exact h2 t (by omega)
      · simp only [z', if_neg (show t.val ≠ k by omega)]; exact h2 t (by omega)
    simp only [Nat.lt_succ_iff]
    change Φ (rounded y b θ (k + 1)) ≤ _
    let t₀ : Fin 128 := ⟨k, by omega⟩
    let c : ι → ℝ := fun i => exp (∑ t ∈ univ.erase t₀, (if t.val < k then b i t * (z t - y t) else b i t ^ 2 / 8) - θ i)
    have ne : ∀ t ∈ univ.erase t₀, t.val ≠ k := fun t ht e => ne_of_mem_erase ht (Fin.ext e)
    have val : ∀ w : Fin 128 → ℤ, (∀ t, t.val ≠ k → w t = z t) → Φ w = ∑ i, c i * exp (b i t₀ * (w t₀ - y t₀)) := fun w hw =>
      sum_congr rfl fun i _ => by
        rw [← add_sum_erase _ _ (mem_univ t₀), if_pos le_rfl, ← exp_add, sum_congr rfl fun t ht => by
          rw [hw t (ne t ht), if_congr (show t.val ≤ k ↔ t.val < k by have := ne t ht; omega) rfl rfl]]
        congr 1; ring
    have old : ∑ i, exp (∑ t, (if t.val < k then b i t * (z t - y t) else b i t ^ 2 / 8) - θ i) = ∑ i, c i * exp (b i t₀ ^ 2 / 8) :=
      sum_congr rfl fun i _ => by
        rw [← add_sum_erase _ _ (mem_univ t₀), if_neg (lt_irrefl k), ← exp_add]; congr 1; ring
    set p := Int.fract (y t₀)
    have p0 : 0 ≤ p := Int.fract_nonneg _
    have p1 : p < 1 := Int.fract_lt_one _
    have avg : (1 - p) * ∑ i, c i * exp (b i t₀ * -p) + p * ∑ i, c i * exp (b i t₀ * (1 - p)) ≤ ∑ i, c i * exp (b i t₀ ^ 2 / 8) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i _ => le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (two_point p0 p1.le (b i t₀)) (exp_pos _).le)
    have v1 : Φ z = ∑ i, c i * exp (b i t₀ * -p) := by
      rw [val z fun _ _ => rfl, h2 t₀ le_rfl, show ((⌊y t₀⌋ : ℤ) : ℝ) - y t₀ = -p by simp only [p, Int.fract]; ring]
    have low : Φ (rounded y b θ (k + 1)) ≤ Φ z ∧ Φ (rounded y b θ (k + 1)) ≤ Φ z' := by
      rw [e]; split_ifs with h; exacts [⟨le_rfl, h⟩, ⟨(not_le.1 h).le, le_rfl⟩]
    rw [old]
    rcases p0.eq_or_lt with h | h
    · rw [← h] at avg v1; exact low.1.trans (v1.trans_le (by simpa using avg))
    · have v2 : Φ z' = ∑ i, c i * exp (b i t₀ * (1 - p)) := by
        rw [val z' fun t ht => if_neg ht, show z' t₀ = ⌈y t₀⌉ from if_pos rfl, Int.ceil_sub_self_eq h.ne']
      rw [← v1, ← v2] at avg
      nlinarith [low.1, low.2]

theorem rounded_le (h : ∑ i, exp (∑ t, b i t ^ 2 / 8 - θ i) < 1) (i : ι) : ∑ t, b i t * (rounded y b θ 128 t - y t) ≤ θ i := by
  have h3 := (rounded_step y b θ 128).2.2 le_rfl
  simp only [Fin.is_lt, if_true] at h3
  have := ((single_le_sum (f := fun i => exp (∑ t, b i t * (rounded y b θ 128 t - y t) - θ i)) (fun _ _ => (exp_pos _).le)
    (mem_univ i)).trans h3).trans_lt h
  rw [exp_lt_one_iff] at this
  linarith

theorem cs_eq (t j : Fin 128) : cosine t j = cs t j := by
  rw [cosine, cs, Spectral.zz, Spectral.om, ← pow_mul, ← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast; ring

/-- The rule of a target. -/
def rule (J : Job) (w : ℚ) (S : Shape) : Rule := ⟨w, J.U, S.s, S.c, S.d, S.β⟩
theorem aim_eq (ρ : Row) (x : Pair) (a : Rule) : ρ.aim x a = (fun t => a.U * coef (fun j => target a.s (loads ρ x j / a.w) + 25.3 / a.U) t,
    forms a.β a.U fun j => slope (49 : ℝ) 44.76 a.c a.d (target a.s (loads ρ x j / a.w) + 25.3 / a.U),
    marks a.β a.U fun j => slope (49 : ℝ) 44.76 a.c a.d (target a.s (loads ρ x j / a.w) + 25.3 / a.U)) := by
  have e : ∀ y : ℝ, slope (49 : ℝ) 44.76 a.c a.d y = y * (2 * 49 + 2 * 44.76 / a.d * (y ^ 2 - a.c)) := fun y => by
    rw [Spectrum.slope]; ring
  simp only [Row.aim, cs_eq, e]
  rfl
theorem propose_rounds (ρ : Row) (x : Pair) (a : Rule) : ρ.Rounds x a (ρ.propose x a) := by
  simp only [Row.Rounds, Row.propose, aim_eq]
  exact ⟨(rounded_step _ _ _ _).1, rounded_le _ _ _ (forms_sum _ _ _)⟩
theorem rounds_of {ρ : Row} {J : Job} (hw : J.w = 49) (hA : J.A = 44.76) {w : ℚ} {S : Shape} {x : Pair} {κ : Fin 128 → ℤ}
    (h : ρ.Rounds x (rule J w S) κ) : S.Rounds J (fun j => loads ρ x j / w) κ := by
  simp only [Row.Rounds, aim_eq] at h
  rw [Shape.Rounds, hw, hA, show ((44.76 : ℚ) : ℝ) = 44.76 by norm_num, Rat.cast_ofNat]
  exact h
end Glaze.Game.Rate
