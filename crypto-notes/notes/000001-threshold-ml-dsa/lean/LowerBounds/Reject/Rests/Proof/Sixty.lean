import LowerBounds.Reject.Rests.Proof.NumTable
import LowerBounds.Reject.Rests.Proof.Long
import LowerBounds.Reject.Masked.Counts.Proof.Join
import LowerBounds.Reject.Masked.Counts.Witness.BestParts
import LowerBounds.Reject.Masked.Proof.View
/-! # The count at 17 of 25 -/
noncomputable section
namespace LowerBounds.Reject.Rests
open MeasureTheory Real Finset
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.Counts
open LowerBounds.Reject.Gauss (Hard width65)
open scoped ENNReal

namespace Num
variable {M : ℕ} {D : Type} [MeasurableSpace D]

theorem pass_le_one {T R n : ℕ} {S : Model T R n M D} {τ : ℝ} (hS : S.Ok τ) : S.pass ≤ 1 := by
  have := hS.1
  exact (lintegral_mono (g := fun _ => 1) fun d => (lintegral_mono (g := fun _ => 1) fun E =>
    (lintegral_mono (g := fun _ => 1) fun y => ENNReal.coe_le_one_iff.2 (hS.2.2.2.1 _ _ _)).trans (by simp)).trans
      (by simp)).trans (by simp)

theorem one_le_rest {v ψ : Fin M → ℝ} (h : v ⬝ᵥ ψ = 1) (h1 : ψ ⬝ᵥ ψ ≤ 1) : 1 ≤ v ⬝ᵥ v := by
  have := sum_mul_sq_le_sq_mul_sq univ v ψ
  simp only [sq] at this
  have e : v ⬝ᵥ ψ * v ⬝ᵥ ψ ≤ v ⬝ᵥ v * ψ ⬝ᵥ ψ := this
  rw [h] at e
  linarith [mul_le_of_le_one_right (show 0 ≤ v ⬝ᵥ v from sum_nonneg fun _ _ => mul_self_nonneg _) h1]

/-- The shift and the shares at the reference widths. -/
theorem base_eq {T : ℕ} (P : Model T 11 256 M D) {ρ₁ ρ₂ : ℝ} (hw : P.width = width65)
    (hs : ∀ r, P.spread r = if r.val < 5 then ρ₁ else ρ₂) :
    P.base 49 = 5 * (256 * 49 * ρ₁ ^ 2 / 124000 ^ 2) + 6 * (256 * 49 * ρ₂ ^ 2 / 24500 ^ 2) ∧ ∀ r, P.weight 49 r ≤
      max (256 * 49 * ρ₁ ^ 2 / 124000 ^ 2) (256 * 49 * ρ₂ ^ 2 / 24500 ^ 2) / P.base 49 := by
  have term : ∀ r : Fin 11, ((256 : ℕ) : ℝ) * 49 * P.spread r ^ 2 / P.width r ^ 2 =
      if r.val < 5 then 256 * 49 * ρ₁ ^ 2 / 124000 ^ 2 else 256 * 49 * ρ₂ ^ 2 / 24500 ^ 2 := fun r => by
    rw [hs, hw, width65]; split_ifs <;> simp
  have hb : P.base 49 = 5 * (256 * 49 * ρ₁ ^ 2 / 124000 ^ 2) + 6 * (256 * 49 * ρ₂ ^ 2 / 24500 ^ 2) := by
    simp only [Model.base, term]; simp [Fin.sum_univ_succ]; ring
  refine ⟨hb, fun r => ?_⟩
  rw [Model.weight, term]
  refine div_le_div_of_nonneg_right ?_ (by rw [hb]; positivity)
  split_ifs
  exacts [le_max_left _ _, le_max_right _ _]

/-- At error `2^-64`, rests with `F < 2.21` share the key up to `2^-17` if a pass takes under 60 attempts. -/
theorem near_numbers (k : Kind) {F base p δ : ℝ} (hF : F ≤ 2.21) (hb : 0.020277 ^ 2 ≤ base) (hp : 1 / 60 ≤ p)
    (h : |δ| * (1 - 2 * √(1 / 2 ^ 64 / p)) ≤ √(1 / base + 2 * (1 + (17 : ℕ) ^ 2 * F)) * (2 * √(1 / 2 ^ 64 / p) +
      2 * √(gap k (17 : ℕ) F (1 / 5) (49 * (1 / 5) / (256 : ℕ)) 16 * (1 / 2 ^ 64) / p) +
        √(rare k (17 : ℕ) (256 : ℕ) (1 / 5) (49 * (1 / 5) / (256 : ℕ)) 16) / p)) : δ ≤ 1 / 2 ^ 17 := by
  have p0 : 0 < p := by linarith
  have s1 : √(1 / 2 ^ 64 / p) ≤ 2 / 10 ^ 9 := sqrt_le_iff.2 ⟨by norm_num, by rw [div_le_iff₀ p0]; linarith⟩
  have s2 : √(gap k (17 : ℕ) F (1 / 5) (49 * (1 / 5) / (256 : ℕ)) 16 * (1 / 2 ^ 64) / p) ≤ 43 / 10 ^ 9 :=
    sqrt_le_iff.2 ⟨by norm_num, by rw [div_le_iff₀ p0]; cases k <;> simp only [gap] <;> push_cast <;> linarith⟩
  have lg : log 16 ≤ 2.78 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; push_cast; linarith [log_two_lt_d9]
  have ex : ∀ y : ℝ, 60 ≤ y → exp (-y) ≤ 1 / 10 ^ 26 := fun y hy =>
    (exp_neg_le_inv (x := 60) (by norm_num) (by exact_mod_cast hy)).trans (by
      have : (1 / expLo 60 : ℚ) ≤ 1 / 10 ^ 26 := by decide +kernel
      have := (Rat.cast_le (K := ℝ)).2 this
      push_cast at this; exact this)
  have s3 : √(rare k (17 : ℕ) (256 : ℕ) (1 / 5) (49 * (1 / 5) / (256 : ℕ)) 16) ≤ 5 / 10 ^ 12 := by
    refine sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    cases k <;> simp only [rare, neg_div] <;> push_cast
    · linarith [ex ((16 - 1 - log 16) / (2 * (49 * (1 / 5) / 256))) (by rw [le_div_iff₀ (by norm_num)]; linarith)]
    · linarith [ex ((16 - 1 - log 16) / (1 / 5)) (by rw [le_div_iff₀ (by norm_num)]; linarith)]
  have s4 : √(rare k (17 : ℕ) (256 : ℕ) (1 / 5) (49 * (1 / 5) / (256 : ℕ)) 16) / p ≤ 1 / 10 ^ 9 := by
    rw [div_le_iff₀ p0]; linarith
  have s5 : √(1 / base + 2 * (1 + (17 : ℕ) ^ 2 * F)) ≤ 61 := by
    have := one_div_le_one_div_of_le (by norm_num) hb
    exact sqrt_le_iff.2 ⟨by norm_num, by push_cast; norm_num at this ⊢; linarith⟩
  have := h.trans (mul_le_mul s5 (add_le_add (add_le_add (mul_le_mul_of_nonneg_left s1 zero_le_two)
    (mul_le_mul_of_nonneg_left s2 zero_le_two)) s4) (by positivity) (by norm_num))
  nlinarith [le_abs_self δ, mul_le_mul_of_nonneg_left s1 (abs_nonneg δ), abs_nonneg δ]

/-- The closed form at the pair `(6.3, 1.41)` or above, for independent parts and for rests of mean square 4. -/
theorem witness_numbers {v : Fin 17 → Fin M → ℝ} (k : Kind) {base F N θ : ℝ} (h1 : ∀ h, 1 ≤ v h ⬝ᵥ v h) (hF : factor v = F)
    (hb : 0.020277 ^ 2 ≤ base) (hc : F = 1 ∧ N = 16 ∧ θ = 8.25 ∨ F = 4 ∧ N = 230 ∧ θ = 4.5) :
    let ς : ℝ := 49 * (128 / 1225) / (256 : ℕ)
    let x := (1 + √(weightSq 8 v)) * √(gap k (17 : ℕ) (factor v) (128 / 1225) ς θ * (1 / 2 ^ 64))
    x < 1 ∧ (kept 8 ((17 : ℕ) ^ 2 * factor v * base) ς / (1 - x) + rare k (17 : ℕ) (256 : ℕ) (128 / 1225) ς θ) / (1 - x) <
      1 / N := by
  have w : ∀ c : Cell, c.k = 25 → (c.w : ℝ) = 128 / 1225 := fun c h => by rw [Cell.w, h]; norm_num
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have := Cell.sound one_ok k h1 (base := base) (by simp [one, hF]) (by simp [one, hF]) (by simp only [one]; push_cast; exact hb)
    rw [w one rfl] at this
    simpa only [one, Rat.cast_ofNat, Rat.cast_ofScientific] using this
  · have := Cell.sound four_ok k h1 (base := base) (by simp [four, hF]) (by simp [four, hF])
      (by simp only [four]; push_cast; exact hb)
    rw [w four rfl] at this
    simpa only [four, Rat.cast_ofNat, Rat.cast_ofScientific] using this

end Num
open LowerBounds.Reject.Rests.Num

theorem sixty_of (h1 : WholeRoot) (h2 : NearShare) : Sixty := by
  intro M D _ a ψ ρ₁ ρ₂ P v k hψ r1 r2 hh hS
  by_contra! hp
  have wide := fun S => wide_of_hard (P S) r1 r2 hh (hS S).1.2.2.1 (hS S).1.2.2.2.1
  have b0 : ∀ S, 0 < (P S).base 49 := fun S => lt_of_lt_of_le (by norm_num) (wide S).1
  have rest : ∀ S h i, v S h ⬝ᵥ ψ (allBut S i) = if i = h then 1 else 0 := fun S h i => by
    split_ifs with e
    · exact ((hS S).2.1 _ h).2 (by rw [miss_allBut, e])
    · exact ((hS S).2.1 _ h).1 (by rw [miss_allBut]; simpa using Ne.symm e)
  have long : ∀ S h, 1 ≤ v S h ⬝ᵥ v S h := fun S h => one_le_rest ((rest S h h).trans (if_pos rfl)) (hψ _).2
  have cls : ∀ S (w : ℝ), (∀ r, (P S).weight 49 r ≤ w) → w < 1 →
      InClass (P S) (fun h => ψ (allBut S h)) (v S) (k S) 49 (1 / 2 ^ 64) w := fun S w hw w1 =>
    ⟨(hS S).1.1, by norm_num, b0 S, fun h => ⟨(hS S).1.2.1 ▸ (hψ _).1, (hψ _).2, rest S h⟩, (hS S).2.2.2, by positivity,
      fun h => by simpa only [miss_allBut] using (hS S).1.2.2.2.2 (allBut S h), hw, by push_cast; linarith, w1⟩
  by_cases hF : ∃ S, 2.21 ≤ factor (v S)
  · obtain ⟨S, hF⟩ := hF
    obtain ⟨e1, e2⟩ := base_eq (P S) (hS S).1.2.2.1 (hS S).1.2.2.2.1
    obtain ⟨c, ok, c1, c2, c3, c4⟩ := exists_cell hF (hS S).2.2.1 r1 r2 hh rfl rfl
    rw [← e1] at c1 c2
    obtain ⟨x1, x2⟩ := Cell.sound ok (k S) (long S) c3 c4 c2
    have := h1 _ _ _ _ _ (P S) _ _ (k S) 49 _ c.w c.K c.θ
      (cls S c.w (fun r => (e2 r).trans ((div_le_iff₀ (b0 S)).2 c1)) (Cell.w_pos ok.2.2.2.2.2.2.1).2)
      (by have : (2 : ℝ) ≤ c.K := by exact_mod_cast ok.1
          linarith) (by exact_mod_cast ok.2.2.1) x1
    refine (hp S).not_ge (this.trans ((ENNReal.ofReal_le_ofReal x2.le).trans_eq ?_))
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  · refine hF (someLong_holds M ψ v (fun J => (hψ J).2) (fun S => (hS S).2.1) fun S J => ?_)
    push Not at hF
    have p1 : 1 / 60 ≤ (P S).pass.toReal := by
      have := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (pass_le_one (hS S).1.1)) (hp S).le
      simpa using this
    have := h2 _ _ _ _ _ (P S) _ _ (k S) 49 _ (1 / 5) 16 (miss S J) (ψ J) (cls S _ (fun r => ((wide S).2 r).2) (by norm_num))
      (by norm_num) (Witness.Even.miss_nonempty (by norm_num) S J) ((hS S).1.2.1 ▸ (hψ J).1) (hψ J).2
      (fun _ => (hS S).1.2.2.2.2 J) (by linarith)
    linarith [near_numbers (k S) (hF S).le (wide S).1 p1 this]

end LowerBounds.Reject.Rests
