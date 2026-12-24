import Graupel.Seeded.Proof.Transcript
import Common.Tools.OracleTable
/-! # The checked form: random forms miss a false claim rarely -/
noncomputable section
namespace Graupel.Seeded
open Common Classical Finset Matrix Scheme
open scoped ENNReal

/-- A uniform point lies in the kernel of an additive map onto `W` with chance `1/|W|`. -/
theorem mean_kernel {A W : Type} [Fintype A] [AddCommGroup A] [Fintype W] [AddCommGroup W] (φ : A →+ W)
    (h : Function.Surjective φ) : mean (unif A) (fun a => ind (φ a = 0)) = (Fintype.card W : ℝ≥0∞)⁻¹ := by
  have same : ∀ w, mean (unif A) (fun a => ind (φ a = w)) = mean (unif A) fun a => ind (φ a = 0) := fun w => by
    obtain ⟨b, rfl⟩ := h w
    rw [← unif_map_add b, mean_map, unif_map_add b]
    exact mean_congr _ fun a _ => ind_congr (by simp)
  have total : ∑ w : W, mean (unif A) (fun a => ind (φ a = w)) = 1 := by
    rw [← mean_sum, ← mean_const (unif A) 1]
    refine mean_congr _ fun a _ => ?_
    simp [ind]
  simp only [same, sum_const, card_univ, nsmul_eq_mul] at total
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact total)

/-- Uniform forms modulo a prime vanish on a vector other than zero with chance `p^-r`. -/
theorem mean_forms {p r d : ℕ} [NeZero p] (hp : p.Prime) {δ : Fin d → ZMod p} (hδ : δ ≠ 0) :
    mean (unif (Matrix (Fin r) (Fin d) (ZMod p))) (fun F => ind (F *ᵥ δ = 0)) = ((p ^ r : ℕ) : ℝ≥0∞)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hδ
  let φ : Matrix (Fin r) (Fin d) (ZMod p) →+ (Fin r → ZMod p) := ⟨⟨fun F => F *ᵥ δ, zero_mulVec δ⟩, fun F F' => add_mulVec F F' δ⟩
  have hφ : Function.Surjective φ := fun w => ⟨of fun a b' => if b' = b then w a * (δ b)⁻¹ else 0, by
    funext a
    have hb : δ b ≠ 0 := hb
    simp [φ, mulVec, dotProduct, hb]⟩
  have := mean_kernel φ hφ
  simpa [φ, ZMod.card] using this

set_option exponentiation.threshold 3000 in
theorem inv_le_bound {x : ℕ} (h : 2 ^ 2659 ≤ x ^ 10) : (x : ℝ≥0∞)⁻¹ ≤ .ofReal (2 ^ (-265.9 : ℝ)) := by
  have hx : 0 < x := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_pow (by norm_num)] at h
    exact absurd h (Nat.not_le.2 (Nat.two_pow_pos _))
  have h1 : (2 : ℝ) ^ (265.9 : ℝ) ≤ x := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (265.9 : ℝ) * (10 : ℕ) = (2659 : ℕ) by norm_num,
      Real.rpow_natCast]
    exact_mod_cast h
  rw [Real.rpow_neg (by norm_num), ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.inv_le_inv,
    ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal h1

theorem checkedForm : CheckedForm := by
  intro N e f S Q A hA
  let W : (x : S.Query) → S.Forms x.1 → Prop := fun x F => F *ᵥ x.1.value = F *ᵥ x.2 ∧ x.1.value ≠ x.2
  have hw : ∀ x : S.Query, mean (unif (S.Forms x.1)) (fun F => ind (W x F)) ≤ .ofReal (2 ^ (-265.9 : ℝ)) := fun ⟨z, u⟩ => by
    by_cases hz : z.value = u
    · rw [(mean_ind_eq_zero _ _).2 fun F _ h => h.2 hz]; exact zero_le
    have hp : (S.modulus z.s : ℕ).Prime := by
      rcases z.prime with h | h <;> rw [h] <;> norm_num [q]
    refine (mean_ind_mono _ (E' := fun F => F *ᵥ (z.value - u) = 0) fun F _ h => ?_).trans ?_
    · rw [mulVec_sub, h.1, sub_self]
    · rw [mean_forms hp (sub_ne_zero.2 hz)]
      refine inv_le_bound ?_
      rcases z.prime with h | h
      · rw [if_neg (by rw [h]; norm_num [q]), h]; decide +kernel
      · rw [if_pos h, h]; decide +kernel
  have h := ro_rare (fun x : S.Query => unif (S.Forms x.1)) hw A hA.law fun _ => none
  rw [ind_neg (by simp), zero_add, mean_ind] at h
  have h2 := (MeasureTheory.OuterMeasure.mono _ (s₁ := {((m, t, run), table) | Reads m ∧ IsTrue m t ∧
      Run m (fun z => table ⟨z, t z.s⟩) named run ∧ #(corrupted run) ≤ f ∧ ∃ x ∈ run, ¬ x.True m t}) ?_).trans h
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top Q) ENNReal.ofReal_ne_top) h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this
  · rintro ⟨⟨m, t, run⟩, table⟩ ⟨hm, ht, hrun, hc, x, hx, hfalse⟩
    by_contra hno
    refine hfalse (oneTranscript N e f S m _ t run hm ht (fun z F hF hz => ?_) hrun hc x hx)
    by_contra hne
    exact hno ⟨⟨z, t z.s⟩, F, hF, hz, hne⟩
end Graupel.Seeded
