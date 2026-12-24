import Rime.Mldsa87.Proof.Commitments.ChainD
import Rime.Mldsa87.Proof.Commitments.InterpB
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function
open scoped ENNReal NNReal
open Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)

theorem factors_le {b cc ch y C : ℝ} {n : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ cc) (hh : 1 ≤ ch) (hy : 0 < y)
    (h : (cc * ch * b ^ (n + 1)) ^ 2 * (1 + y) ≤ C) :
    1 ≤ ch * b ^ n ∧ (cc * (ch * b ^ n)) ^ 2 * (1 + y) ≤ C ∧ b * (1 + y) ≤ C ∧ 1 ≤ C := by
  have hK : 1 ≤ ch * b ^ n := one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ hb)
  have e : cc * ch * b ^ (n + 1) = cc * (ch * b ^ n) * b := by ring
  rw [e] at h
  generalize ch * b ^ n = K at *
  have cK : 1 ≤ cc * K := one_le_mul_of_one_le_of_one_le hc hK
  generalize cc * K = P at *
  have y1 : 0 ≤ 1 + y := by linarith
  have k₁ : P ^ 2 ≤ (P * b) ^ 2 := pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hb) 2
  have k₂ : b ≤ (P * b) ^ 2 := (le_mul_of_one_le_left (by linarith) cK).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le cK hb) two_ne_zero)
  have k₃ := (mul_le_mul_of_nonneg_right k₂ y1).trans h
  exact ⟨hK, (mul_le_mul_of_nonneg_right k₁ y1).trans h, k₃,
    (one_le_mul_of_one_le_of_one_le hb (by linarith)).trans k₃⟩
theorem close_le {B E C Z η p g₁ m₁ m₀ f₀ f₁ s su bad μ G : ℝ} (hB : 0 ≤ B) (E1 : 1 ≤ E) (C1 : 1 ≤ C) (Z0 : 0 ≤ Z)
    (Z1 : Z ≤ E * C) (η0 : 0 ≤ η) (η1 : η ≤ 1) (G0 : 0 ≤ G) (f0 : 0 ≤ f₁) (su0 : 0 ≤ su) (b0 : 0 ≤ bad) (hs : s ≤ su)
    (hμ : μ ≤ G) (s₁ : p ≤ B * g₁) (s₂ : g₁ ≤ m₁) (s₃ : m₁ = m₀ + η * s) (s₄ : m₀ ≤ f₀ + bad)
    (hI : f₀ ≤ E * f₁ + (1 - η) * Z * μ) : p ≤ B * E * C * (f₁ + ((1 - η) * G + (η * su + bad))) := by
  have EC : 1 ≤ E * C := one_le_mul_of_one_le_of_one_le E1 C1
  have η2 : 0 ≤ 1 - η := by linarith
  have s₅ := mul_le_mul_of_nonneg_left hs η0
  have s₆ := mul_le_mul_of_nonneg_left hμ (mul_nonneg η2 Z0)
  have s₇ := mul_le_mul_of_nonneg_right Z1 (mul_nonneg η2 G0)
  have s₈ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left f0 C1) (show 0 ≤ E by linarith)
  have s₉ : η * su + bad ≤ E * C * (η * su + bad) := le_mul_of_one_le_left (by positivity) EC
  rw [mul_assoc B, mul_assoc B]
  exact s₁.trans (mul_le_mul_of_nonneg_left (by linarith) hB)

open Rime.Lemmas.OneRound.Tok.Hop in
theorem jo : JO := by
  intro 𝒜 Rm X Gf U Y Cn Dm Dt Hn M ι n _ _ _ _ _ _ _ _ _ _ _ _ H J b cc ch C c x e y err I z u h₁ h₂ h₃ h₄ hb hcc hch hy he
    hC hS hP hJ hV hG hN hz ρ
  have F : H.Fine := ⟨h₁, h₂, h₃, h₄, hV⟩
  obtain ⟨hK, k₁, k₂, C1⟩ := factors_le (b := b) (cc := cc) (ch := ch) hb hcc hch hy hC
  have C0 : 0 < C := by linarith
  obtain ⟨Z, Z0, Z1, hI⟩ := interp n H.η₁ C (fun κ => H.good fun A => W (H.V A) (H.typed A κ))
    (fun κ => H.signed J I z u b cc (ch * b ^ n) y κ / C + H.fixed I u err x e y)
    (fun κ θ => H.part false true κ θ + H.part false false κ θ) (fun κ θ => H.part true true κ θ + H.part true false κ θ)
    h₂ C1 (fun κ θ => add_nonneg good_nonneg good_nonneg)
    (fun κ θ => by obtain ⟨v, -, h⟩ := value_split F κ θ; rw [h, h]; ring)
    (fun κ θ => by obtain ⟨v, v0, h⟩ := value_split F κ θ; rw [h]; exact le_add_of_nonneg_left (mul_nonneg h₁.le v0))
    (fun κ θ => by obtain ⟨v, v0, h⟩ := value_split F κ θ; rw [h]; exact le_add_of_nonneg_left (mul_nonneg h₁.le v0))
    (step_le F hb hcc hK hy he k₁ k₂ C0 hS hP hJ hG hN hz)
  have hμ := mean_le_terms (J := J) (I := I) (z := z) (u := u) (B := H.fixed I u err x e y) F ρ (show (1 : ℝ) ≤ b from hb)
    (show (1 : ℝ) ≤ cc from hcc) hK hy k₁ k₂ C0
  have w1 : ∀ A μ, W (H.V A) μ ≤ 1 := fun A => W_le_one (hV A).mass
  have s₁ : H.before ≤ (b ^ n : ℝ≥0) * H.good fun A => W (H.V A) (H.first A 0) :=
    good_le_mul (fun A => w1 A _) fun A hA => by
      rw [ENNReal.coe_pow]; exact H.drop F b hb hS A hA
  rw [NNReal.coe_pow] at s₁
  have r0 := ratio_nonneg F
  have e0 := err_nonneg hN
  have bad0 := bad_nonneg (H := H)
  have lost0 := lost_nonneg (H := H)
  have h := close_le (f₁ := H.after) (su := H.termU) (by positivity)
    (Real.one_le_exp (mul_nonneg (by linarith) (Nat.cast_nonneg n))) C1 Z0 Z1 h₁.le h₂
    (add_nonneg (add_nonneg (add_nonneg (mul_nonneg r0 (le_max_left _ _)) (mul_nonneg h₁.le
      (add_nonneg (le_max_left _ _) (le_max_left _ _)))) (le_max_left _ _)) (by unfold fixed; positivity))
    ENNReal.toReal_nonneg (le_max_left _ _) bad0 (le_max_right _ _) hμ s₁
    (good_le_mean fun A => w1 A _) (H.cols F) (mean_le_good fun A => w1 A (H.typed A fun _ => false)) hI
  refine h.trans_eq ?_
  simp only [grow, tok, fixed, ρ, termA, termS, termN, termU]
  ring_nf
end Rime.Lemmas.OneRound.Tok
