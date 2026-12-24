import Rime.Mldsa87.Proof.Commitments.ChainC
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function
open scoped ENNReal NNReal
open Rime.Lemmas.Binding

theorem part_le {a C g : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ C) (hC : 0 < C) : a / C * g ≤ max 0 g := by
  rcases le_total 0 g with hg | hg
  · exact (mul_le_of_le_one_left hg ((div_le_one hC).2 h1)).trans (le_max_right _ _)
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hg).trans (le_max_left _ _)

variable {𝒜 Rm X Gf U Y Cn Dm Dt Hn M : Type} {n : ℕ} [Fintype M] [AddCommGroup Rm] [AddCommGroup Dm] [Fintype Y]
namespace Hop
variable [Fintype U] [Nonempty U] [Nonempty Y] [Fintype Cn] [Nonempty Cn] [Fintype Dm] [Inhabited X] [Inhabited Gf]
  {H : Hop 𝒜 Rm X Gf U Y Cn Dm Dt Hn M n} {ι : Type} {J : Bool → 𝒜 → Challenge n Rm U Dm Hn} {I : Finset ι}
  {z u : ι → ℝ}

theorem mean_le_terms (F : H.Fine) (ρ : PMF (Fin n → Bool)) {C y b cc K B : ℝ} (hb : 1 ≤ b) (hcc : 1 ≤ cc)
    (hK : 1 ≤ K) (hy : 0 < y) (k₁ : (cc * K) ^ 2 * (1 + y) ≤ C) (k₂ : b * (1 + y) ≤ C) (C0 : 0 < C) :
    ∑ κ, (ρ κ).toReal * (H.signed J I z u b cc K y κ / C + B) ≤
      H.share / H.η₁ * H.termA ρ J I z u + H.η₁ * H.termS ρ + H.termN ρ + B := by
  have cK : 1 ≤ cc * K := one_le_mul_of_one_le_of_one_le hcc hK
  have q₀ : cc * K ≤ C := ((le_self_pow₀ cK two_ne_zero).trans
    (le_mul_of_one_le_right (by positivity) (by linarith))).trans k₁
  have a₁ : cc * K ^ 2 * (1 + y) ≤ C := le_trans (by
    have : 0 ≤ cc * K ^ 2 * (1 + y) := by positivity
    nlinarith) k₁
  have a₂ : cc ≤ C := (le_mul_of_one_le_right (by positivity) hK).trans q₀
  have a₃ : b ≤ C := (le_mul_of_one_le_right (by positivity) (by linarith)).trans k₂
  have h := mean_split (C := C) (B := B) (α := cc * K ^ 2 * (1 + y) * H.η₁) (β := cc * H.η₁)
    (γ := cc * K * (H.share / H.η₁)) (δ := b) (s₁ := H.sumS true) (s₀ := H.sumS false) (a := H.sumA J I z u)
    (d := H.sumN) (sum_toReal ρ)
  simp only [signed, ← mul_assoc (_ : ℝ) H.η₁, ← mul_assoc (cc * K)]
  rw [h, mean_sumS F ρ true, mean_sumS F ρ false, mean_sumA F ρ, mean_sumN F ρ]
  set S₁ := ∑ θ, ∑ θ', H.gap H.PP fun A D => Ex ρ fun κ => H.testS A true θ θ' κ D
  set S₀ := ∑ θ, ∑ θ', H.gap H.PP fun A D => Ex ρ fun κ => H.testS A false θ θ' κ D
  set N := ∑ θ, (H.gap (fun A => (H.S A).PR) (fun A D => Ex ρ fun κ => H.testN A false θ κ D) -
      H.gap (fun A => (H.S A).PR) fun A D => Ex ρ fun κ => H.testN A true θ κ D)
  set chance := fun j b => (Ex H.ν fun A => Ex ρ fun κ => H.testA A (z j) κ (J b A)).toReal
  have eA : ∑ j ∈ I, u j * (chance j true - chance j false) = -∑ j ∈ I, u j * (chance j false - chance j true) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have tA : H.termA ρ J I z u = max 0 (∑ j ∈ I, u j * (chance j false - chance j true)) := rfl
  have tS : H.termS ρ = max 0 (-S₀) + max 0 S₁ := by
    simp only [termS, S₀, S₁]
  have tN : H.termN ρ = max 0 N := by
    simp only [termN, N, Finset.sum_sub_distrib]
  have p₁ := part_le (g := S₁) (by positivity) a₁ C0
  have p₂ := part_le (g := -S₀) (by positivity) a₂ C0
  have p₃ := part_le (g := ∑ j ∈ I, u j * (chance j false - chance j true)) (by positivity) q₀ C0
  have p₄ := part_le (g := N) (by positivity) a₃ C0
  have r := ratio_nonneg F
  have η0 := F.η₁_pos.le
  have e₁ : cc * K ^ 2 * (1 + y) * H.η₁ / C * S₁ = H.η₁ * (cc * K ^ 2 * (1 + y) / C * S₁) := by ring
  have e₂ : cc * H.η₁ / C * S₀ = -(H.η₁ * (cc / C * -S₀)) := by ring
  have e₃ : cc * K * (H.share / H.η₁) / C * (∑ j ∈ I, u j * (chance j true - chance j false)) =
      -(H.share / H.η₁ * (cc * K / C * ∑ j ∈ I, u j * (chance j false - chance j true))) := by rw [eA]; ring
  rw [e₁, e₂, e₃, tA, tS, tN]
  have m₁ := mul_le_mul_of_nonneg_left p₁ η0
  have m₂ := mul_le_mul_of_nonneg_left p₂ η0
  have m₃ := mul_le_mul_of_nonneg_left p₃ r
  linarith
end Hop
end Rime.Lemmas.OneRound.Tok
