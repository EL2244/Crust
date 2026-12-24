import Ml87.Glaze.Moulin.Proof.Engine.FactsCo
import Ml87.Glaze.Moulin.Proof.Engine.SoundPlan
import Ml87.Glaze.Moulin.Proof.First.Mean.Base
-- A copy of `Moulin.Proof.Engine.SoundThird`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
open scoped ENNReal

theorem mean_flat_three {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Nonempty A] [Nonempty B] [Nonempty C]
    [i : Fintype (A × B × C)] (g : A × B × C → ℝ≥0∞) : mean (PMF.uniformOfFintype (A × B × C)) g =
      mean (unif A) fun a => mean (unif B) fun b => mean (unif C) fun c => g (a, b, c) := by
  obtain rfl : i = instFintypeProd _ _ := Subsingleton.elim _ _
  rw [← unif, mean_flat_prod]
  exact mean_congr _ fun a _ => mean_flat_prod fun bc => g (a, bc)
def places (σ : Equiv.Perm (Fin 128)) : Finset (Fin 128) := univ.image fun i : Fin 32 => σ (i.castLE (by omega))
theorem place_inj (σ : Equiv.Perm (Fin 128)) : Function.Injective fun i : Fin 32 => σ (i.castLE (by omega)) :=
  σ.injective.comp (Fin.castLE_injective _)
theorem card_places (σ : Equiv.Perm (Fin 128)) : #(places σ) = 32 := by
  rw [places, card_image_of_injective _ (place_inj σ), card_fin]
theorem co_gamma (c : Coin3) (n : Fin 128) : co (challenge c) (128 * n) =
    ∑ i : Fin 32, if c.1 (i.castLE (by omega)) = n then (if c.2 i then -1 else 1) else 0 := by
  rw [challenge, co_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [co_smul, co_Z_pow (by omega), mul_ite, mul_one, mul_zero]
  exact if_congr ⟨fun h => Fin.ext (by omega), fun h => by rw [h]⟩ rfl rfl
theorem co_gamma_place (c : Coin3) (i : Fin 32) :
    co (challenge c) (128 * c.1 (i.castLE (by omega))) = if c.2 i then -1 else 1 := by
  rw [co_gamma, sum_eq_single i (fun b _ hb => if_neg fun h => hb (place_inj c.1 h)) (by simp), if_pos rfl]
theorem mem_places (c : Coin3) (n : Fin 128) : n ∈ places c.1 ↔ co (challenge c) (128 * n) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := mem_image.1 h
    rw [co_gamma_place]; split_ifs <;> omega
  · intro h
    rw [co_gamma] at h
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
    exact mem_image.2 ⟨i, mem_univ _, by_contra fun e => hi (if_neg e)⟩
theorem places_chance (S : Finset (Fin 128)) (hS : #S = 32) :
    (Nat.choose 128 32 : ℝ≥0∞) * mean (unif (Equiv.Perm (Fin 128))) (fun σ => if places σ = S then 1 else 0) ≤ 1 := by
  have same : ∀ T ∈ powersetCard 32 (univ : Finset (Fin 128)),
      mean (unif (Equiv.Perm (Fin 128))) (fun σ => if places σ = T then 1 else 0) =
      mean (unif (Equiv.Perm (Fin 128))) fun σ => if places σ = S then 1 else 0 := by
    intro T hT
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq S T (hS.trans (mem_powersetCard.1 hT).2.symm)
    rw [← mean_flat_perm (Equiv.mulLeft τ)]
    refine mean_congr _ fun σ _ => if_congr ?_ rfl rfl
    have : places (Equiv.mulLeft τ σ) = (places σ).map τ.toEmbedding := by
      rw [map_eq_image, places, places, image_image]; rfl
    rw [this, ← hτ, map_inj]
  have h := sum_congr rfl same
  rw [sum_const, card_powersetCard, card_fin, nsmul_eq_mul, ← mean_sum] at h
  rw [← h]
  refine mean_le_one _ fun σ => ?_
  rw [sum_ite_eq]; split_ifs <;> simp
theorem gamma_chance (c0 : Coin3) : mean (unif Coin3) (fun c => if challenge c0 = challenge c then 1 else 0) ≤
    1 / (Nat.choose 128 32 * 2 ^ 32 : ℕ) := by
  have h1 : mean (unif Coin3) (fun c => if challenge c0 = challenge c then 1 else 0) ≤
      (2 ^ 32 : ℝ≥0∞)⁻¹ * mean (unif (Equiv.Perm (Fin 128))) fun σ => if places σ = places c0.1 then 1 else 0 := by
    rw [mean_flat_prod, ← mean_mul]
    refine mean_mono _ fun σ _ => ?_
    split_ifs with h
    · let s : Fin 32 → Bool := fun i => co (challenge c0) (128 * σ (i.castLE (by omega))) = -1
      refine (mean_mono _ (g' := fun b => if b = s then 1 else 0) fun b _ => ?_).trans (le_of_eq ?_)
      · split_ifs with e e'
        · rfl
        · refine (e' (funext fun i => ?_)).elim
          have := co_gamma_place (σ, b) i
          simp only [s, e, this]
          rcases Bool.eq_false_or_eq_true (b i) with h | h <;> simp [h]
        all_goals exact zero_le
      · have := mean_flat_point s
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at this
        rw [mul_one]; convert this
    · refine (mean_le _ fun b _ => ?_).trans_eq (mul_zero _).symm
      rw [if_neg fun e => h (Finset.ext fun n => by rw [mem_places (σ, b), mem_places c0, e])]
  have h2 := places_chance _ (card_places c0.1)
  have h0 : Nat.choose 128 32 ≠ 0 := (Nat.choose_pos (by omega)).ne'
  generalize Nat.choose 128 32 = C at h0 h2 ⊢
  refine h1.trans ?_
  rw [one_div, Nat.cast_mul, ENNReal.mul_inv (by simp [h0]) (by simp), mul_comm, Nat.cast_pow, Nat.cast_ofNat]
  gcongr
  exact ENNReal.le_inv_iff_mul_le.2 (by rwa [mul_comm])
theorem thirdCoin : ThirdCoin := fun G p => by
  let : Fintype (Coin1 G) := .ofFinite _
  let : Fintype Coin2 := .ofFinite _
  rw [odds, mean_flat_three]
  refine mean_le _ fun _ _ => mean_le _ fun _ _ => ?_
  by_cases h : ∃ c0, p (challenge c0)
  · obtain ⟨c0, h0⟩ := h
    refine (mean_mono _ fun c _ => ?_).trans (gamma_chance c0)
    split_ifs with e e'
    · rfl
    · exact (e' (e.2 c0 h0)).elim
    all_goals exact zero_le
  · exact mean_le _ fun c _ => by rw [if_neg fun e => h ⟨c, e.1⟩]; exact zero_le
end Moulin.Engine.Sound
