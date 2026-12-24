import Ml87.Glaze.Common.Tools.RingSlots
import Ml87.Glaze.Common.Tools.Rounding
import Ml87.Glaze.Common.Tools.Mean
import Common.Laws
-- A copy of `Common.Tools.EntropyClash`, cut to what is used here, with no constant changed.
/-! # Events at many independent places, and a uniform value near a short integer -/
noncomputable section
namespace Common.Entropy
open Classical Finset Function Slots
open Negacyclic (modNat_pair pair_div_mod)
open scoped ENNReal
variable {α β : Type} {n : ℕ}

/-- Each place of Q must meet an event that the places outside Q choose, and that has chance at most c. -/
theorem each_events (p : Fin n → PMF α) (Q : Finset (Fin n)) (E : (Fin n → α) → Fin n → α → Prop) (c : ℝ≥0∞)
    (hE : ∀ v v', (∀ k ∉ Q, v k = v' k) → E v = E v') (hc : ∀ v k, mean (p k) (fun a => ind (E v k a)) ≤ c) :
    mean (each n p) (fun v => ind (∀ k ∈ Q, E v k (v k))) ≤ c ^ #Q := by
  suffices h : ∀ Q' : Finset (Fin n), Q' ⊆ Q → mean (each n p) (fun v => ind (∀ k ∈ Q', E v k (v k))) ≤ c ^ #Q' from
    h Q Subset.rfl
  intro Q'
  induction Q' using Finset.induction_on with
  | empty => intro _; simp
  | insert i Q' hi ih =>
    intro hs
    have hiQ : i ∈ Q := hs (mem_insert_self _ _)
    rw [mean_each_update p i, mean_comm, card_insert_of_notMem hi, pow_succ']
    refine le_trans (mean_mono _ (g' := fun v => c * ind (∀ k ∈ Q', E v k (v k))) fun v _ => ?_) ?_
    · have e : ∀ a, E (update v i a) = E v := fun a =>
        hE _ _ fun k hk => update_of_ne (by rintro rfl; exact hk hiQ) _ _
      have e2 : ∀ a, ind (∀ k ∈ insert i Q', E (update v i a) k (update v i a k)) =
          ind (∀ k ∈ Q', E v k (v k)) * ind (E v i a) := by
        intro a
        rw [← ind_and, e, forall_mem_insert, update_self, and_comm]
        congr 2
        exact propext (forall₂_congr fun k hk => by rw [update_of_ne (by rintro rfl; exact hi hk)])
      simp only [e2, mean_mul]
      rw [mul_comm]
      exact mul_le_mul_left (hc v i) _
    · rw [mean_mul]
      exact mul_le_mul_right (ih ((subset_insert _ _).trans hs)) _

theorem window (a : Fq) : mean (unif Fq) (fun x => ind (∃ z : ℤ, |z| ≤ 600000 ∧ a + x = z)) ≤ 1 / 4 := by
  have h := mean_unif_set (α := Fq) ((fun z : ℤ => (z : Fq) - a) '' (Finset.Icc (-600000) 600000 : Finset ℤ)) 1200001
    ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard]; simp))
  refine le_trans (mean_mono _ fun x _ => ind_mono ?_) (h.trans ?_)
  · rintro ⟨z, hz, e⟩
    exact ⟨z, by simpa [abs_le] using hz, by simp [← e]⟩
  · rw [ZMod.card, ENNReal.div_le_iff (by simp [q]) (by simp), one_div, mul_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num [q]

end Common.Entropy
