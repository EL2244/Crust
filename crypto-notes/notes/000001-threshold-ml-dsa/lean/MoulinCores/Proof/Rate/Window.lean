import MoulinCores.Proof.Rate.Plan
import Common.Tools.GaussVec

/-! # The share of the window -/
noncomputable section
namespace MoulinCores.Rate
open Common Common.Gauss Function Classical
open Finset hiding image
open scoped ENNReal
variable {p : Profile}

theorem ind_all {ι : Type} [Fintype ι] (E : ι → Prop) : ind (∀ i, E i) = ∏ i, ind (E i) := by
  by_cases h : ∀ i, E i
  · rw [ind_pos h, prod_eq_one fun i _ => ind_pos (h i)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [ind_neg h, prod_eq_zero (mem_univ i) (ind_neg hi)]

/-- The share of the window is the product of its shares at the places. -/
theorem windowShare_eq (p : Profile) : windowShare p = ∏ i, mean (unif Fq) fun v => ind (p.Inside i v) := by
  rw [windowShare, unif_pi, ← mean_each_prod (fun _ => unif Fq) fun i v => ind (p.Inside i v)]
  simp only [ind_all]

/-- At most 6,784 residues lie outside the window of a place. -/
theorem outside_le (h : p.Priced) (i : Place) : mean (unif Fq) (fun v => ind ¬ p.Inside i v) ≤ (6784 : ℕ) / (q : ℕ) := by
  have c := h.2.2.2 i
  have := mean_unif_set {v : Fq | ¬ p.Inside i v} 6784 (by
    let a := p.above i + 3136; let b := p.below i + 3136
    have sub : {v : Fq | ¬ p.Inside i v} ⊆ ((range a ∪ Ico (q - b) q).image (Nat.cast : ℕ → Fq) : Finset Fq) := fun v hv => by
      have lt := v.val_lt
      simp only [Set.mem_setOf_eq, Profile.Inside] at hv
      refine mem_coe.2 (mem_image.2 ⟨v.val, ?_, ZMod.natCast_zmod_val v⟩)
      simp only [mem_union, mem_range, mem_Ico, a, b]
      omega
    refine (Set.encard_le_encard sub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    have : #((range a ∪ Ico (q - b) q).image (Nat.cast : ℕ → Fq)) ≤ 6784 :=
      card_image_le.trans ((card_union_le _ _).trans (by rw [card_range, Nat.card_Ico]; simp only [a, b]; omega))
    exact_mod_cast this)
  rwa [ZMod.card] at this

theorem inside_ge (h : p.Priced) (i : Place) : .ofReal ((q - 6784) / q) ≤ mean (unif Fq) fun v => ind (p.Inside i v) := by
  have one := mean_ind_add_not (unif Fq) (p.Inside i)
  have e : ENNReal.ofReal ((q - 6784) / q) + (6784 : ℕ) / (q : ℕ) = 1 := by
    rw [← ENNReal.ofReal_natCast 6784, ← ENNReal.ofReal_natCast q, ← ENNReal.ofReal_div_of_pos (by norm_num [q]),
      ← ENNReal.ofReal_add (by norm_num [q]) (by positivity), ← ENNReal.ofReal_one]
    congr 1; norm_num [q]
  refine (ENNReal.add_le_add_iff_right (a := (6784 : ℕ) / (q : ℕ)) (ENNReal.div_ne_top (by simp) (by simp [q]))).1 ?_
  rw [e, ← one]
  exact add_le_add_right (outside_le h i) _

theorem share_power : 2882 * 8380417 ^ 1536 ≤ 10000 * 8373633 ^ 1536 := by decide +kernel

theorem windowShare_ge : WindowShare := fun p h => by
  rw [windowShare_eq]
  refine le_trans ?_ (prod_le_prod' fun i _ => inside_ge h i)
  rw [prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num [q])]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (2882 : ℝ) * 8380417 ^ 1536 ≤ 10000 * 8373633 ^ 1536 := by exact_mod_cast share_power
  rw [show ((q : ℕ) - 6784 : ℝ) / (q : ℕ) = 8373633 / 8380417 by norm_num [q], show 6 * 256 = 1536 from rfl, div_pow,
    le_div_iff₀ (by positivity)]
  generalize (8380417 : ℝ) ^ 1536 = x at *
  generalize (8373633 : ℝ) ^ 1536 = y at *
  linarith

end MoulinCores.Rate
