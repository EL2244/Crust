import Glaze.Menu.Proof.Slots

/-! # The equation of a lane on wires, and the chance that it misses an error -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Menu

open Matrix Finset
open Glaze.Lasting (chance chance_forall)
open scoped Classical

variable {p n np no : ℕ} [Fact p.Prime] {ν : ZMod p}

theorem Wired.matrix_symm (κ : Wired p n np no) (ψ : Form p no) : (κ.matrix ψ).IsSymm := by
  rw [Wired.matrix, IsSymm, transpose_smul, transpose_sum]
  simp only [transpose_smul, transpose_add, transpose_transpose, add_comm]

theorem Wired.matrix_quad (hp : p ≠ 2) (κ : Wired p n np no) (ψ : Form p no) (a : Form p n) :
    a ⬝ᵥ κ.matrix ψ *ᵥ a = ∑ j, ψ j * (a ⬝ᵥ κ.quad j *ᵥ a) := by
  have h2 := two_ne_zero_of_ne hp
  have ht : ∀ j, a ⬝ᵥ (κ.quad j)ᵀ *ᵥ a = a ⬝ᵥ κ.quad j *ᵥ a := fun j => by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  rw [Wired.matrix, smul_mulVec, sum_mulVec, dotProduct_smul, dotProduct_sum, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, ht, smul_eq_mul]
  field_simp
  ring

/-- A weighted sum of fixed errors, not all zero, is uniform. -/
theorem chance_weighted (e : Form p no) (δ : ZMod p) (he : e ≠ 0) :
    chance (fun ψ : Form p no => ∑ j, ψ j * e j = δ) = 1 / (p : ℝ) := by
  obtain ⟨j, hj⟩ : ∃ j, e j ≠ 0 := Function.ne_iff.1 he
  let F : ZMod p → Finset (Form p no) := fun d => univ.filter fun ψ => ∑ j, ψ j * e j = d
  have shift : ∀ (ψ : Form p no) (c : ZMod p),
      ∑ i, (ψ + Pi.single j (c / e j) : Form p no) i * e i = ∑ i, ψ i * e i + c := fun ψ c => by
    have : ∑ i, (Pi.single j (c / e j) : Form p no) i * e i = c := by
      rw [show ∑ i, (Pi.single j (c / e j) : Form p no) i * e i = Pi.single j (c / e j) ⬝ᵥ e from rfl,
        single_dotProduct, div_mul_cancel₀ _ hj]
    simp only [Pi.add_apply, add_mul, sum_add_distrib, this]
  have le : ∀ d d', (F d).card ≤ (F d').card := fun d d' =>
    card_le_card_of_injOn (fun ψ => ψ + Pi.single j ((d' - d) / e j))
      (fun ψ hψ => by
        have := (mem_filter.1 (mem_coe.1 hψ)).2
        refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
        rw [shift, this]
        ring)
      fun _ _ _ _ h => add_right_cancel h
  have tot : Fintype.card (Form p no) = p * (F δ).card := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun ψ : Form p no => ∑ j, ψ j * e j) (t := univ)
      fun _ _ => mem_coe.2 (mem_univ _), sum_congr rfl fun d _ => le_antisymm (le d δ) (le δ d)]
    simp [ZMod.card]
  have hpos : (0 : ℝ) < Fintype.card (Form p no) := by exact_mod_cast Fintype.card_pos
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold chance
  rw [div_eq_div_iff hpos.ne' hp.ne', one_mul, tot, Nat.cast_mul, mul_comm]
  congr

theorem wiredLaneClaim : WiredLaneClaim := by
  intro p n np no _ κ ν hν
  refine ⟨fun ψ t a b sp u ss => ?_, fun L e δ he => ?_⟩
  · intro df ssTrue
    have h1 := slots_sum hν (κ.matrix_symm ψ) a
    rw [κ.matrix_quad (ne_two_of_not_isSquare hν)] at h1
    have h2 : ∑ s, weight ν s * (form ν (κ.matrix ψ) s ⬝ᵥ a) ^ 2 =
        ∑ s, weight ν s * df s ^ 2 + 2 * ∑ s, weight ν s * df s * sp s + ∑ s, weight ν s * sp s ^ 2 := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => by simp only [df]; ring
    have h3 : ∑ j, ψ j * (t j - κ.truth a b j) =
        ∑ j, ψ j * t j - ∑ j, ψ j * (a ⬝ᵥ κ.quad j *ᵥ a) - ∑ j, ψ j * κ.rest a b j := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [Wired.truth]; ring
    rw [h3, Wired.Lf]
    simp only [ssTrue]
    linear_combination h2 - h1
  · rw [chance_forall fun l (ψ : Form p no) => ∑ j, ψ j * e j = δ l]
    simp only [chance_weighted e _ he, prod_const, card_univ, Fintype.card_fin]

set_option exponentiation.threshold 500 in
theorem passClaim : PassClaim := by
  refine ⟨fun p n np no L _ κ ν hν t a b sp u ss ht => ?_, Lasting.lanesClaim.2.1, Lasting.lanesClaim.2.2.1, ?_⟩
  · obtain ⟨hb, hc⟩ := wiredLaneClaim p n np no κ ν hν
    have he : (fun j => t j - κ.truth a b j) ≠ 0 := fun h0 => ht (funext fun j => sub_eq_zero.1 (congrFun h0 j))
    rw [← hc L _ (fun l => ss l - (∑ s, weight ν s * sp l s ^ 2 - u l)) he]
    congr 1
    funext ψ
    refine propext (forall_congr' fun l => ?_)
    have := hb (ψ l) t a b (sp l) (u l) (ss l)
    simp only at this ⊢
    rw [← sub_eq_zero, this, sub_eq_zero]
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-219.5 : ℝ)), ← Real.rpow_mul (by norm_num),
      show (-219.5 : ℝ) * (2 : ℕ) = -(439 : ℕ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num

end Glaze.Menu

end
