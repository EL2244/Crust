import Seed.Statement.Mac
/-! # Hankel matrices are exactly universal

For a fixed nonzero d the map from g to hankel w g d is linear and onto, so all of its fibres have one size. -/
noncomputable section
namespace Seed
open Classical Finset
variable {F : Type} [Field F]

/-- The Hankel product as a linear map of g. -/
def hankelIn (w c : ℕ) {m : ℕ} (d : Fin m → F) : (Fin c → F) →ₗ[F] (Fin w → F) where
  toFun g := hankel w g d
  map_add' g g' := by
    ext i
    simp only [hankel, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp [add_mul]
  map_smul' a g := by
    ext i
    simp only [hankel, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp [mul_assoc]

/-- Places w values at the positions from a on. -/
def placeAt (w c a : ℕ) : (Fin w → F) →ₗ[F] (Fin c → F) where
  toFun u l := if h : a ≤ l.val ∧ l.val - a < w then u ⟨_, h.2⟩ else 0
  map_add' u u' := by ext l; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' b u := by ext l; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

theorem hankelIn_surjective {w c m : ℕ} (hc : w + m ≤ c + 1) {d : Fin m → F} (hd : d ≠ 0) :
    Function.Surjective (hankelIn w c d) := by
  obtain ⟨a, ha, hmin⟩ := exists_min_image {j | d j ≠ 0} id (by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hd
    exact ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩)
  have ha := (mem_filter.1 ha).2
  have inj : Function.Injective ((hankelIn w c d).comp (placeAt w c a)) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hne
    obtain ⟨t, ht, hmax⟩ := exists_max_image {i | u i ≠ 0} id (by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
      exact ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩)
    have ht := (mem_filter.1 ht).2
    have := congrFun hu t
    simp only [hankelIn, hankel, placeAt, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    rw [sum_eq_single a] at this
    · have h1 : t.val + a.val < c := by omega
      rw [dif_pos h1, dif_pos ⟨by simp, by simp⟩] at this
      simp only [Nat.add_sub_cancel, Fin.eta] at this
      exact mul_ne_zero ht ha this
    · intro j _ hj
      by_cases hdj : d j = 0
      · rw [hdj, mul_zero]
      have h1 : a < j := lt_of_le_of_ne (hmin j (mem_filter.2 ⟨mem_univ _, hdj⟩)) hj.symm
      split_ifs with h2 h3
      · by_contra h4
        have h5 := hmax _ (mem_filter.2 ⟨mem_univ _, left_ne_zero_of_mul h4⟩)
        simp only [id, Fin.le_def, Fin.lt_def] at h5 h1
        omega
      · exact zero_mul _
      · exact zero_mul _
    · simp
  exact Function.Surjective.of_comp (g := placeAt w c a) (LinearMap.injective_iff_surjective.1 inj)

/-- An additive map onto a finite group takes each value equally often. -/
theorem share_fibre {G W : Type} [AddCommGroup G] [AddCommGroup W] [Fintype G] [Fintype W] (L : G →+ W)
    (hL : Function.Surjective L) (y : W) : share (fun g => L g = y) = 1 / Fintype.card W := by
  have eq : ∀ y', #{g | L g = y'} = #{g | L g = y} := fun y' => by
    obtain ⟨z, hz⟩ := hL (y - y')
    refine card_bij (fun g _ => g + z) (fun g hg => ?_) (fun _ _ _ _ h => add_right_cancel h) fun g hg => ⟨g - z, ?_, by simp⟩
    · simp [hz, (mem_filter.1 hg).2]
    · simp [hz, (mem_filter.1 hg).2]
  have tot : Fintype.card G = Fintype.card W * #{g | L g = y} := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := L) (t := univ) fun _ _ => mem_univ _]
    simp only [eq, sum_const, card_univ, smul_eq_mul]
  have h1 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h2 : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  unfold share
  rw [div_eq_div_iff h1.ne' h2.ne', one_mul, mul_comm]
  convert (congrArg (Nat.cast (R := ℝ)) tot).symm using 1
  push_cast
  congr!

theorem hankelUniversal (F : Type) [Field F] [Fintype F] : HankelUniversal F := fun w c m hc d y hd => by
  have := share_fibre (hankelIn w c d).toAddMonoidHom (hankelIn_surjective hc hd) y
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at this
  exact this
end Seed
