import Common.Regularity.Proof.FewNorm
import LowerBounds.Reductions.Proof.Stock
import LowerBounds.Reductions.Statement.OneKey
/-! # One short preimage, by a count -/
set_option maxRecDepth 100000
noncomputable section
namespace LowerBounds.Reductions
open Common Common.Regularity.Ring Classical Finset
open scoped ENNReal

/-- An additive map onto a finite group takes each value with the same chance. -/
theorem hom_point {X W : Type} [AddCommGroup X] [AddCommGroup W] [Fintype X] [Fintype W] (f : X →+ W)
    (hf : Function.Surjective f) (w : W) : mean (unif X) (fun x => ind (f x = w)) ≤ (Fintype.card W : ℝ≥0∞)⁻¹ := by
  have c : Fintype.card X = Fintype.card W * #{x | f x = w} := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => mem_univ _,
      sum_congr rfl fun y _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf w), sum_const, smul_eq_mul, card_univ]
  refine (mean_unif_set {x | f x = w} #{x | f x = w} (by
    rw [← Set.encard_coe_eq_coe_finsetCard]; exact Set.encard_le_encard fun x hx => by simpa using hx)).trans ?_
  rw [c, Nat.cast_mul, ENNReal.div_le_iff_le_mul (.inr (by simp)) (.inl (by finiteness)), ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- A nonzero element with coefficients up to 8 does not vanish at 150 of the 256 roots. -/
theorem many_roots {a : Fin 256 → ℤ} (ha : a ≠ 0) (hs : ∀ k, (a k).natAbs ≤ 8) :
    ∃ J : Finset (Fin 256), #J = 150 ∧ ∀ i ∈ J, ev (rt i) (fun k => (a k : Fq)) ≠ 0 := by
  have h : 150 ≤ #{i | ev (rt i) (fun k => (a k : Fq)) ≠ 0} := by
    by_contra h
    have c := card_filter_add_card_filter_not (s := univ) fun i => ev (rt i) (fun k => (a k : Fq)) = 0
    rw [card_univ, Fintype.card_fin] at c
    obtain ⟨j, hj⟩ := Regularity.Few.large_entry (d := 256) (by decide +kernel) (by decide +kernel) rt_pow rt_injective ha
      (S := {i | ev (rt i) (fun k => (a k : Fq)) = 0}) (fun k hk => (mem_filter.1 hk).2) (n := 107) (B := 8)
      (by simp only [ne_eq] at h; omega) (by decide +kernel)
    exact absurd (hs j) (not_le.2 hj)
  obtain ⟨J, hJ, c⟩ := exists_subset_card_eq h
  exact ⟨J, c, fun i hi => (mem_filter.1 (hJ hi)).2⟩

/-- The image of a fixed vector takes a given value with chance at most `q^(-6 |J|)`, if one of its elements does not vanish
on `J`. -/
theorem image_point (x : Vec 5 Fq) (j : Fin 5) (J : Finset (Fin 256)) (hJ : ∀ i ∈ J, ev (rt i) (elt x j) ≠ 0) (w : Vec 6 Fq) :
    mean (unif Mat) (fun A => ind (A.app x = w)) ≤ (((q ^ #J) ^ 6 : ℕ) : ℝ≥0∞)⁻¹ := by
  let f : Mat →+ (Fin 6 → J → Fq) := AddMonoidHom.mk' (fun A r i => ev (rt i) (elt (A.app x) r)) fun A B => by
    funext r i
    simp only [Regularity.add_app, ev, elt, Pi.add_apply, add_mul, sum_add_distrib]
  have := hom_point f (fun T => ⟨fun r j' => if j' = j then
      evE.symm fun i => if h : i ∈ J then T r ⟨i, h⟩ / ev (rt i) (elt x j) else 0 else 0, funext fun r => funext fun i => by
    show ev (rt i) (elt (Mat.app _ x) r) = _
    rw [ev_elt_app (rt_pow _), sum_eq_single j (fun j' _ h => by rw [if_neg h]; simp [ev]) (by simp), if_pos rfl,
      ← evE_apply, Equiv.apply_symm_apply, dif_pos i.2, div_mul_cancel₀ _ (hJ i i.2)]⟩)
    fun r i => ev (rt i) (elt w r)
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_fin] at this
  exact (mean_ind_mono _ fun A _ e => by rw [← e]; rfl).trans this

/-- The integer vectors with coefficients up to 8. -/
def small (n : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Icc (-8) 8
theorem card_small (n : ℕ) : #(small n) = 17 ^ n := by simp [small]
theorem mem_small {n : ℕ} {v : Fin n → ℤ} : v ∈ small n ↔ size v ≤ 8 := by
  rw [small, Fintype.mem_piFinset, size_le_iff]
  exact forall_congr' fun i => by rw [mem_Icc]; omega

attribute [local irreducible] small
theorem mem_pairs {n m : ℕ} {d : (Fin n → ℤ) × (Fin m → ℤ)} :
    d ∈ (small n).erase 0 ×ˢ small m ↔ (d.1 ≠ 0 ∧ size d.1 ≤ 8) ∧ size d.2 ≤ 8 := by
  rw [mem_product, mem_erase, mem_small, mem_small]
theorem card_pairs (n m : ℕ) : #((small n).erase 0 ×ˢ small m) ≤ 17 ^ n * 17 ^ m := by
  rw [card_product, card_small]
  exact Nat.mul_le_mul_right _ (card_erase_le.trans (card_small _).le)

theorem union_small {a b c : ℕ} (hb : 0 < b) (h : a * 2 ^ c ≤ b) {m : ℕ} (hm : m ≤ a) :
    (m : ℝ≥0∞) * (b : ℝ≥0∞)⁻¹ ≤ 1 / 2 ^ c := by
  rw [← div_eq_mul_inv, one_div]; exact frac hb ((Nat.mul_le_mul_right _ hm).trans h)

theorem oneShortKey : OneShortKey := by
  rw [OneShortKey, chance_eq]
  refine (mean_ind_mono _ (E' := fun A : Mat => ∃ d ∈ (small (5 * 256)).erase 0 ×ˢ small (6 * 256), A.app (modq d.1) = modq d.2)
    fun A _ h => ?one).trans ((mean_ind_exists_le _ _ _).trans ?two)
  case one =>
    obtain ⟨s, s', ne, h1, h2, h3, h4, e⟩ := h
    have e' : A.app (modq (s.1 - s'.1)) = modq (s'.2 - s.2) := by
      rw [modq_sub, modq_sub, Regularity.app_sub, sub_eq_sub_iff_add_eq_add, add_comm (modq s'.2)]; exact e
    have b1 := size_sub_le s.1 s'.1
    have b2 := size_sub_le s'.2 s.2
    refine ⟨(s.1 - s'.1, s'.2 - s.2), mem_pairs.2 ⟨⟨fun z => ne ?_, b1.trans (by omega)⟩, b2.trans (by omega)⟩, e'⟩
    have z' : s.1 - s'.1 = 0 := z
    have m5 : modq (0 : Vec 5 ℤ) = 0 := funext fun _ => Int.cast_zero
    rw [z', m5, Regularity.app_zero] at e'
    have := centred_modq (s'.2 - s.2) (by simp only [q]; omega)
    rw [← e', centred_zero] at this
    exact Prod.ext (sub_eq_zero.1 z') (sub_eq_zero.1 this.symm).symm
  case two =>
    refine (sum_le_card_nsmul _ _ (((q ^ 150) ^ 6 : ℕ) : ℝ≥0∞)⁻¹ fun d hd => ?_).trans ?_
    · obtain ⟨h0, hs⟩ := (mem_pairs.1 hd).1
      obtain ⟨c, hc⟩ := Function.ne_iff.1 h0
      obtain ⟨J, cJ, hJ⟩ := many_roots (a := elt (n := 5) d.1 c.divNat)
        (Function.ne_iff.2 ⟨c.modNat, by rwa [elt, pair_div_mod]⟩) fun k => size_le_iff.1 hs _
      exact cJ ▸ image_point (modq d.1) c.divNat J hJ _
    · rw [nsmul_eq_mul]
      exact union_small (by positivity) (by decide +kernel) (card_pairs _ _)

end LowerBounds.Reductions
