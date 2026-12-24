import Graupel.Proof.RangeMain
import Graupel.Proof.RangeNum
open Common
noncomputable section
namespace Graupel.Reshare.Range
open Classical Finset
open Common (mean ind mean_mono mean_add mean_sum ind_or_le)
open scoped ENNReal
variable {α : Type} {Q n : ℕ}

theorem chance_or (p : PMF α) (E E' : α → Prop) : chance p (fun x => E x ∨ E' x) ≤ chance p E + chance p E' := by
  simp only [chance_eq]; rw [← mean_add]; exact mean_mono _ fun _ _ => ind_or_le _ _
theorem chance_exists {ι : Type} [Fintype ι] (p : PMF α) (E : ι → α → Prop) :
    chance p (fun x => ∃ i, E i x) ≤ ∑ i, chance p (E i) := by
  simp only [chance_eq]; rw [← mean_sum]
  refine mean_mono _ fun x _ => ?_
  by_cases h : ∃ i, E i x
  · obtain ⟨i, hi⟩ := h
    refine le_trans (ind_mono fun _ => hi) (single_le_sum (f := fun i => ind (E i x)) (fun _ _ => zero_le) (mem_univ i))
  · rw [show ind (∃ i, E i x) = 0 from if_neg h]; exact zero_le
theorem chance_exists_le {ι : Type} [Fintype ι] (p : PMF α) (E : ι → α → Prop) (c : ℝ≥0∞) (h : ∀ i, chance p (E i) ≤ c) :
    chance p (fun x => ∃ i, E i x) ≤ Fintype.card ι * c :=
  (chance_exists p E).trans ((sum_le_sum fun i _ => h i).trans (by rw [sum_const, card_univ, nsmul_eq_mul]))
theorem chance_guard (p : PMF α) (P : Prop) (E : α → Prop) (c : ℝ≥0∞) (h : P → chance p E ≤ c) :
    chance p (fun x => P ∧ E x) ≤ c := by
  by_cases hP : P
  · exact (chance_mono _ fun _ _ hx => hx.2).trans (h hP)
  · simp [chance, hP]

theorem oneVector : OneVector :=
  ⟨rangeAt_sharp, fun Q hQ n w beta => (rangeAt_sharp Q hQ n w beta).imp_right fun h => h.trans sharp_le⟩
theorem forty_sharp (hQ : 2 ^ 115 ≤ Q) (w : Fin n → ZMod Q) (beta : Betas Q n) (h : Earlier beta) (hw : ¬ NearlyShort w) :
    chance (vectors n) (PassesAll w beta) ≤ (65 / 4096) ^ 40 :=
  each_earlier (weights n) _ 40 (fun l v => Passes w (beta l v)) (fun l v v' hv => by rw [h l v v' hv])
    fun l v => (rangeAt_sharp Q hQ n w (beta l v)).resolve_left hw
theorem forty : Forty :=
  ⟨fun _ hQ _ w beta h => or_iff_not_imp_left.2 (forty_sharp hQ w beta h), forty_le, forty_le'⟩

theorem Rough.isUnit (hQ : Rough Q) {u : ℤ} (h0 : u ≠ 0) (hu : |u| ≤ 256) : IsUnit (u : ZMod Q) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast]
  refine Nat.eq_one_iff_not_exists_prime_dvd.2 fun p hp hd => ?_
  have h1 := hQ p hp (hd.trans (Nat.gcd_dvd_left _ _))
  have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 h0) (hd.trans (Nat.gcd_dvd_right _ _))
  rw [Int.abs_eq_natAbs] at hu
  omega
theorem exact_once (hQ : Rough Q) (w : Fin n → ZMod Q) (hw : w ≠ 0) (beta : ZMod Q) :
    chance (weights n) (Vanishes w beta) ≤ 1 / 256 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hw
  refine one_place w k (· = 0) beta fun x a b hab ha hb => ?_
  by_contra hne
  refine hk ((hQ.isUnit (sub_ne_zero.2 hne) hab.le).mul_right_eq_zero.1 ?_)
  push_cast; linear_combination ha - hb
theorem exact_forty (hQ : Rough Q) (w : Fin n → ZMod Q) (hw : w ≠ 0) (beta : Betas Q n) (h : Earlier beta) :
    chance (vectors n) (VanishesAll w beta) ≤ 2 ^ (-320 : ℝ) :=
  bytes_eq ▸ each_earlier (weights n) _ 40 (fun l v => Vanishes w (beta l v)) (fun l v v' hv => by rw [h l v v' hv])
    fun l v => exact_once hQ w hw _
theorem exact : Exact := fun _ hQ _ w hw => ⟨fun beta => byte_eq ▸ exact_once hQ w hw beta, exact_forty hQ w hw⟩

end Graupel.Reshare.Range
