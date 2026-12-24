import Glaze.Committees.Proof.Number
import Ogive.Proof.Attempt.OneParts
import Ogive.Proof.Tables
/-! # The dither, the window, shares, coded halves and masked counts -/
noncomputable section
namespace Glaze.Committees
open Classical Common Finset Function Real MeasureTheory Ogive
open scoped ENNReal

theorem dithers : Dither := fun ρ => by
  have u := ρ.u₁_pos
  have r : 0 < exp ρ.u₁ - 1 := sub_pos.2 (one_lt_exp_iff.2 u)
  refine ⟨fun x hx => ?_, ρ.kernel_pow, fun y c X => ?_⟩
  · have e : (ρ.ϱ ^ (-x) - 1) / (ρ.ϱ⁻¹ - 1) = (exp (ρ.u₁ * x) - 1) / (exp ρ.u₁ - 1) := by
      rw [ρ.ϱ_rpow, Row.ϱ, ← exp_neg, neg_neg, mul_neg, neg_neg]
    have p0 : 0 ≤ (exp (ρ.u₁ * x) - 1) / (exp ρ.u₁ - 1) := div_nonneg (sub_nonneg.2 (one_le_exp (mul_nonneg u.le hx.1))) r.le
    have p1 : (exp (ρ.u₁ * x) - 1) / (exp ρ.u₁ - 1) ≤ 1 := (div_le_one r).2 (sub_le_sub_right (exp_le_exp.2 (by nlinarith [hx.2])) _)
    rw [e, ← unitInterval.volume_Iic ⟨_, p0, p1⟩]
    refine congrArg _ (Set.ext fun U => ?_)
    have p : 0 < 1 + (U : ℝ) * (exp ρ.u₁ - 1) := by have := U.2.1; positivity
    rw [Set.mem_ofPred_eq, ρ.dither_eq, div_le_iff₀ u, log_le_iff_le_exp p, Set.mem_Iic, ← Subtype.coe_le_coe, le_div_iff₀ r, mul_comm x]
    constructor <;> intro h <;> linarith
  · intro ν₂ θ h
    rw [mean_count ditherMean h, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    congr 2; simp only [ν₂, θ]; ring

theorem window : Window := fun ρ τ ⟨h0, h1, h2⟩ E hE n ⟨l, u⟩ => by
  have G0 : 0 < ρ.G := by unfold Row.G; positivity
  have hE' : (E : ℤ) < 2 ^ ρ.g * τ.chain + 2 ^ ρ.g := by rw [← mul_add_one]; exact_mod_cast hE
  have p : (1 : ℤ) ≤ 2 ^ ρ.g := one_le_pow₀ one_le_two
  refine ⟨?_, fun i => by have := i.2; zify; linarith⟩
  have v := ZMod.val_intCast (n := ρ.G) (E - n)
  unfold Test.Passes Test.Inside
  generalize (2 : ℤ) ^ ρ.g * τ.chain = K, (2 : ℤ) ^ ρ.g = J at *
  rcases le_or_gt 0 (E - n : ℤ) with s | s
  · rw [Int.emod_eq_of_lt s (by omega)] at v; omega
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)] at v; omega

theorem shares : Shares := fun Γ s S h c y => by
  have t : ∑ g, (Three.triple s S g).1 = (3 : ℤ) • (∑ v, s v).1 := by rw [← Prod.fst_sum, triple_sum s h]; rfl
  have three : (3 : Fq)⁻¹ * 3 = 1 := by decide +kernel
  funext i
  have e : ∑ g, scale c (Three.triple s S g).1 i = 3 * scale c (∑ v, s v).1 i := by rw [← Finset.sum_apply, ← scale_sum, t, scale_smul]; rfl
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, modq, sum_add_distrib, ← mul_sum, ← Int.cast_sum, e]
  push_cast
  rw [← mul_assoc, three, one_mul]

theorem halves : Halves := fun α β _ _ _ => by
  have ker (m : Fin 3 → β) : Form.three.add m = 0 ↔ ∃ R, m = common R := by
    refine ⟨fun h => ⟨m 0, ?_⟩, ?_⟩
    · obtain ⟨a, b⟩ := Prod.ext_iff.1 h
      have a : m 0 + m 2 = 0 := a
      have b : m 1 + m 2 = 0 := b
      funext i; fin_cases i
      · rfl
      · exact add_right_cancel (b.trans a.symm)
      · exact eq_neg_of_add_eq_zero_right a
    · rintro ⟨R, rfl⟩; simp [Form.add, common]
  refine ⟨fun br I II => ?_, fun I II => ?_, ker, fun m m' h => ?_⟩
  · simp [Form.add, Form.part]; abel
  · simp [Form.add, Form.part, Fin.sum_univ_three]; constructor <;> abel
  · obtain ⟨R, hR⟩ := (ker (m - m')).1 (by
      obtain ⟨a, b⟩ := Prod.ext_iff.1 h
      simp only [Form.add, Pi.sub_apply, Prod.mk_eq_zero] at a b ⊢
      exact ⟨by rw [sub_add_sub_comm, a, sub_self], by rw [sub_add_sub_comm, b, sub_self]⟩)
    conv_rhs => rw [← unif_map_add R]
    rw [PMF.monad_map_eq_map, PMF.monad_map_eq_map, PMF.map_comp]
    congr 1; funext x
    rw [eq_add_of_sub_eq' hR, comp_apply, add_assoc]
    congr 1; funext i; fin_cases i <;> simp [common, add_comm]

theorem masks : Masks := fun C _ _ H l hl r n E => ext_mean fun φ => by
  have out (m : Fin 3 → C) (a : C) (f : Fin 3 → C) : ∑ g, (if g ∈ H then update m l a g else f g) = a + ∑ g ∈ univ.erase l, if g ∈ H then m g else f g := by
    rw [← add_sum_erase _ _ (mem_univ l), update_self, if_pos hl]
    exact congrArg _ (sum_congr rfl fun g hg => by rw [update_of_ne (ne_of_mem_erase hg)])
  simp only [masked, drawn, mean_map', mean_bind', mean_pure']
  rw [unif_pi, mean_each_update _ l, mean_comm, mean_comm (unif C), ← unif_pi]
  refine Eq.trans (mean_congr _ fun m _ => ?_) (mean_unif_equiv ((Equiv.neg _).trans (Equiv.subRight n)) _)
  refine (mean_unif_equiv (Equiv.subRight (E + ∑ g ∈ univ.erase l, if g ∈ H then m g else r g)) _).symm.trans (mean_congr _ fun e _ => ?_)
  have o (g : Fin 3) : (if g ∈ H then (-m - n) g else -r g - if g ∈ H then 0 else n g) = -(if g ∈ H then m g else r g) - n g := by
    split_ifs <;> rfl
  simp only [out, Equiv.subRight_apply, Equiv.trans_apply, Equiv.neg_apply, o, sum_sub_distrib, sum_neg_distrib]
  congr 2
  · abel
  · funext g
    by_cases c : g = l
    · subst c; rw [update_self, update_self, if_pos hl, ← add_sum_erase _ n (mem_univ g)]; abel
    · rw [update_of_ne c, update_of_ne c]
end Glaze.Committees
