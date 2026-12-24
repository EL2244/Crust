import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Model.Signing
import Rime.Estimates.Proof.Rest
import Rime.Proof.Functions
noncomputable section
set_option exponentiation.threshold 1600
namespace Rime.Estimates.Strict.Masked
open Classical Function Shared.Games Common Rime.Estimates.Masked
open scoped ENNReal
variable {ρ : Row} {α β : Type}

theorem mass_le [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {f : α → β} (h : (unif α).map f = unif β) (b : β) {n : ℕ}
    (c : 2 ^ n ≤ Fintype.card β) : (unif α).toOuterMeasure {y | f y = b} ≤ .ofReal (1 / 2 ^ n) := by
  rw [show {y | f y = b} = f ⁻¹' {b} from rfl, ← PMF.toOuterMeasure_map_apply, h, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  exact ENNReal.inv_le_inv.2 (by exact_mod_cast c)
theorem card_B (n : ℕ) : 2 ^ (8 * n) ≤ Fintype.card (B n) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; exact le_rfl
theorem mass_B {n : ℕ} (b : B n) : (unif (B n)).toOuterMeasure {y | y = b} ≤ .ofReal (1 / 2 ^ (8 * n)) :=
  mass_le (f := id) (PMF.map_id _) b (card_B n)
theorem map_fst [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.fst = unif α := by
  ext a
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single a (fun b _ h => by simp [Ne.symm h]) (by simp)]
  simp only [if_true, PMF.uniformOfFintype_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (.inr (by simp)) (.inl (by simp)), mul_left_comm, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
theorem map_part {n : ℕ} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (k : Fin n) :
    (unif (α × (Fin n → β))).map (·.2 k) = unif β := by
  have a := unif_map_equiv (Equiv.prodComm α (Fin n → β))
  have b := unif_map_equiv (Equiv.funSplitAt k β)
  rw [← map_fst (α := β) (β := {j // j ≠ k} → β), ← b, ← map_fst (α := Fin n → β) (β := α), ← a, PMF.map_comp, PMF.map_comp,
    PMF.map_comp]
  rfl
theorem card_wrap {t : ℕ} : 2 ^ 1536 ≤ Fintype.card (Wrap t) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact Nat.pow_le_pow_left (Nat.le_self_pow (by decide) 2) _
theorem mass_pad (hK : ρ.K ≤ 1000) :
    (unif (Dig × Wraps ρ)).toOuterMeasure {v | ∃ k, v.2 k = 0} ≤ .ofReal (1 / 2 ^ 384) := by
  rw [Set.ofPred_exists]
  refine (MeasureTheory.measure_iUnion_fintype_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
    mass_le (map_part k) 0 card_wrap).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have : (ρ.K : ℝ) ≤ 1000 := by exact_mod_cast hK
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num))
theorem mass_draw (m : Option Seed) {f : Seed → β} {E : Set β} (h : ∀ r, f r ∈ E → r = 0 ∨ m = some r) :
    ((unif Seed).map f).toOuterMeasure E ≤ .ofReal (2 / 2 ^ 384) := by
  rw [PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_mono (t := {y | y = 0} ∪ {y | y = m.getD 0}) fun r hr =>
    (h r hr).imp id fun e => by simp [e]).trans ((MeasureTheory.measure_union_le ..).trans ?_)
  refine (add_le_add (mass_B 0) (mass_B _)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end Rime.Estimates.Strict.Masked
