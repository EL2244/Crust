import Glaze.Finer.Game.Proof.Signing.Plan
-- A copy of `Glaze.Game.Proof.Signing.Count` for cells of 11 bits and more signers.
/-! # Independent attempts in blocks, and the verdict of the verifier -/
noncomputable section
namespace Glaze.Game.Signing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian JointTest Classical Real Prem Run
open Finset hiding image pi
open scoped ENNReal
variable {α β : Type}

theorem ind_forall {n : ℕ} (P : Fin n → Prop) : ind (∀ i, P i) = ∏ i, ind (P i) := by
  simp only [ind, Fintype.prod_ite_zero, prod_const_one]; congr
theorem mean_all (q : PMF α) (P : α → Prop) (n : ℕ) :
    mean (each n fun _ => q) (fun v => ind (∀ i, P (v i))) = mean q (fun a => ind (P a)) ^ n := by
  simp only [ind_forall]
  rw [Gauss.mean_each_prod (fun _ => q) fun _ a => ind (P a), prod_const, card_univ, Fintype.card_fin]
theorem mean_not (q : PMF α) (P : α → Prop) : mean q (fun a => ind ¬ P a) = 1 - mean q fun a => ind (P a) :=
  ENNReal.eq_sub_of_add_eq (mean_ind_ne_top q P) ((add_comm ..).trans (mean_ind_add_not q P))
/-- The first attempt that passes decides. -/
theorem block_ge (q : PMF (α × Option (Option β))) {a : ℝ≥0∞} (ha : mean q (fun t => ind (t.2 ≠ none)) ≤ a) : ∀ K,
    mean q (fun t => ind (t.2.join ≠ none)) * ∑ n ∈ range K, (1 - a) ^ n ≤
      mean (each K fun _ => q) fun u => ind (((List.ofFn u).findSome? (·.2)).join ≠ none)
  | 0 => by simp
  | K + 1 => by
    have miss : 1 - a ≤ mean q fun t => ind (t.2 = none) := by
      simpa only [not_not] using (tsub_le_tsub_left ha 1).trans_eq (mean_not q fun t => t.2 ≠ none).symm
    rw [each_succ_pmf, mean_bind, sum_range_succ', pow_zero, mul_add, mul_one]
    simp only [pow_succ, ← sum_mul, ← mul_assoc]
    refine (add_le_add (mul_le_mul' (block_ge q ha K) miss) le_rfl).trans ?_
    rw [← mean_mul, ← mean_add]
    refine mean_mono _ ?_
    rintro ⟨x, _ | o⟩ -
    · rw [ind_pos rfl, ind_neg (p := Option.join (none : Option (Option β)) ≠ none) (not_not.2 rfl), mul_one, add_zero, mean_map]
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.findSome?_cons, le_refl]
    · rw [ind_neg (Option.some_ne_none _), mul_zero, zero_add, mean_map]
      simp only [List.ofFn_succ, Fin.cons_zero, List.findSome?_cons, mean_const, le_refl]
theorem outcome_none (q : PMF (Prop × Option (Option Sig))) (B K : ℕ) {η : ℝ≥0∞} (h : mean q (fun t => ind ¬ t.1) ≤ η) :
    mean (each B fun _ => each K fun _ => q) (fun t => ind ¬ outcome t ≠ none) ≤
      (1 - mean (each K fun _ => q) fun u => ind (((List.ofFn u).findSome? (·.2)).join ≠ none)) ^ B + (B * K : ℕ) * η := by
  rw [← mean_not, ← mean_all]
  refine (mean_mono _ (g' := fun t => ind (∀ b, ¬ ((List.ofFn (t b)).findSome? (·.2)).join ≠ none) + ∑ b, ∑ n, ind ¬ (t b n).1)
    fun t _ => ?_).trans ?_
  · by_cases c : ∀ b n, (t b n).1
    · refine le_add_right (ind_mono fun e b => ?_)
      rw [outcome, if_pos c, not_not, List.findSome?_eq_none_iff] at e
      exact not_not.2 (e _ (List.mem_ofFn.2 ⟨b, rfl⟩))
    · obtain ⟨b, c⟩ := not_forall.1 c
      obtain ⟨n, c⟩ := not_forall.1 c
      refine le_add_left ((ind_le_one _).trans (le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ b))))
      exact (ind_pos c).ge.trans (single_le_sum (f := fun n => ind ¬ (t b n).1) (fun _ _ => zero_le) (mem_univ n))
  · rw [mean_add]
    refine add_le_add le_rfl ?_
    simp only [mean_sum]
    refine (sum_le_sum fun b _ => sum_le_sum fun n _ => show _ ≤ η from ?_).trans_eq (by simp [mul_assoc])
    rw [Gauss.mean_each_coord (fun _ => each K fun _ => q) b fun u => ind ¬ (u n).1, Gauss.mean_each_coord (fun _ => q) n fun t => ind ¬ t.1]
    exact h

/-- If the verifier never refuses what the network returns, each returned signature counts. -/
theorem returns_le {Γ : Setting} {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} (E : Env O RO) (M : Model 𝒮) (C) (A : Adversary 𝒮 (Option Sig))
    (msg : Bytes) {P : Prop → Public → Prop} {Q : Public → Prop} (hP : ∀ ok k, ok → Q k → P ok k) (never : M.adv E C (returns msg fun ok _ => ¬ ok) A = 0) :
    (mean (E.law ((fun r => (r.2.log.pub.1, r.1)) <$> M.play C A)) fun r => ind (r.2 ≠ none ∧ Q r.1)).toReal ≤ M.adv E C (returns msg P) A := by
  rw [← add_zero (M.adv ..), ← never, Model.adv, Model.adv, Env.Pr, Env.Pr]
  refine toReal_le_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) ?_
  simp only [Env.law_true, Env.mean_law, Model.game, mean_lawWith_seq, mean_lawWith_map, ← mean_add]
  refine mean_mono _ fun s _ => mean_mono _ ?_
  rintro ⟨⟨_ | σ, c⟩, T⟩ -
  · simp [ind]
  · simp only [returns, Option.elim_some, mean_lawWith_map, ← mean_add]
    refine le_mean _ fun r _ => (ind_mono fun h => (Classical.em r.1).imp_left fun ok => hP _ _ ok h.2).trans (ind_or_le ..)

end Glaze.Game.Signing
