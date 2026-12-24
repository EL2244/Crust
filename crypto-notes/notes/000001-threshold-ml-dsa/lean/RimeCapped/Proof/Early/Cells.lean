import RimeCapped.Proof.Plan
import Common.Tools.Product
import Common.Tools.Law
/-! # Hidden cells may be drawn late -/
noncomputable section
namespace RimeCapped
open Classical Finset Function Common
open scoped ENNReal
variable {ι β : Type} [Fintype ι]

theorem indep_eq_pi (P : ι → PMF β) : indep P = Subgaussian.pi P := by
  ext z
  refine (Subgaussian.map_equiv_apply _ (Equiv.arrowCongr (Fintype.equivFin ι).symm (Equiv.refl β)) z).trans ?_
  rw [each_apply, Subgaussian.pi_apply, ← (Fintype.equivFin ι).symm.prod_comp]
  simp
theorem indep_apply (P : ι → PMF β) (z : ι → β) : indep P z = ∏ i, P i (z i) := by rw [indep_eq_pi, Subgaussian.pi_apply]
/-- One cell may be drawn apart from the others. -/
theorem mean_indep_update (P : ι → PMF β) (j : ι) (p : PMF β) (g : (ι → β) → ℝ≥0∞) :
    mean (indep (update P j p)) g = mean p fun b => mean (indep P) fun s => g (update s j b) := by
  have h1 : update P j p = fun k => (P k).bind fun a => if k = j then p else PMF.pure a := funext fun k => by
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  have h2 (y : ι → β) : Subgaussian.pi (fun k => if k = j then p else PMF.pure (y k)) = p.map (update y j) := by
    ext z
    rw [Subgaussian.pi_apply, Fintype.prod_eq_mul_prod_subtype_ne _ j, ← mean_ind_eq (p.map _), mean_map, mean,
      tsum_eq_single (z j) fun b hb => by rw [ind_neg fun e => hb (by simp [← e]), mul_zero], if_pos rfl]
    have h3 : ∏ k : {k // k ≠ j}, (if k.1 = j then p else PMF.pure (y k)) (z k) =
        ∏ k : {k // k ≠ j}, if z k = y k then 1 else 0 := prod_congr rfl fun k _ => by simp [k.2, PMF.pure_apply]
    rw [h3, Fintype.prod_ite_zero, prod_const_one]
    have h4 : (∀ k : {k // k ≠ j}, z k = y k) ↔ update y j (z j) = z :=
      ⟨fun h => funext fun k => by by_cases e : k = j; · subst e; simp
                                   · simpa [e] using (h ⟨k, e⟩).symm, fun h k => by rw [← h]; simp [k.2]⟩
    by_cases h : update y j (z j) = z
    · rw [if_pos (h4.2 h), ind_pos h]
    · rw [if_neg (mt h4.1 h), ind_neg h]
  rw [h1, indep_eq_pi, indep_eq_pi, Subgaussian.pi_bind, mean_bind, mean_comm]
  simp only [h2, mean_map]

theorem cells : Cells := by
  intro Q α τ ι β R _ touch kernel late post Inv step keep p
  induction p with
  | ret a => intro t _; simp [lawWith, PMF.pure_map]
  | draw l k ih =>
    intro t ht
    simp only [lawWith, PMF.map_bind]
    rw [PMF.bind_comm]
    exact congrArg _ (funext fun b => ih b t ht)
  | ask x k ih =>
    intro t ht
    refine ext_mean fun φ => ?_
    set h : (x : Q) → τ × (ι → β) → PMF (R x × τ × (ι → β)) := fun x u => (kernel x u.1 (u.2 (touch x u.1))).map fun r =>
      (r.1, r.2.1, update u.2 (touch x u.1) r.2.2) with hh
    set j := touch x t
    let G : R x → τ → (ι → β) → ℝ≥0∞ := fun a t s => mean (lawWith h (k a) (t, s)) fun r => φ (r.1, r.2.1)
    calc _ = mean (indep (post t)) fun s => mean (kernel x t (s j)) fun r => G r.1 r.2.1 (update s j r.2.2) := by
          simp only [lawWith, mean_bind, mean_map, hh, G]; rfl
      _ = mean (post t j) fun b => mean (kernel x t b) fun r => mean (indep (post t)) fun s => G r.1 r.2.1 (update s j r.2.2) := by
          conv_lhs => rw [← update_eq_self j (post t)]
          rw [mean_indep_update]
          simp only [update_self, update_idem]
          exact congrArg _ (funext fun b => mean_comm _ _ _)
      _ = mean (late x t) fun r => mean (post r.2 j) fun b => mean (indep (post t)) fun s => G r.1 r.2 (update s j b) := by
          have := congrArg (mean · fun r => mean (indep (post t)) fun s => G r.1 r.2.1 (update s j r.2.2)) (step x t ht)
          simpa only [mean_bind, mean_map] using this
      _ = mean (late x t) fun r => mean (lawWith late (k r.1) r.2) φ := mean_congr _ fun r hr => by
          have e : update (post t) j (post r.2 j) = post r.2 := funext fun i => by
            by_cases e : i = j
            · subst e; simp
            · rw [update_of_ne e, (keep x t ht r hr).2 i e]
          rw [← mean_indep_update, e, ← ih r.1 r.2 (keep x t ht r hr).1]
          simp only [mean_bind, mean_map, G]
      _ = _ := (mean_bind _ _ _).symm
end RimeCapped
