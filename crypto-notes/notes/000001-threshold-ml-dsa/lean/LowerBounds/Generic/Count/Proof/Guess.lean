import LowerBounds.Generic.Count.Proof.Party
/-! # The reduction that guesses, and the count of signing calls -/
noncomputable section
namespace LowerBounds.Generic.Count
open Classical Finset Function Common
open scoped BigOperators ENNReal

variable (Γ : Scheme) {N : ℕ}

theorem card_mul_mean {ι : Type} (s : Finset ι) (h : s.Nonempty) (g : ι → ℝ≥0∞) :
    #s * mean (PMF.uniformOfFinset s h) g = ∑ i ∈ s, g i := by
  rw [mean, tsum_eq_sum (s := s) fun i hi => by rw [PMF.uniformOfFinset_apply_of_notMem h hi, zero_mul], mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [PMF.uniformOfFinset_apply_of_mem h hi, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simpa using h.ne_empty) (ENNReal.natCast_ne_top _), one_mul]

theorem adv_guess (s₀ : Γ.Sig) (B : Forger Γ N) (h : B.corruptᶜ.Nonempty) :
    #B.corruptᶜ * adv Γ (guess Γ s₀ B h) = ∑ i ∈ B.corruptᶜ, adv Γ (toStock Γ s₀ B i) := by
  rw [← card_mul_mean _ h]
  congr 1
  simp only [adv, guess, serve_seq, serve_sample, ev_bind, ev_map, ev_sample]
  exact mean_comm _ _ _

theorem sumBound : SumBound := by
  intro Γ N T s₀ B
  simp only [Pr_eq, euf_eq]
  have fin : ∀ i ∈ B.corruptᶜ, adv Γ (toStock Γ s₀ B i) ≠ ⊤ := fun i _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (adv_le_one Γ _)
  rw [← ENNReal.toReal_sum fin]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fin) (sum_le Γ T s₀ B)

theorem guessBound : GuessBound := by
  intro Γ N T s₀ B h
  have key := sum_le Γ T s₀ B
  rw [← adv_guess Γ s₀ B h, card_compl, Fintype.card_fin] at key
  rw [Pr_eq, euf_eq, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (adv_le_one Γ _))) key

theorem own_calls {α : Type} (p : Game α) (m : ℕ) : (own Γ p).Calls Sum.isRight m := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b
  | ask x k _ => exact x.elim

theorem asks : Asks := by
  intro Γ N Q s₀ B i hB pk
  refine Prog.Calls.bind_le (a := 0) (b := Q) (own_calls Γ _ 0) (fun keys => ?_) (by omega)
  refine Prog.Calls.bind_le (a := 1 * Q) (b := 0) (Prog.Calls.via (o := fun x => decide (x.1 = i)) ?_ (hB _ _))
    (fun _ => Prog.Calls.pure _ _) (by omega)
  rintro ⟨j, m⟩
  simp only [relay]
  split_ifs with hc hj
  · exact Prog.Calls.pure _ _
  · exact (Prog.Calls.call_one _).mono (by simp [hj])
  · exact own_calls Γ _ _

end LowerBounds.Generic.Count
