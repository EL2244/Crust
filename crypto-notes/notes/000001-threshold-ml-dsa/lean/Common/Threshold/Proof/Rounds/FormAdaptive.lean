import Common.Threshold.Proof.Rounds.Form
/-! # The form of a claim under adaptive corruption with no rule, for coordinators that announce no key -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {K : Coordinator S}
/-- Under adaptive corruption with no rule, where a machine carries each card and no key is announced, bounds on the goals
give the form of a claim in an environment in which refusals and false keys have chance 0. -/
theorem claims_adaptive {keep E} {aims : List (Aim S)} {ε : Cheaters S → Finset τ.Id → ℕ → ℝ}
    (cards : ∀ pub c, ∃ i, S.card pub i = c) (ne : aims ≠ []) (plain : ∀ a ∈ aims, a.needs = {})
    (void : ∀ B C n, K.adv B (.adaptive fun c => c.T - 1) E C n (K.refused (.adaptive fun c => c.T - 1)) = 0 ∧
      K.adv B (.adaptive fun c => c.T - 1) E C n (K.misled (.adaptive fun c => c.T - 1) keep) = 0)
    (rest : ∀ B C n, ∀ a ∈ aims, K.adv B (.adaptive fun c => c.T - 1) E C n (a.goal K (.adaptive fun c => c.T - 1)) ≤ ε B C n) :
    K.Claims (.adaptive fun c => c.T - 1) keep E aims ε := by
  refine ⟨leaves_all _ fun z => ⟨Form.carried (cards _), fun c _ pos le => ⟨⟨by simpa using pos, by simp⟩, fun a ha => by
    rw [plain a ha]; exact ⟨le, le_rfl⟩⟩⟩, fun B C n win hw => ?_⟩
  obtain ⟨w, hw'⟩ := List.exists_mem_of_ne_nil _ ne
  have pos : 0 ≤ ε B C n := (Form.adv_nonneg B E C n _).trans (rest B C n w hw')
  rcases List.mem_cons.1 hw with rfl | hw
  · exact (void B C n).1.trans_le pos
  rcases List.mem_cons.1 hw with rfl | hw
  · exact (void B C n).2.trans_le pos
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw; exact rest B C n a ha
theorem void_adaptive (keep) (none : ∀ pub s t m, Leaves (·.1.key = none) (K.lead pub s t m)) (B : Cheaters S) (C n) :
    FixedAndRandom fun E => K.adv B (.adaptive fun c => c.T - 1) E C n (K.refused (.adaptive fun c => c.T - 1)) = 0 ∧
      K.adv B (.adaptive fun c => c.T - 1) E C n (K.misled (.adaptive fun c => c.T - 1) keep) = 0 :=
  (Form.refused_zero B C n fun _ _ _ _ _ => trivial).and (Form.misled_zero B C n keep none)
end Common.Threshold.Rounds
