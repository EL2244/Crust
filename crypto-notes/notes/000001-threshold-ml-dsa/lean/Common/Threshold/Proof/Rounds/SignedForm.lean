import Common.Threshold.Proof.Rounds.SignedServe
import Common.Threshold.Proof.Rounds.FormAdaptive
/-! # Votes and charges in the form of a claim -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness

theorem Votes.in_form : Votes.InForm := by
  intro Q R N Γ code π a L G ε δ keep hD δ0 K M wins
  have none : ∀ pub s t m, Leaves (·.1.key = none) (K.lead pub s t m) := fun pub s t m => leaves_map _ _ (by
    cases t with
    | sign h P msg =>
      dsimp only
      split_ifs
      · exact leaves_map _ _ (leaves_all _ fun _ => by split_ifs <;> rfl)
      · exact rfl
    | _ => exact rfl)
  have op (s) : Votes.Open M s := Evidence.premises.2.1 _ _ _ _ s
  refine ⟨fun g hε hδ => claims_adaptive (fun _ c => ⟨c, rfl⟩) nofun (by simp [wins, Aim.needs]) (fun B C n => (void_adaptive keep none B C n).1 g)
    fun B C n win hw => ?_, fun ν s h c hc hε hδ => claims_adaptive (fun _ c => ⟨c, rfl⟩) nofun (by simp [wins, Aim.needs])
      (fun B C n => (void_adaptive keep none B C n).2 inferInstance ν) fun B C n win hw => ?_⟩
  · have := Votes.meet Q R N Γ code π a L g G ε δ hD δ0 hε hδ B M C n (op _)
    simp only [wins, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [this.1, this.2.1, this.2.2]
  · split_ifs with sp
    · have := Votes.meet_random Q R N Γ code π a L ν G ε δ s h c hD hc δ0 hε hδ B M C n (op _) sp
      simp only [wins, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      exacts [this.1, this.2.1, this.2.2]
    · exact Env.pr_le_one _ _
theorem Evidence.in_form : Evidence.InForm := by
  intro Q R N Γ _ code auth G ε δ keep inj hD δ0 K M wins err
  have none : ∀ pub s t m, Leaves (·.1.key = none) (K.lead pub s t m) := fun pub s t m => leaves_map _ _ (by
    cases t with
    | sign h P msg =>
      dsimp only
      split_ifs
      · exact leaves_bind _ _ (leaves_all _ fun _ => leaves_bind _ _ (leaves_all _ fun _ => leaves_bind _ _ (leaves_all _ fun _ => rfl)))
      · exact rfl
    | _ => exact rfl)
  have within {E B C n} (h : Evidence.Within K B M E C n (N * (ε + δ))) : ∀ win ∈ wins, K.adv B M E C n (win.goal K M) ≤ err E B C n := by
    intro win hw
    have pos : 0 ≤ ∑ j ∈ univ \ C, Γ.euf E (Evidence.toEuf M C (K.beside B n) j) := sum_nonneg fun _ _ => Env.pr_nonneg _ _
    simp only [wins, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [h.2.1.trans (le_add_of_nonneg_left pos), h.1, h.2.2.trans (le_add_of_nonneg_left pos)]
  have meet (B C n) := Evidence.meet Q R N Γ code auth G ε δ B M C n inj hD δ0 (Evidence.premises.2.1 _ _ _ _ _)
  refine ⟨fun g hε hδ => claims_adaptive (fun _ c => ⟨c, rfl⟩) nofun (by simp [wins, Aim.needs]) (fun B C n => (void_adaptive keep none B C n).1 g)
    fun B C n => within ((meet B C n).1 g hε hδ), fun ν s h c hc hε hδ => claims_adaptive (fun _ c => ⟨c, rfl⟩) nofun (by simp [wins, Aim.needs])
      (fun B C n => (void_adaptive keep none B C n).2 inferInstance ν) fun B C n win hw => ?_⟩
  split_ifs with sp
  · exact within ((meet B C n).2 ν s h c hc hε hδ sp) win hw
  · exact Env.pr_le_one _ _
end Common.Threshold.Rounds
