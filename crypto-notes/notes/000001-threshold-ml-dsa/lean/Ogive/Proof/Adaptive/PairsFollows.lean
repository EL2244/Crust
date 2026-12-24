import Ogive.Proof.Adaptive.PairsMoves
/-! # Two pairs: the static game under the reduction follows the adaptive game -/
noncomputable section
namespace Ogive.Pairs.Adaptive
open Classical Finset Function Common Common.Hop Ogive.Adaptive
variable {slots : Bool} {Γ : Setting} {u : Γ.Party}

theorem keeps_answer (a x) (c : Act slots Γ) (σ : State slots Γ) :
    Leaves (fun r => (σ.bad.isSome → r.2.bad = σ.bad) ∧ (σ.dealt → r.2.dealt ∧ r.2.key = σ.key)) (answer a x c σ) := by
  have same : (σ.bad.isSome → σ.bad = σ.bad) ∧ (σ.dealt → σ.dealt ∧ σ.key = σ.key) := ⟨fun _ => rfl, fun d => ⟨d, rfl⟩⟩
  rcases c with rest | mv | i
  · simp only [answer]; split_ifs with d
    exacts [same, ⟨fun _ => rfl, fun e => (d e).elim⟩, ⟨fun _ => rfl, fun e => (d e).elim⟩]
  · by_cases hm : Asks mv
    · rw [answer_asks a x hm rfl]; exact leaves_map _ fun _ => same
    cases mv with
    | deal => exact same
    | toss => simp only [answer]; split_ifs; exacts [leaves_map _ fun _ => same, same]
    | keep n r => simp only [answer]; cases (σ.runs[n]?.join).filter _; exacts [same, leaves_map _ fun _ => same]
    | _ => exact (hm trivial).elim
  · simp only [answer]; split_ifs with b
    exacts [same, ⟨fun e => (b e).elim, same.2⟩]
theorem lost_stays (c) (w : World slots Γ) (l : Lost u w) : Leaves (fun r => Lost u r.2) (recast u (host c w)) := by
  refine leaves_via ?_ _
  rcases c with z | c
  · exact leaves_map _ fun _ => l
  · refine leaves_bind (keeps_answer w.1 w.2.1 c w.2.2) fun r e => ?_
    rcases l with ⟨v, hv, ne⟩ | ⟨d, k⟩
    · exact .inl ⟨v, (e.1 (by rw [hv]; rfl)).trans hv, ne⟩
    · exact .inr ⟨(e.2 d).1, (e.2 d).2.trans k⟩
theorem link_start : Link (u := u) (.start : State slots Γ) .start := ⟨nofun, rfl, rfl, nofun, fun _ _ => sim_empty, fun _ => rfl⟩
theorem follows : Follows := fun slots Γ u 𝒜 new falls => by
  rw [static_eq, guess_eq, on_serve Ora.law opening ground (closing new) _ (relay u)]
  refine on_le_lost Ora.law (fun _ => Rel) (Lost u) lost_stays ?_ ?_ ?_ ?_ 𝒜
  · rintro g o ⟨a, x, σ⟩ (⟨v, hv, ne⟩ | ⟨-, k⟩) <;> unfold verdict
    · cases σ.key
      · exact PMF.pure_apply_of_ne _ _ nofun
      · exact wins_zero u g _ _ _ fun c => ne (c.1 v hv)
    · rw [show σ.key = none from k]; exact PMF.pure_apply_of_ne _ _ nofun
  · intro g F F' e
    simp only [first, opening, avg_fixed_bind, avg_fixed_sample, avg_fixed_pure]
    refine avg_le_avg fun a _ => (mean_each_update _ (lacked u) _).trans_le (avg_le_avg fun y _ => avg_le_avg fun x _ => e _ _ _
      ⟨x, ⟨false, none, [], ∅, .empty⟩, .start, by dsimp only; rw [update_self], fun c ne => (update_of_ne ne ..).symm, link_start,
        rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, Subset.refl _, rfl, nofun, nofun⟩)
  · rintro g c ⟨a, x, σ⟩ _ F F' ⟨x', k, τ, rfl, hx, h, m⟩ z e
    refine Both.below (Rel := Rel) (lost := Lost u) ?_ F F' z e
    rcases c with y | rest | mv | i
    · exact step_call hx h m y
    · exact step_deal hx h m rest
    · by_cases hm : Asks mv
      · exact step_ask hx h m hm
      cases mv with
      | deal => exact Both.pure (.inr ⟨rfl, rel hx h m⟩)
      | toss => exact step_toss hx h m _ _ _
      | keep => exact step_keep hx h m _ _
      | _ => exact (hm trivial).elim
    · exact step_corrupt hx h m i
  · rintro g o ⟨a, x, σ⟩ _ ⟨x', k, τ, rfl, hx, h, m⟩
    simp only [verdict, closing, h.key]
    cases σ.key
    · exact le_rfl
    · exact wins_le_wins u g _ _ _ _ fun c => falls _ _ _ m.log c.2
end Ogive.Pairs.Adaptive
