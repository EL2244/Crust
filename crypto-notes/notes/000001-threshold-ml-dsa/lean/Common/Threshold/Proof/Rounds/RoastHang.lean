import Common.Threshold.Proof.Rounds.RoastClaims
import Common.Threshold.Proof.Rounds.FrostControls
import Common.Threshold.Proof.Tools
/-! # A coordinator that is stalled under deadlines also loses with no clock -/
noncomputable section
namespace Common.Threshold.Rounds.Roast
open Classical Finset Function Common Common.Threshold.Witness Frost

theorem stalled_le_hung {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (K : Coordinator S) (au : K.authentic)
    (B : Cheaters S) (M : Model S) (E : Env O RO) (C n need) :
    K.adv B M E C n (K.stalled M need) ≤ K.adv B M E C n (K.hung M need) := by
  refine Prog.Le.pr E (Prog.Le.bind fun x => ?_)
  obtain ⟨_ | ⟨r, l⟩, c⟩ := x
  · exact .refl _
  · refine Prog.Le.bind fun d => Prog.Le.ret fun ⟨safe, links, due, has, nd⟩ => ⟨safe, links, links au, due, .inl nd, ?_⟩
    have kept : ∀ d, ¬ K.Late r l d → ∀ fs ∈ r.rounds, (∀ f ∈ fs, f.heard = none) → ∀ f ∈ fs, f.card = d → f.Kept :=
      fun d n fs a _ f b e => not_not.1 fun q => n (.inl ⟨f, List.mem_flatten.2 ⟨fs, a, b⟩, e, q⟩)
    exact ⟨fun x hx => (has.1 x hx).trans (card_le_card fun d q =>
      mem_filter'.2 ⟨(mem_filter'.1 q).1, (mem_filter'.1 q).2.1, kept d (mem_filter'.1 q).2.2⟩),
      fun x hx => (has.2 x hx).trans (card_le_card fun d q =>
      mem_filter'.2 ⟨(mem_filter'.1 q).1, (mem_filter'.1 q).2.1, kept d (mem_filter'.1 q).2.2⟩)⟩
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N}
theorem twoRoundsHang : TwoRoundsHang := fun F G _ _ _ N Φ P j a b c =>
  (oneSilentStalls F G N Φ P j a b c).imp fun E h =>
    le_antisymm (Env.pr_le_one _ _) (h ▸ stalled_le_hung _ trivial _ _ E _ _ _)
theorem keyless (pub s t k) : Leaves (·.1.key = none) ((coordinator Φ).lead pub s t k) := by
  cases t with
  | sign h P m =>
    dsimp only [coordinator]
    split_ifs with a b
    · cases b
    · exact leaves_bind _ _ (leaves_all _ fun _ => leaves_bind _ _ (leaves_all _ fun _ => loop_key ..))
    · rfl
  | _ => rfl
theorem robustInForm : RobustInForm := fun F G _ _ _ N Φ keep =>
  Frost.inForm _ (by simp [Aim.needs]) keyless
    fun B C n => (robust F G N Φ _ B C n fun _ _ _ _ _ => trivial).imp fun _ h => by simp [Aim.goal, h.1, h.2.1, h.2.2]
end Common.Threshold.Rounds.Roast
