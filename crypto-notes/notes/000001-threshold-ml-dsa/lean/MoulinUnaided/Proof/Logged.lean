import Common.Threshold.Proof.Idle
/-! # A goal that needs an event which the rules refuse has chance 0 -/
noncomputable section
namespace MoulinUnaided.Witness
open Common Common.Threshold
open Common.Threshold.Witness (leaves_bind leaves_all leaves_mono)
open Common.Threshold.Witness.Idle (pr_zero lv_serve)
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (I : Event S → Prop)
  (hs : ∀ w i n x o nt, M.allows w i n x → I (.step i n x o nt)) (hc : ∀ w i, M.corruptible w i → I (.corrupt i))
include hs hc

theorem logged_answer (x : Move S) (g : Config S) (hg : ∀ e ∈ g.log.events, I e) :
    Leaves (fun r => ∀ e ∈ r.2.log.events, I e) (M.answer x g) := by
  cases x with
  | oracle x => exact fun _ => hg
  | step i run x =>
    simp only [Model.answer]
    split_ifs with h
    · intro c
      show Leaves _ ((S.step i run x c (g.state i)).serve (S.link g.log.Corrupt i) g.shared >>= _)
      exact leaves_bind _ _ (leaves_all _ fun _ e m => (List.mem_cons.1 m).elim (· ▸ hs _ _ _ _ _ _ h.2.1) (hg e))
    · exact hg
  | corrupt i =>
    simp only [Model.answer]
    split_ifs with h
    · exact fun e m => (List.mem_cons.1 m).elim (· ▸ hc _ _ h.1) (hg e)
    · exact hg
  | ideal c x =>
    simp only [Model.answer]
    split_ifs
    · show Leaves _ (S.ideal g.log.Corrupt c x g.shared >>= _)
      exact leaves_bind _ _ (leaves_all _ fun _ => hg)
    · exact hg
/-- If each event that the rules allow meets `I`, and no log of such events wins, then no adversary wins. -/
theorem adv_zero (C : Finset τ.Id) (h₀ : ∀ j ∈ C, I (.corrupt j)) (win : Goal S α)
    (hw : ∀ a g, (∀ e ∈ g.log.events, I e) → Leaves (fun v => ¬ v) (win a g)) (E : Env O RO) (A : Adversary S α) : M.adv E C win A = 0 := by
  apply pr_zero
  refine leaves_bind _ _ (leaves_mono _ ?_ fun r hr => hw r.1 r.2 hr)
  refine leaves_bind _ _ (leaves_all _ fun r => ?_)
  refine leaves_mono _ (lv_serve (fun g : Config S => ∀ e ∈ g.log.events, I e) _ (logged_answer M I hs hc) _ _ (leaves_all _ fun _ => trivial) ?_)
    fun _ h => h.2
  intro e m
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
  exact h₀ j (Finset.mem_toList.1 hj)
end MoulinUnaided.Witness
