import Ml87.Glaze.Common.Tools.Law
import Ml87.Glaze.Common.Hops.Proof.ExpandA.Exact
import Ml87.Glaze.Game.Refused.Swap
import Ml87.Glaze.Joined.Statement.Refused
-- A copy of `Glaze.Joined.Proof.Whole.Refused` at the constants of ML-DSA-87.
/-! # The joined form does not read the old committee of a command to move the key -/
noncomputable section
namespace Glaze.Game.Joined.Refused
open Common hiding Vec
open Common.Threshold Common.Threshold.Refused
section
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO}
theorem filterMap_voided (f : Event S → Option β) (skip : ∀ i run h new aux o n,
    f (.step i run (voided (.inl (.reshare h new aux))) o n) = f (.step i run (.inl (.reshare h new aux)) o n)) (w : Log S) :
    w.voided.events.filterMap f = w.events.filterMap f := by
  show (w.events.map _).filterMap f = _
  rw [List.filterMap_map]
  refine List.filterMap_congr fun e _ => ?_
  rcases e with ⟨i, run, (_ | _ | _ | _ | _) | _, o, n⟩ | i
  case step.inl.reshare => exact skip ..
  all_goals rfl
theorem swap_law {o : Move S → Bool} (h : ∀ i run y, o (.step i run (voided y)) = o (.step i run y)) {A : Adversary S α} {n x}
    (u : Law.Calls o (A x) n) : Law.Calls o (S.swap.run A x) n := Ml87.Glaze.Swap.calls h u
end
theorem swaps : Swaps := by
  intro Γ S oneKey d n C M
  have deaf : M.Deaf := by
    refine ⟨fun _ _ x => ?_, fun w i run x => ?_, fun _ _ => Iff.rfl⟩
    · rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
    have e : requests (sameLog w.voided) = requests (sameLog w) := by
      simp only [requests, sameLog, List.filterMap_map]; exact filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w
    have e' : responses (sameLog w.voided) = responses (sameLog w) := by
      simp only [responses, sameLog, List.filterMap_map]; exact filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w
    simp only [M, model, sameModel, model₇]
    rw [e, e']
    rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  refine ⟨deaf, fun _ _ h => h.1, fun A => ⟨(Ml87.Glaze.Swap.exact deaf ..).trans ?_, fun u x => ⟨swap_law (fun _ _ _ => rfl) (u x).1, swap_law (fun _ _ _ => rfl) (u x).2⟩⟩⟩
  have e (p : Prog _ _ Prop) : (Env.random (laws Γ S)).law p = (Env.random (laws₇ (argued Γ S))).law (aside Ora₄.law p) := by
    refine (Env.law_random ..).trans (.trans ?_ ((Env.law_random ..).trans (ExpandA.Swap.lazy_aside (laws₇ (argued Γ S)) Ora₄.law p)).symm)
    exact congrArg (lazy · p fun _ => none) (funext fun | .inl _ => rfl | .inr _ => rfl)
  exact congrArg (fun μ : PMF Prop => (μ True).toReal) (e _)
theorem overLists_of {cap claim} (h : Joined.ForLists cap claim) : OverLists cap claim := by
  intro ρ row L ok cut more Γ oneKey d R Qa Qs q qM C U j A n rate sub c qa qs hc
  obtain ⟨e, m⟩ := (swaps Γ _ oneKey d n C).2.2 A
  rw [e]
  exact h ρ row L ok cut more oneKey d R Qa Qs q qM C U j _ rate sub (m c) qa qs hc
theorem onLists_of {cap claim} (h : OnEngine.ForLists cap claim) : OnLists cap claim := by
  intro ρ row L ok cut more Γ oneKey d r R Qa Qs q qM C U j A n rate sub c qa qs hc n' B
  obtain ⟨e, m⟩ := (swaps Γ _ oneKey d n C).2.2 A
  rw [e]
  exact h ρ row L ok cut more oneKey d r R Qa Qs q qM C U j _ rate sub (m c) qa qs hc
theorem closed_of (h : Joined.Closed) : Closed := overLists_of h
theorem inNumbers_of (h : Joined.InNumbers) : InNumbers := overLists_of h
theorem engineClosed_of (h : OnEngine.Closed) : EngineClosed := onLists_of h
theorem engineInNumbers_of (h : OnEngine.InNumbers) : EngineInNumbers := onLists_of h

end Glaze.Game.Joined.Refused
