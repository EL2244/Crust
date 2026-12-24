import ExactSeeds.Robust.Proof.ProgressDefs
import ExactSeeds.Robust.Proof.RunsSound
import ExactSeeds.Robust.Proof.Rules
import ExactSeeds.Robust.Proof.StepReplyDefs
/-! Progress: what holds of the ideal engine in each state of positive chance. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)

/-- The data of the ideal engine in a game. -/
abbrev scene (X : Setup) : Runs.Scene := ⟨X.H, X.Γ, X.ρ, X.C, X.cap, X.a, X.s⟩
variable {X : Setup}
/-- The state is reached, shown values are true, and given pairs are outputs of stock passes. -/
structure Ideal (st : X.St) : Prop where
  reach : Reach X.C X.cap (hintOf X.H X.pk) X.topOf st
  seconds : Sound.Seconds (E := scene X) st
  tied : Sound.Tied (E := scene X) st
  given : ∀ p ∈ st.given, Stocked X p
/-- The attempt belongs to a batch that went on. -/
def Live (st : X.St) (a : Name) : Prop := Going st a.1 ∧ IsAttempt st a
/-- The nonces of such attempts stay. -/
def Lasts (st st' : X.St) : Prop := ∀ a, Live st a → Live st' a ∧ st'.values.nonce a = st.values.nonce a
theorem Lasts.refl (st : X.St) : Lasts st st := fun _ h => ⟨h, rfl⟩
theorem Lasts.trans {st st' st'' : X.St} (h : Lasts st st') (h' : Lasts st' st'') : Lasts st st'' := fun a l =>
  ⟨(h' a (h a l).1).1, (h' a (h a l).1).2.trans (h a l).2⟩
end ExactSeeds.Robust.Proof.Progress
