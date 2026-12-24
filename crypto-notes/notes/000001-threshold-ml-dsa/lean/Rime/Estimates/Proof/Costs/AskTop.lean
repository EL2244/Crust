import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Estimates.Proof.Costs.AskSpec
import Rime.Estimates.Proof.Rest
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Shared.Circuit.Base1
noncomputable section
namespace Rime.Estimates.Costs
open Classical Function Shared.Games Common
section
variable {Q Q' τ α β : Type} {R : Q → Type} {R' : Q' → Type} {H : (y : Q) → τ → Prog Q' R' (R y × τ)}
def Tri (H : (y : Q) → τ → Prog Q' R' (R y × τ)) (I : τ → Prop) (p : OptionT (Prog Q R) α) (P : α → τ → Prop) : Prop :=
  ∀ t, I t → Leaves (fun r => ∀ a ∈ r.1, P a r.2) (p.run.serve H t)
theorem Tri.bind {I : τ → Prop} {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} {P P'} (h : Tri H I p P)
    (h' : ∀ a, Tri H (P a) (f a) P') : Tri H I (p >>= f) P' := fun t i => by
  show Leaves _ ((p.run.bind _).serve H t)
  rw [Law.serve_bind]
  exact Hop.leaves_bind (h t i) fun | (some a, s), u => h' a s (u a rfl) | (none, _), _ => fun _ e => nomatch e
end
theorem purposed : Purposed := fun F F' K u h => by
  cases u <;> simp only [purpose] at h <;> simp only [Prf.use, h]
end Rime.Estimates.Costs
