import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Whole.Register
noncomputable section
namespace MoulinUnaided.Whole.Committees.Register
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Pairwise.OnHosts (Up given)
open Moulin.Engine
open _root_.Common (Layer Game Gains Nothing Sends onBelow)
variable {G : Box.Setup} {α β σ₀ Q : Type} {R : Q → Type} {n : ℕ} (k : Kit G) (Φ : Family G n R α σ₀)

theorem taking_steps (c : Up (net k Φ) k.N ⊕ Empty → Bool) (w : ℕ) (hc : ∀ y, Up.isOra y = false → (c (.inl y)).toNat ≤ w) :
    (registering (β := β) k Φ).Steps (isOra k Φ) c (fun _ => True) w where
  first _ := trivial
  host x s hx _ := by
    rcases x with b | x
    · simp only [registering]
      split
      · exact ⟨hc _ rfl, fun _ => trivial⟩
      · trivial
    · cases x with
      | go y e =>
        rcases y with ⟨l, _ | y⟩
        · exact ⟨hc _ rfl, fun _ => trivial⟩
        · cases y <;> simp only [registering] <;> (try split) <;> first | trivial | exact ⟨hc _ rfl, fun _ => trivial⟩
      | _ => first | exact (hx rfl).elim | exact ⟨hc _ rfl, fun _ => trivial⟩ | trivial
  last _ _ _ := trivial
theorem taking_calls : (registering (β := β) k Φ).Steps (isOra k Φ) (Sum.elim Up.isOra fun _ => true) (fun _ => True) 0 :=
  taking_steps k Φ _ 0 fun _ h => (congrArg Bool.toNat h).le

end MoulinUnaided.Whole.Committees.Register
