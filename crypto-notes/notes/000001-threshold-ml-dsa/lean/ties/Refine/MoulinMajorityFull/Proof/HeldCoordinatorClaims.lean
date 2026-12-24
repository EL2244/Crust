import Refine.MoulinMajorityFull.Proof.CoordinatorCodeSpec
import Refine.MoulinMajorityFull.Proof.HeldLaws
import Refine.MoulinMajorityFull.Proof.LevelConcrete
/-! # The claims on the coordinator's code at heldExt

The claims that take HeldLaws, each without that premise, at the class heldExt of Proof.HeldLaws. The main translation
still calls the model of Held, which follows the crate call by call. All else that the claims premise or leave out
stands as their own headers list it. -/
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
open moulin_majority_full.ring (heldExt)

/-- The bound at levels 1 and 2, with the stop as a number, at heldExt. -/
def ConcreteOnCoordinatorHeld (level : ℕ) : Prop := ∀ (G : Setup) (k : Kit G) (K : ∀ g, Calls g) (j₀ : Party G) (n M : ℕ)
    (r : Rest), k.Ok → Caps k M → System.Platform.numBits = 64 → let C := fun g => code (X := heldExt K g) j₀
  (∀ (A : Quantum.Attacker (Party G → Bytes) (OnBytes.Play G) Play.Reply OnBytes.Aim) (q d h : ℕ), A.Caps Play.isOra 1 q d h →
    q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h ≤ 2 ^ 180 → Common.Sends Play.isOra A.shadow M →
    BoundOn k level n C r A.shadow q d h (stopBound (Mix.mixed q d h) (2 ^ 35) (33 * 2 ^ 35) M n)) ∧
  ∀ (A : CombinedAdversary G) h, (∀ i, Law.Calls Play.isOra (A i) h) → h ≤ 2 ^ 180 → Common.Sends Play.isOra A M →
    BoundOn k level n C r A 0 0 h (stopBound (Gains.counted h) (2 ^ 35) (33 * 2 ^ 35) M n)

/-- The claims on the translated coordinator at heldExt, and that the model of Held follows the crate. -/
structure CoordinatorHeld : Prop where
  refs : ∀ (G : Setup) (k : Kit G) (K : ∀ g, Calls g) (g : Tables) (j₀ : Party G) key, k.Ok →
    System.Platform.numBits = 64 → (∀ pk, g.valid pk = true ↔ k.K.key pk) → ∃ ρ, CodeRef ρ (heldExt K g) k j₀ key
  coded : ∀ (G : Setup) (k : Kit G) (K : ∀ g, Calls g) (g : Tables) (j₀ : Party G), k.Ok →
    System.Platform.numBits = 64 → (∀ pk, g.valid pk = true ↔ k.K.key pk) →
    Coded k g (fun log => ∃ z ∈ log, Bad g z) (code (X := heldExt K g) j₀)
  carried : ∀ (G : Setup) (k : Kit G) (K : ∀ g, Calls g) (g : Tables) (j₀ : Party G), k.Ok →
    System.Platform.numBits = 64 → (∀ pk, g.valid pk = true ↔ k.K.key pk) →
    Carried k g (fun log => ∃ z ∈ log, Bad g z) (code (X := heldExt K g) j₀)
  bound : ∀ level, ConcreteOnCoordinatorHeld level
  follows : ∀ (K : ∀ g, Calls g) g, moulin_majority_full.ring.Follows (heldExt K g)

/-- The claims with the premise give the claims at heldExt. -/
theorem CoordinatorHeld.of (refs : CodeRefs) (coded : CodedOnCode) (carried : CarriedOnCode) (one : ∀ level, ConcreteOnCoordinator level) :
    CoordinatorHeld :=
  ⟨fun G k K g j₀ key ok hw hv => refs G k (heldExt K g) j₀ key ok hw hv (moulin_majority_full.ring.heldExt_laws K g),
    fun G k K g j₀ ok hw hv => coded G k (heldExt K g) j₀ ok hw hv (moulin_majority_full.ring.heldExt_laws K g),
    fun G k K g j₀ ok hw hv => carried G k (heldExt K g) j₀ ok hw hv (moulin_majority_full.ring.heldExt_laws K g),
    fun level G k K j₀ n M r ok caps hw =>
      one level G k (heldExt K) j₀ n M r ok caps hw (moulin_majority_full.ring.heldExt_tables K) (moulin_majority_full.ring.heldExt_laws K),
    moulin_majority_full.ring.heldExt_follows⟩
end Refine.MoulinMajorityFull.Level
