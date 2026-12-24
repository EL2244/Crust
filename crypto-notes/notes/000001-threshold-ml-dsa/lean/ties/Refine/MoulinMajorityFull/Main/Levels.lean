import Refine.MoulinMajorityFull.Proof.LevelConcrete
import Refine.MoulinMajorityFull.Proof.LevelPaceTop
import Refine.MoulinMajorityFull.Proof.LevelStopTop
import Refine.MoulinMajorityFull.Proof.LevelTop
import MoulinMajority.Proof.Combined.All
/-! # Levels 1 and 2 for the translated coordinator

combinedOnCoordinator_of and concreteOnCoordinator_of carry the combined bound at each level to the translated
coordinator. Both take as a premise that the code tracks a model of its calls (CodedOnCode), which Main.Coordinator
meets. The first leaves the stop as a chance, and the second bounds it by a number. -/
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup}

/-- CodedOnCode, read at each drawn table. -/
theorem coded_at (hCo : CodedOnCode) (k : Kit G) (ok : k.Ok) (E : Tables → MoulinMajority.Rust.Ext) (j₀ : Party G)
    (hw : System.Platform.numBits = 64) (hE : ∀ g, (E g).toTables = g) (laws : ∀ g, moulin_majority_full.ring.HeldLaws (E g)) (r : Rest)
    (d : Drawn) :
    Coded k (Tables.of k r d) (fun log => ∃ z ∈ log, Bad (Tables.of k r d) z) (code (X := E (Tables.of k r d)) j₀) := by
  have h := hCo G k (E (Tables.of k r d)) j₀ ok hw (fun pk => by
    rw [show (E (Tables.of k r d)).valid = (Tables.of k r d).valid from congrArg Tables.valid (hE _)]
    exact decide_eq_true_iff) (laws _)
  rwa [hE] at h

/-- CodedOnCode gives the bound with the stop as a chance. -/
theorem combinedOnCoordinator_of (hCo : CodedOnCode) (level : ℕ) : CombinedOnCoordinator level := by
  intro G k E j₀ n M r ok caps hw hE laws
  have base := fun (A : CombinedAdversary G) => (boundOn_le k ok level n (fun g => code (X := E g) j₀)
    (fun g log => ∃ z ∈ log, Bad g z) (fun _ _ _ s ⟨z, hz, hb⟩ => ⟨z, s hz, hb⟩) r (coded_at hCo k ok E j₀ hw hE laws r) A).trans
    (add_le_add (one_le_whole k level (met k n A)) le_rfl)
  have held := (claims.1 level) G k n M ok caps
  refine ⟨fun A q d h hA hq hd hh hs Y Z hZ hY => ?_, fun A h hA hh hs Y Z hZ hY => ?_⟩
  · have u := held.1 A q d h hA hq hd hh hs Y Z hZ hY
    have b := base A.shadow
    linarith
  · have u := held.2 A h hA hh hs Y Z hZ hY
    have b := base A
    linarith

/-- After each question to the cheaters the model asks at most 2^35 points before the next, and it asks at most 33 · 2^35
(n + 1)^2 in a play of at most n batches. -/
theorem modelPace_value : ModelPace (2 ^ 35) (33 * 2 ^ 35) :=
  modelPace_le paceW_le (Nat.mul_le_mul_left _ paceW_le) modelPace

/-- CodedOnCode gives the bound with the stop as a number. -/
theorem concreteOnCoordinator_of (hCo : CodedOnCode) (level : ℕ) : ConcreteOnCoordinator level := by
  intro G k E j₀ n M r ok caps hw hE laws
  have base := combinedOnCoordinator_of hCo level G k E j₀ n M r ok caps hw hE laws
  refine ⟨fun A q d h hA hq hd hh hs Y Z hZ hY => ?_, fun A h hA hh hs Y Z hZ hY => ?_⟩
  · have u := base.1 A q d h hA hq hd hh hs Y Z hZ hY
    beta_reduce at u
    have s := stopOn_le k modelPace_value ok level n M r A.shadow (Mix.mixed q d h) (Mix.claim _ _ _ _ _ A q d h hA) hs
    exact u.trans (add_le_add le_rfl s)
  · have u := base.2 A h hA hh hs Y Z hZ hY
    beta_reduce at u
    have s := stopOn_le k modelPace_value ok level n M r A (Gains.counted h) ((Hop.tools.meets _ _ _ _ _).1 A h hA) hs
    exact u.trans (add_le_add le_rfl s)

end Refine.MoulinMajorityFull.Level
