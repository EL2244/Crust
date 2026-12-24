import ExactSeeds.Joined.Witness.SetupMet
import ExactSeeds.Joined.Statement.Reduction
import ExactSeeds.SlotBatch.Main
import ExactSeeds.Robust.Witness.JoinQuietGames
/-! # The records that the reductions to ideal batches keep, built

Each reduction starts from a clerk with no batch and answers from behind it. Offers arise in a run. Here each of these records has a value
on set-ups at the sizes of the design. The offer holds zeros and names no bits, which means no batch would go on under it. -/
noncomputable section
namespace ExactSeeds.Joined.Witness.Built
open Classical Finset Common

/-- **Offers, clerks and what stands behind batches exist** on a family of set-ups among nine holders. -/
theorem records_met (b : Bool) (W : World) : ∃ (G : Shares.Engine (nine b)) (J : Mat → Setup (nine b) G) (h : ∀ A, (J A).D.Sound), G.Sized ∧
    ∀ A, Nonempty ((J A).Offer (h A)) ∧ Nonempty (Clerk J h A) ∧ Nonempty ((J A).Back (h A) _ (Told J h W)) :=
  let ⟨_, _, _, G, J, h, sized, _⟩ := fits_met b ∅ (by decide)
  ⟨G, J, h, sized, fun A =>
    let w : Clerk J h A := ⟨Setup.Inner.start, none, [], 0, fun _ => [], fun _ _ => false⟩
    ⟨⟨⟨Classical.arbitrary _, (⟨A, 0, ⟨∅, none, 0, 0, 0, []⟩, ⟨fun _ => False, 0, ⟨fun _ _ => none, 0⟩⟩, fun _ => none, .blank⟩, .blank), 0⟩⟩,
      ⟨w⟩, ⟨w.back W⟩⟩⟩
open SlotBatch.Joined in
/-- **The same on slots**, among 25 holders. -/
theorem records_met_slots (lever brief : Bool) (W : World) : ∃ (Γ : Profile) (G : SlotRuns.Engine Γ) (J : Mat → SlotBatch.Joined.Setup Γ G)
    (h : ∀ A, (J A).D.Sound), Wide Γ ∧ G.Sized ∧
    ∀ A, Nonempty ((J A).Offer (h A)) ∧ Nonempty (SlotBatch.Joined.Clerk J h A) ∧ Nonempty ((J A).Back (h A) _ (SlotBatch.Joined.Told J h W)) :=
  let ⟨Γ, wide, all⟩ := SlotBatch.premisesMet lever brief
  let ⟨G, J, runs, met⟩ := all ∅ (Nat.zero_le _)
  ⟨Γ, G, J, fun A => (met A).fits.2, wide, runs.sized, fun A =>
    let w : SlotBatch.Joined.Clerk J (fun A => (met A).fits.2) A := ⟨SlotBatch.Joined.Setup.Inner.start, none, [], 0, fun _ => [], fun _ _ => false⟩
    ⟨⟨⟨Classical.arbitrary _, (⟨A, 0, ⟨∅, none, 0, 0, 0, []⟩, ⟨fun _ => False, 0, ⟨fun _ _ => none, 0⟩⟩, fun _ => none, .blank⟩, .blank), 0⟩⟩,
      ⟨w⟩, ⟨w.back W⟩⟩⟩
open Robust Robust.Join in
/-- **The same in the robust form**, among 25 holders. -/
theorem records_met_robust (admits : Bytes → Prop) (W : World) : let Γ : Robust.Profile := ⟨25, 8, design, true, admits⟩
    ∃ (G : Robust.Engine Γ) (J : Mat → Join.Setup Γ G) (h : ∀ A, (J A).D.Sound), G.Fits ∧
    ∀ A, Nonempty ((J A).Offer (h A)) ∧ Nonempty (Join.Clerk J h A) ∧ Nonempty ((J A).Back (h A) _ (Heard J h W)) :=
  let ⟨G, J, _, fits, _, met, _⟩ := (Robust.Witness.join_met admits 0 0).2.2 ∅ (Nat.zero_le _)
  ⟨G, J, fun A => (met A).fits.2, fits, fun A =>
    let w : Join.Clerk J (fun A => (met A).fits.2) A :=
      ⟨Join.Setup.Inner'.start, none, [], 0, fun _ => [], fun _ _ => false, fun _ => .start, .start _, fun _ _ _ => none, fun _ => none⟩
    ⟨⟨⟨Classical.arbitrary _, (⟨A, 0, ⟨∅, none, 0, 0, 0, []⟩, ⟨fun _ => False, 0, ⟨fun _ _ => none, 0⟩⟩, fun _ => none, .blank⟩, .blank), 0⟩⟩,
      ⟨w⟩, ⟨w.back W⟩⟩⟩
end ExactSeeds.Joined.Witness.Built
