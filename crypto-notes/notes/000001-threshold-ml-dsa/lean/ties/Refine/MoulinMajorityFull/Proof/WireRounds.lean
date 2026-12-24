import Refine.MoulinMajorityFull.Proof.WireFieldCalls
import Rust.MoulinMajorityFull.Funs.Rounds
open MoulinMajority
open moulin_majority_full.rounds
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup}

@[step] theorem rounds_nonces_spec : rounds.nonces ⦃ c => ∀ (t : MoulinMajority.Task G) n kept, FieldIs t n kept c .nonces ⦄ := by
  unfold rounds.nonces
  step*
  subst_vars
  simp_all [FieldIs, OneOctets, sideParties, Field.senders, routeKind, routeFrom, routeTo, routeName]

@[step] theorem rounds_empty_spec (w : wire.Name) :
    empty w ⦃ l => ∃ c, l.val = [c] ∧ ∀ (t : MoulinMajority.Task G) n kept, FieldIs t n kept c (.echo (nameOf w) t.partyList (targetParties t .Old)) ⦄ := by
  unfold empty
  step*
  refine ⟨f, by simpa using l_post, fun t n kept => ?_⟩
  simp_all [FieldIs, VecsAre, sideParties, Field.senders, routeKind, routeFrom, routeTo, routeName]

@[step] theorem rounds_between_spec (w : wire.Name) (a b : quorum.Side) :
    between w a b ⦃ l => ∃ c, l.val = [c] ∧ ∀ (t : MoulinMajority.Task G) n kept, (t.receivers = ∅ → a ≠ .New ∧ b ≠ .New) →
      FieldIs t n kept c (.echo (nameOf w) (sideParties t a) (targetParties t b)) ⦄ := by
  unfold between
  step*
  refine ⟨f1, by simpa using l_post, fun t n kept hn => ?_⟩
  subst_vars
  simp_all [FieldIs, VecsAre, Field.senders, routeKind, routeFrom, routeTo]
theorem rounds_empty_zero (w : wire.Name) :
    empty w ⦃ l => ∃ c, l.val = [c] ∧ ∀ (t : MoulinMajority.Task G) n kept, t.slots = 0 → FieldIs t n kept c (.echo (nameOf w) t.partyList t.partyList) ⦄ :=
  spec_mono (rounds_empty_spec (G := G) w) fun _ ⟨c, e, h⟩ => ⟨c, e, fun t n kept z => by have := h t n kept; rwa [targetParties_zero z] at this⟩
end Refine.MoulinMajorityFull
