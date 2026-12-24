import Refine.MoulinBlock.Refused.Joint.Statement
import Refine.MoulinBlock.Proof.JointGame
import Refine.MoulinBlock.Proof.Joint
import Block.Refused.Joined.Proof
import Refine.Feed.Proof.Bearing
/-! # The last steps read only that the key was born -/
noncomputable section
section
namespace Refine.MoulinBlock.Joint
open Common Common.Threshold _root_.Moulin Classical Function Refine.Feed
open Refine.MoulinUnaided (Setup)
open _root_.Block (τ Caps scheme capped model protocol)
open _root_.Block.Joined
open _root_.MoulinBlock.Engine (After Face Rest Tossed)
variable [g : Grade] (σ : Setup) (T : Tossing) (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ}
theorem forged_sameBorn (ok : σ.lenient) (lay : layoutOf σ T = layout (Z := Z) (C := C) (R := R)) (n) (A : Attacker Q Z C R) :
    Refused.forged σ T Q n A = Block.Joined.Refused.forgery Q n A :=
  chance_eq σ T Q ok lay (win := (model Q).bearing.unanswered 4) (fun f w w' e => by
    rw [← model_with, show (modelWith (onCode σ Q) (model Q)).bearing = modelWith (onCode σ Q) (model Q).bearing from rfl]
    simp only [Model.unanswered, Model.forged, Model.valid, e.log, protects_back, new_back, answered_back]) n A
end Refine.MoulinBlock.Joint
end

section
namespace Refine.MoulinBlock.Joint
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Common.Threshold _root_.Moulin Rust moulin_mpc moulin_block Classical Refine.Feed
open Refine.MoulinUnaided (Setup Words)
open Refine.MoulinUnaided.Wire (Wide calls coinOf)
open _root_.Block.Joined
open _root_.Block.Joined.Layout (placing steps View Placing Kind kindOf)
open _root_.MoulinBlock.Engine (Form Cell Results Heard)
variable {G : Engine.Setup}
theorem sameGameBorn : Refused.SameGame := fun wide _ σ T Q Z C R n A ok => forged_sameBorn σ T Q ok (funext (layout_eq wide σ T Z C R)) n A
theorem bounded_ofBorn (wide : Wide) [Grade] {N l} (h : Block.Joined.Refused.Secure N l) : Refused.Bounded N l := fun σ T Q Z C R n A α k M c a a' few =>
  sameGameBorn wide σ T Q Z C R n A c.1 ▸ h Q Z C R n A α k M c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 a a' c.2.2.2.2.2.1 c.2.2.2.2.2.2 few
theorem figured_ofBorn (wide : Wide) [Grade] {N κ e r f d} (h : Block.Joined.Refused.InNumbers N κ e r f d) : Refused.Figured N κ e r f d :=
  fun σ T Q Z C R n A k M c a a' few => sameGameBorn wide σ T Q Z C R n A c.1 ▸
    h Q Z C R n A k M c.2.1 a a' c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2 few
theorem carriedBorn : Refused.Carried := fun w =>
  have s := Block.Joined.joined_secureBorn; have f := Block.Joined.joined_numbersBorn
  ⟨⟨⟨@bounded_ofBorn w ⟨.small⟩ _ _ s.1.1, @bounded_ofBorn w ⟨.small⟩ _ _ s.1.2⟩, @bounded_ofBorn w ⟨.large⟩ _ _ s.2.1, @bounded_ofBorn w ⟨.large⟩ _ _ s.2.2⟩,
    ⟨@figured_ofBorn w ⟨.small⟩ _ _ _ _ _ _ f.1.1, @figured_ofBorn w ⟨.small⟩ _ _ _ _ _ _ f.1.2⟩,
    @figured_ofBorn w ⟨.large⟩ _ _ _ _ _ _ f.2.1, @figured_ofBorn w ⟨.large⟩ _ _ _ _ _ _ f.2.2⟩
end Refine.MoulinBlock.Joint
end

namespace Refine.MoulinBlock.Joint
theorem largerBorn : Refused.Larger := fun w _ σ T Q Z C R n A ok => by
  rw [sameGame w σ T Q Z C R n A ok, sameGameBorn w σ T Q Z C R n A ok]
  exact Block.joinedLarger _ _ _ _ _ _ _
end Refine.MoulinBlock.Joint
