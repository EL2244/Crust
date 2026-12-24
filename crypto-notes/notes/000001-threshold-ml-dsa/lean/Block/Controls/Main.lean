import Block.Controls.Proof.Unbound
import Block.Controls.Proof.Forced
import Block.Controls.Proof.WireForges
/-! # The witnesses and controls for blocks, over ideal preprocessing and a trusted coin -/
namespace Block.Controls
open MoulinTracked.Signer (Kit lines18)

theorem resharing_stores : AnyKit @Reshares := reshares
theorem relay_delivers : AnyKit @Delivers := delivers
theorem rejects_means : ∀ [Kit], Meaning := meaning
theorem cover_needed : AnyKit @CoverNeeded := coverNeeded
theorem load_check_needed : OnLines @LoadCheckNeeded := ⟨@loadCheckNeeded lines18 _ lined18, @loadCheckNeeded wide18 _ linedWide⟩
theorem not_rare : OnLines @Often := ⟨@often lines18 _ lined18, @often wide18 _ linedWide⟩
theorem masks_needed : AnyKit @MasksNeeded := masksNeeded
theorem binding_needed : AnyKit @BindingNeeded := bindingNeeded
theorem relay_forced : OnLines @Forced := ⟨@forced lines18 _ _ lined18 steady18, @forced wide18 _ _ linedWide steadyWide⟩
theorem wire_resharing_stores : AnyKit @Wire.Reshares := Wire.reshares
theorem wire_relay_delivers : AnyKit @Wire.Delivers := Wire.delivers
theorem wire_relay_forced : OnLines @Wire.Forced :=
  ⟨@Wire.forced lines18 _ _ lined18 steady18, @Wire.forced wide18 _ _ linedWide steadyWide⟩
theorem wire_forges : ∀ [kit : Kit] [NeZero kit.m], Wire.Forges := Wire.forges

end Block.Controls
