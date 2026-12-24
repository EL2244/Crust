import Refine.Yedoma.Proof.Code.Moves
import Refine.Yedoma.Proof.Code.Gifts
/-! # The calls on a party's run meet their laws on dense streams -/
noncomputable section
namespace Refine.Yedoma.Joined
open Refine.SeedEngine Refine.SeedEngine.Batch

theorem serves (W : Words64) (D : Dense) [X : seed_engine.Ext] (aes : Cipher) (A : Aes X aes) (L : Aligns X) : Starts (sight aes) where
  plan _ _ _ h := ⟨h.plan.1.fixed.1 ▸ h.plain.terms, h.plan.2.2, h.small, fun b => (h.run b).2.2.1⟩
  start _ _ _ _ _ _ _ F := starts W F
  admits _ _ _ _ _ _ _ _ F := admits F
  «open» _ _ _ _ _ _ F := opens W F A L
  guarded _ _ _ _ _ _ _ _ := guarded
  state _ _ h := let ⟨_, V⟩ := view W D h; V.state
  take _ _ reply F := takes W F A L D reply
  send _ _ F := sends W F A L D
  grow _ _ _ _ _ F := grows W F A L
  finish _ := finishes W A L
  points _ _ _ _ h hz hc := let ⟨_, V⟩ := view W D h; V.point hz hc
  values _ _ _ _ h hz hc := let ⟨_, V⟩ := view W D h; V.value hz hc
  gives _ _ _ := gives W
  shows _ _ _ := shows W
  hands _ _ _ _ _ hp hc _ := hands W hp hc
theorem servesOnDense : ServesOnDense := ⟨Dry.zero_dense, fun W D _ aes A L => serves W D aes A L⟩

end Refine.Yedoma.Joined
