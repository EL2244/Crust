import Refine.LargeEngine.Statement.Base
import Refine.LargeEngine.Proof.Laws.Bit
import Refine.LargeEngine.Proof.Laws.Small
import Refine.LargeEngine.Proof.Laws.Wide
import Refine.LargeEngine.Proof.Laws.Q
import Refine.LargeEngine.Proof.Laws.Huge
/-! # The five rings meet the laws -/
namespace Refine.LargeEngine.Proof
open Refine.SeedEngine
theorem lawful_holds : Lawful := fun W => ⟨held_bit W, held_small W, held_wide W, held_q W, held_huge W⟩

section
variable [h : Fact Words64]
instance heldBit : HeldLaws onBit .Bit := (lawful_holds h.out).1
instance heldSmall : HeldLaws onSmall .Small := (lawful_holds h.out).2.1
instance heldWide : HeldLaws onWide .Wide := (lawful_holds h.out).2.2.1
instance heldQ : HeldLaws onQ .Q := (lawful_holds h.out).2.2.2.1
instance heldHuge : HeldLaws onHuge .Huge := (lawful_holds h.out).2.2.2.2
instance lawsBit : Laws large_engine.base.Bit.Insts.Large_engineBaseBaseU64 .Bit := heldBit.toLaws
instance lawsSmall : Laws large_engine.base.Small.Insts.Large_engineBaseBaseU32 .Small := heldSmall.toLaws
instance lawsWide : Laws large_engine.base.Wide.Insts.Large_engineBaseBaseU64 .Wide := heldWide.toLaws
instance lawsQ : Laws large_engine.base.Q.Insts.Large_engineBaseBaseU32 .Q := heldQ.toLaws
instance lawsHuge : Laws large_engine.base.Huge.Insts.Large_engineBaseBaseU128 .Huge := heldHuge.toLaws
end
end Refine.LargeEngine.Proof
