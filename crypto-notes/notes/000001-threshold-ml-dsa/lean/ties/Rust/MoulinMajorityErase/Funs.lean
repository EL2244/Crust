-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityErase.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : moulin_majority.Ext]

/-- [moulin_majority::sign::{moulin_majority::sign::Signing}::erase]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.Signing.erase (self : sign.Signing) : Result sign.Signing := do
  let g ← group.Group.Insts.CoreCloneClone.clone self.ch.group
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let ended ← channel.Channel.new g self.ch.me s
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fq)
  ok
    {
      self
        with
        ch := { ended with session := self.ch.session },
        live := (alloc.vec.Vec.new (Option sign.Attempt)),
        picks := (alloc.vec.Vec.new (Option moulin_core.pick.Pick)),
        own := s1
    }

end moulin_majority
