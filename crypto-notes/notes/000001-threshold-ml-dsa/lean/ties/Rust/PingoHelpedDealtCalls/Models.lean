import Rust.PingoHelpedDealt.Funs
/-! # Models by hand for the pool on dealt masks

The class Dealing holds the calls that are not translated: the engine with its relay, the secret side of a deal and the matrix. -/
open Aeneas Aeneas.Std Result

namespace glaze_helped
class Dealing extends Ext where
  start : dealt.engine.Parts → Std.Array U8 64#usize → pingo.engine.Layout → Result (dealt.engine.Engine × alloc.vec.Vec U8)
  at_last : dealt.engine.Engine → Result Bool
  step : dealt.engine.Engine → dealt.engine.Parts → Slice U8 → Std.Array U8 32#usize → Result (core.result.Result dealt.engine.Next pingo.Abort)
  relay : pingo.params.Derived → Usize → Std.Array U8 64#usize → pingo.engine.Layout → Result dealt.engine.Relay
  round : dealt.engine.Relay → Slice (alloc.vec.Vec U8) → Result (core.result.Result dealt.engine.Replies pingo.Abort × dealt.engine.Relay)
  make : dealt.deal.Deal → dealt.groups.Groups → Result dealt.deal.Made
  drafts : dealt.deal.Deal → dealt.groups.Groups → Result dealt.deal.Drafts
  matrix : dealt.attempt.Twist → Result (alloc.vec.Vec I32)
variable [X : Dealing]
def dealt.engine.Engine.start := X.start
def dealt.engine.Engine.at_last := X.at_last
def dealt.engine.Engine.step := X.step
def dealt.engine.Relay.new := X.relay
def dealt.engine.Relay.impl.round := X.round
def dealt.deal.Deal.make := X.make
def dealt.deal.Deal.drafts := X.drafts
def dealt.attempt.Twist.matrix := X.matrix
end glaze_helped
