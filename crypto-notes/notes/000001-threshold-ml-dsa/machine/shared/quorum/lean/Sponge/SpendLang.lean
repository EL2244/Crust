import Sponge.SpendLangA
/-! Entries that are well formed. -/
namespace Threshold.Sponge
open Skel Lang

/-- An entry that is well formed, on arrays of bytes. -/
structure Formed (p : Proc) : Prop where
  head : p.head.wf = .ok ()
  bytes : ∀ a ∈ p.head.params, a.w = .u8
  two : 2 ≤ p.head.params.length
  body : ∃ sc, p.body.wf p.head true [] [] = .ok sc
end Threshold.Sponge
