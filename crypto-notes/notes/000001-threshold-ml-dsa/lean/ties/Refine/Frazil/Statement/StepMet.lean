import Refine.Frazil.Statement.Ends
/-! # A step that passes

The premises of Steps can be met together, and a step passes on each reply under which Pick passes. -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine

variable [X : Ext]
/-- **A step can pass.** Under each Listed row, some signer, list and memory meet all premises of Steps, with one position, whose attempt is
held with the commitment 0, and no pick yet. A first Step on that position then passes on each reply of 64 bytes, wherever the streams are rich and Pick passes on the commitment 0 under the shift that the
reply gives. It answers in three rounds with one masked number in seven bytes, and in two rounds with the terms for the keys of the
coin and one body. -/
def StepMet : Prop := Words64 → ∀ p, Listed p → ∀ aes, Real X aes → ∃ (s : list.Signer) (l : list.List) (st : stock.Stock),
  s.share.group.profile = p ∧ FitSigner s ∧ FitList p s.share.me.val (opened l) ∧ FitStock p st.val ∧
  Committed st.val (opened l) ∧ (opened l).positions.length = 1 ∧ (opened l).picks = [] ∧
  (∃ a ∈ Store.attempt st.val ((opened l).attemptAt 0), IsDigits a.1.w.val 0) ∧ ∀ reply : Slice U8, reply.val.length = 64 → (Rich → (∀ y, shiftOf (bytes reply.val) (opened l).first 0 = some y → (chosen (matrix s.share.group) (opened l).mu 0 y).isSome) →
    list.List.step l s st 1#usize reply (alloc.vec.Vec.new U8) ⦃ r l' _ out => r = .Ok () ∧ out.val.length = answerLength p true 0 1 ∧ (opened l').picks.length = 1 ⦄)

/-- **A step passes after a late approval.** In the specification, a list waits on a memory that fits, takes its approval, and then
answers a first Step, where the streams are rich and Pick passes. In three rounds this Step also passes before the approval, so no body
that was held back is shown to leave. -/
def Holder.Through : Prop := Words64 → ∀ p, Listed p → ∀ aes, Real X aes → ∃ (s : list.Signer) (m : Holder.Memory) (o : Opened) (A : party.Approval),
  s.share.group.profile = p ∧ Holder.FitMemory p s.share.me.val m ∧ m.lists = [o] ∧ o.waits ∧ (m.approve s A o.first).1 = .ok () ∧
  ∀ reply : Slice U8, reply.val.length = 64 → Rich → (∀ y, shiftOf (bytes reply.val) o.first 0 = some y → (chosen (matrix s.share.group) o.mu 0 y).isSome) →
    let b := Desk.entry 1 o.coin (le 1 1 ++ bytes reply.val)
    ∃ y m', (m.approve s A o.first).2.sign aes s none b = some (.ok y, m') ∧ (Three p → ∃ m'', m.sign aes s none b = some (.ok y, m''))

end Refine.Frazil
