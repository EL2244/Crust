import Refine.Gyre.Statement.Member
/-! # The tests at the head of the calls that take a store's contents or a record's name -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust
open _root_.Gyre
variable [Ext] {O : Party.Oracles}

theorem join_heldAs (me task i link share fresh) :
    member.Member.join me task i link (heldAs share) fresh = member.Member.enter me task i link share fresh := by
  cases share <;> rfl
theorem receive_heldAs (me task i link share b fresh) :
    newcomer.receive me task i link (heldAs share) b fresh = newcomer.take_gifts me task i link share b fresh := by
  cases share <;> rfl
/-- Under the record of its own task a member takes the approval. -/
theorem Simulates.own {R} (S : Simulates O R) (keyed x y) (context m : Slice U8) (h : R keyed x y) (hm : m.val.length < 2 ^ 62) :
    approveOwn x context m ⦃ ok x' => (ok = true ↔ context.val.length ≤ 255) ∧ R keyed x' (y.approve O (bytes context.val) (bytes m.val)) ⦄ :=
  spec_bind (S.record keyed x y h) fun r e => spec_mono (S.approve keyed x y r context m h hm) fun _ q => q.1 e
end Refine.Gyre
