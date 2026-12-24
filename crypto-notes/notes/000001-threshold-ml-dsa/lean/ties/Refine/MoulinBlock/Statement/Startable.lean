import Refine.MoulinBlock.Statement.Sessions
/-! # The premises of the two starts can be met -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Classical
open Refine.MoulinUnaided.Wire
variable [X : moulin_unaided.Ext]

/-- At each parameter set the code has an identity, a share and a task on which the specification starts a signer whose reference string is taken to serve the
task (Met.Able gives such a string), and the
coordinator gives this task. The witness has two signers and the key 0. -/
def Startable : Prop := ∀ k : Size, ∃ id d s S, ∃ y : Slice U8, IdentityIs id d ∧ ShareIs s S ∧ sizeOf S.com = k ∧
  ∀ [Grade] (ε ω : Type) fresh, (∃ z, Blocking.party (ε := ε) (ω := ω) calls (fun _ => True) d S (bytes y.val) fresh = .ok z) ∧
    ∃ c, Blocking.coordinator (ε := ε) (ω := ω) calls S.com S.group [1, 2] = .ok (c, bytes y.val)
omit X in
/-- The tables lend their reference string, and take it back with no other change. -/
def Lent : Prop := ∀ t : Tables, tables.Tables.impl.crs eighteen t ⦃ r => r.1 = t.crs ∧ ∀ c, r.2 c = { t with crs := c } ⦄
end Refine.MoulinBlock
