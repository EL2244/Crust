import Refine.RimeStamped.Proof.BatchBase
import Refine.RimeStamped.Statement.Calls
/-! # The states of a batch as values of the statement -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
open Aeneas Aeneas.Std Common Rust rime Rime.Mldsa87.Encoding
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} (O : Oracles φ κ) (g : Group (G φ κ))

structure IsBegun (x : batch.Batch) (S : SignerSet (G φ κ)) (hd : Fin ρ.n → Dig) : Prop where
  (gid : dig x.gid = g.gid) (set : IsSet x.s S.1) (signers : AreParties x.signers.val (listOf S.1))
  (handles : owned x.handles.val = (listOf S.1).map fun j => (hd j).bytes)
structure IsListed (x : batch.Listed) (S : SignerSet (G φ κ)) (hd : Fin ρ.n → Dig) (c : Stamped.Batch ρ) : Prop where
  (b : IsBegun g x.b S hd) (listed : bytes x.listed.val = listedBytes S c)
structure IsReady (x : batch.Ready) (S : SignerSet (G φ κ)) (hd : Fin ρ.n → Dig) (c : Stamped.Batch ρ) (sd : Fin ρ.n → Seed) : Prop where
  (l : IsListed g x.l S hd c) (sds : bytes x.sds.val = (listOf S.1).flatMap fun j => (sd j).bytes)
  (dg : dig x.dg = digestOf O g S c ⟨sd, 0, [], []⟩)
structure IsSigning (x : batch.Signing) (S : SignerSet (G φ κ)) (c : Stamped.Batch ρ) (q : Asked ρ) : Prop where
  (l : ∃ hd, IsListed g x.l S hd c) (content : IsContent O g S c q x.c) (passes : Passes O g S c q)
  (ctx : bytes x.ctx.val = stamped O g S c q) (msg : bytes x.msg.val = q.msg)
end Rime.Mldsa87.StampedTie
