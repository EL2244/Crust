import Refine.GlazeJoined.Proof.Defs
/-! # How the sent values of a proof read -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)

/-- The root, the test, the digest, the leaf and the salt of m are those of M. -/
structure HeadIs (m : relation.Sent) (L : Layout) (ctx : Bytes) (M : Sent) : Prop where
  (root : Padded m.root M.root ∧ M.root.length = L.block.hash) (test : Holds m.test.val M.test ∧ M.test.length = L.block.tests * L.block.span)
  (block : Padded m.block (blockDigest cshake L.block ctx M.root M.test)) (leaf : Holds m.leaf.val M.leaf ∧ M.leaf.length = 267)
  (salt : bytes m.salt.val = M.salt)
/-- All values of m are those of M, with their lengths. -/
structure SentIs (m : relation.Sent) (L : Layout) (ctx : Bytes) (M : Sent) : Prop extends HeadIs m L ctx M where
  (masked : Holds m.masked.val M.masked ∧ M.masked.length = L.rows) (z : ints m.z.val = M.z ∧ M.z.length = L.rows ∧ ∀ x ∈ M.z, |x| ≤ 2 ^ 40)
  (later : Holds m.later.val M.later ∧ M.later.length = 133) (flips : nats m.flips.val = M.flips ∧ M.flips.length = 215 ∧ ∀ x ∈ M.flips, x ≤ 1)

end Refine.GlazeJoined
