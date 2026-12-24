import Refine.GlazeJoined.Proof.Relation.KeyVerify
/-! # The verifier of a key block -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)

/-- The last two clauses of KeyBlocks. -/
theorem key_verifies (w64 : Words64) (L : Layout) (U : Upsilon) (hU : RowWords U) : ∀ l ctx d binding (t : Fours) (π : Slice U8), LayoutIs l L → Words t.val →
    ((∀ x, x.length = L.key.hash → ¬ Padded d x) → keyblock.verify l ctx d binding U t π = .ok false) ∧ ∀ x, Padded d x → x.length = L.key.hash →
      Runs (keyblock.verify l ctx d binding U t π) (verifyKey cshake L (bytes ctx.val) x (bytes binding.val) (rowsOf U) (fourOf t) (bytes π.val)) (· = ·) :=
  fun _ ctx d binding t π h ht => ⟨Rel.key_tail w64 h ctx d binding U t π, Rel.key_runs w64 h ctx d binding U hU t ht π⟩

end Refine.GlazeJoined
