import Refine.RimeEarned.Statement.Signer
/-! # The digests that a key of a fixed set keeps

The claims hold on any values in memory, with no relation to a load. A rest that a process has kept meets its check value alone (Kept). That the kept digests come from a second derivation, or that a load tests them, is not stated. -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Result Rust rime_earned rime_earned.fixed_set RimeCapped
open Fips204 (Bytes)
/-- The short digest reads gid, the number, the own key and the record of the row, and held reads gid, the number, the own key and the
piece, with four bytes for each coefficient. A new rest is refused if both return (shown for short lists) and one differs from the kept one. -/
structure FixedClaims [rime_earned.Ext] (φ : Fns) : Prop where
  briefRead : ∀ (g : group.Group) j key r, g.row.record = ok r → r.length ≤ 2 ^ 10 →
    recover.brief g j key ⦃ (bytes ·.val = φ.H "paired" [bytes g.gid.val, le 2 j.val, bytes key.val, bytes r.val] 32) ⦄
  heldRead : ∀ (g : group.Group) j key (v : Slice (Array I32 256#usize)), v.length ≤ 2 ^ 11 →
    recover.held g j key v ⦃ (bytes ·.val = φ.H "held" [bytes g.gid.val, le 2 j.val, bytes key.val,
      (List.range (256 * v.length)).flatMap fun p => le 4 (((v.val[p / 256]!).val[p % 256]!).val % 2 ^ 32).toNat] 32) ⦄
  refuse : ∀ (x : recover.Piece) (g : group.Group) j k s, recover.brief g j x.key = ok k → recover.held g j x.key x.x.deref = ok s →
    k ≠ x.short ∨ s ≠ x.seal → signer.Signer.form ⟨g, j, .Fixed x⟩ = fun _ => ok (.Err .Nobody)
def FixedHeld : Prop := ∀ [rime_earned.Ext] φ, Computes φ → FixedClaims φ
end Refine.RimeEarned
