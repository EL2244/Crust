import Refine.SeedEngine.Statement.Bytes
/-! # The hash of a part

Section 1 of specs/moulin-on-coverings.md: the hash h_i of part i of round r reads the last digest and the replies of the part. -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine
open Common (Bytes)
open Refine.Mldsa (Took cshakeHead)

/-- The sponge of part i of round r after the digest g and the bytes e, and the hash of the part. -/
def InPart (x : mldsa.keccak.Xof) (r : ℕ) (g : Bytes) (i : ℕ) (e : Bytes) : Prop :=
  Took x 136 24 0x04 (cshakeHead [] (text "seed-engine/part") ++ (le 2 r ++ g ++ le 1 i ++ e))
def partHash (r : ℕ) (g : Bytes) (i : ℕ) (e : Bytes) : Bytes := digest "seed-engine/part" (le 2 r ++ g ++ le 1 i ++ e)

/-- part starts the sponge, which takes bytes and gives the hash. It reads two bytes of r and one of i. -/
def PartHashes : Prop :=
  (∀ (r i : Usize) (g : Array U8 64#usize), hash.part r g i ⦃ x => InPart x r.val (bytes g.val) i.val [] ⦄) ∧
  ∀ x r g i e, InPart x r g i e → (∀ b : Slice U8, mldsa.keccak.Xof.absorb x b ⦃ y => InPart y r g i (e ++ bytes b.val) ⦄) ∧
    mldsa.keccak.Xof.digest64 x ⦃ h => bytes h.val = partHash r g i e ⦄

end Refine.SeedEngine
