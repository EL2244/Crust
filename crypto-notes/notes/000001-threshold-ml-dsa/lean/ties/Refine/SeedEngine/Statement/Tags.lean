import Refine.SeedEngine.Statement.Keys
/-! # Tags and seals

Algorithm 7 of specs/seed-engine.md, on keys and bytes. -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (read)

/-- The other members of a set, rising. -/
def besides (U j : ℕ) : List ℕ := ((List.range 32).filter U.testBit).erase j
/-- The tag of a guard toward a sender, under the pair key with l. -/
def sealTag (k : keys.Keys) (r : ℕ) (g : Bytes) (l guard sender : ℕ) : Bytes :=
  read (tape k l "seed-engine/seal-tag" (le 2 r ++ g ++ (le 1 guard ++ le 1 sender))) 0 32
/-- The tags of all other guards toward the holder of k, and its own tags toward all other senders. -/
def tagsIn (k : keys.Keys) (r : ℕ) (g : Bytes) (guards : ℕ) : Bytes := (besides guards k.me.val).flatMap fun l => sealTag k r g l l k.me.val
def tagsOut (k : keys.Keys) (r : ℕ) (g : Bytes) (senders : ℕ) : Bytes := (besides senders k.me.val).flatMap fun l => sealTag k r g l k.me.val l
/-- The message b of sender j plus the stream of its seal. -/
def underSeal (guards r j : ℕ) (g tags b : Bytes) : Bytes :=
  xorBytes b (read (oracle "seed-engine/seal" (le 4 guards ++ le 2 r ++ le 1 j ++ g ++ tags)) 0 b.length)
/-- The sum of tags of 32 bytes each. -/
def tagSum (tags : Bytes) : Bytes :=
  (List.range (tags.length / 32)).foldl (fun sum i => xorBytes sum ((tags.drop (32 * i)).take 32)) (List.replicate 32 0)

/-- The calls on prints, tags and seals. -/
def Tags : Prop := Words64 →
  (∀ k, sealed.Keys.print k ⦃ p => p.map (bytes ·.val.val) = printOf k ⦄ ∧
    ∀ p, sealed.Keys.prints k p ⦃ b => (b = true ↔ printOf k = p.map (bytes ·.val.val)) ⦄) ∧
  (∀ (k : keys.Keys) (r : Usize) (g : Array U8 64#usize) (U : U32), k.me.val < 32 → Marked k → U.val < 2 ^ k.pairs.val.length →
    sealed.Keys.tags_in k r g U ⦃ t => bytes t.val.val = tagsIn k r.val (bytes g.val) U.val ⦄ ∧
    ∀ out : alloc.vec.Vec U8, out.val.length < 2 ^ 60 →
      sealed.Keys.tags_out k r g U out ⦃ t => bytes t.val = bytes out.val ++ tagsOut k r.val (bytes g.val) U.val ⦄) ∧
  ∀ tags : Slice U8, (32 ∣ tags.val.length → sealed.sum tags ⦃ s => bytes s.val = tagSum (bytes tags.val) ⦄) ∧
    ∀ (U : U32) (r j : Usize) (g : Array U8 64#usize) (b : Slice U8), b.val.length < 2 ^ 62 →
      sealed.add_stream U r g j tags b ⦃ c => bytes c.val = underSeal U.val r.val j.val (bytes g.val) (bytes tags.val) (bytes b.val) ⦄

end Refine.SeedEngine
