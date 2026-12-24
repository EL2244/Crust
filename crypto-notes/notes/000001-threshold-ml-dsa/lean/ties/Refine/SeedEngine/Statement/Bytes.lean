import Refine.SeedEngine.Statement.Readings
/-! # The calls on byte forms and hashes

Each reader of bits, values, residues and elements of F returns on all bytes, and refuses another length, a fill bit that is set and a residue of q or more. -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine
open Refine.Mldsa (Gives Took read cshakeHead)

/-- The words hold these numbers. -/
abbrev Hold (v : alloc.vec.Vec U32) (l : List ℕ) : Prop := nats v.val = l
/-- The words hold the count bits of n. -/
def HoldBits (count : ℕ) (v : alloc.vec.Vec U64) (n : ℕ) : Prop := v.val.length = (count + 63) / 64 ∧ wide v.val = n

/-- The readers, for counts under 2^56. -/
def Takes : Prop := Words64 → ∀ (b : Slice U8) (count bits : Usize) (whole : Bool), count.val < 2 ^ 56 →
  wire.take_bits b count ⦃ r => Matches (HoldBits count.val) r (orElse .Malformed (unpackBits count.val (bytes b.val))) ⦄ ∧
  (bits.val ≤ 32 → wire.bytes count bits ⦃ r => r.val = (count.val * bits.val + 7) / 8 ⦄ ∧
    wire.take_values b count bits ⦃ r => Matches Hold r (orElse .Malformed (unpack bits.val count.val (bytes b.val))) ⦄) ∧
  wire.take_residues b count ⦃ r => Matches Hold r (orElse .Malformed (unpackQ count.val (bytes b.val))) ⦄ ∧
  wire.take_f b ⦃ r => Matches (fun a l => nats a.val = l) r (orElse .Malformed (unpackQ 11 (bytes b.val))) ⦄ ∧
  wire.take_ring b whole count ⦃ r => Matches Hold r (orElse .Malformed (unpackRing whole count.val (bytes b.val))) ⦄

/-- The writers, onto under 2^60 bytes, for under 2^60 bits or under 2^56 values. -/
def Puts : Prop := Words64 → ∀ out : alloc.vec.Vec U8, out.val.length < 2 ^ 60 →
  (∀ (words : Slice U64) (count : Usize), count.val ≤ 64 * words.val.length → count.val < 2 ^ 60 →
    wire.put_bits out words count ⦃ r => bytes r.val = bytes out.val ++ le ((count.val + 7) / 8) (wide words.val) ⦄) ∧
  (∀ (values : Slice U32) (bits : Usize), values.val.length < 2 ^ 56 → bits.val ≤ 32 → (∀ x ∈ values.val, x.val < 2 ^ bits.val) →
    wire.put_values out values bits ⦃ r => bytes r.val = bytes out.val ++ pack bits.val (nats values.val) ⦄) ∧
  (∀ x : fq.F, Red x.val → wire.put_f out x ⦃ r => bytes r.val = bytes out.val ++ fBytes (elF x) ⦄) ∧
  ∀ (values : Slice U32) (whole : Bool), values.val.length < 2 ^ 56 → Red values.val →
    wire.put_ring out values whole ⦃ r => bytes r.val = bytes out.val ++ packRing whole (nats values.val) ⦄

/-- copy_bits writes a run of bits where zeros stood, and changes no other bit. -/
def Copies : Prop := Words64 → ∀ (target source : Slice U64) (to' from' len : Usize), target.val.length < 2 ^ 56 →
  source.val.length < 2 ^ 56 → to'.val + len.val ≤ 64 * target.val.length → from'.val + len.val ≤ 64 * source.val.length →
  (∀ i < len.val, bit target.val (to'.val + i) = false) →
  wire.copy_bits target to' source from' len ⦃ r => r.val.length = target.val.length ∧ ∀ i, bit r.val i =
    if to'.val ≤ i ∧ i < to'.val + len.val then bit source.val (from'.val + (i - to'.val)) else bit target.val i ⦄

/-- A label that is short and not empty. -/
def Label (s : String) : Prop := 0 < (text s).length ∧ (text s).length < 2 ^ 16
/-- The parts of an input, end to end. -/
def joined (p : Slice (Slice U8)) : Common.Bytes := (parts p.val).flatten
/-- The sponge of the chain for round r after the digest g and the bytes e. -/
def Chains (x : mldsa.keccak.Xof) (r : ℕ) (g e : Common.Bytes) : Prop :=
  Took x 136 24 0x04 (cshakeHead [] (text "seed-engine/chain") ++ (le 2 r ++ g ++ e))

/-- The calls of hash.rs. BelowQ returns if the stream holds enough strings under q. -/
def Hashes : Prop :=
  (∀ s, Label s → ∀ (key : Array U8 32#usize) p,
    hash.oracle (toStr s) p ⦃ r => Gives r (oracle s (joined p)) 0 ⦄ ∧ hash.digest (toStr s) p ⦃ r => bytes r.val = digest s (joined p) ⦄ ∧
    hash.prf key (toStr s) p ⦃ r => Gives r (prf (bytes key.val) s (joined p)) 0 ⦄ ∧
    hash.short key (toStr s) p ⦃ r => bytes r.val = short (bytes key.val) s (joined p) ⦄) ∧
  (∀ st t i (out : Slice U32) l j, Gives st t i → manyBelowQ t out.val.length i = some (l, j) →
    hash.residues st out ⦃ st' r => nats r.val = l ∧ Gives st' t j ⦄) ∧
  (∀ (r : Usize) (g : Array U8 64#usize), hash.chain r g ⦃ x => Chains x r.val (bytes g.val) [] ⦄) ∧
  (∀ x r g e (b : Slice U8), Chains x r g e → mldsa.keccak.Xof.absorb x b ⦃ y => Chains y r g (e ++ bytes b.val) ⦄) ∧
  (∀ x r g e, Chains x r g e → let t := oracle "seed-engine/chain" (le 2 r ++ g ++ e)
    hash.close x ⦃ d coins => bytes d.val = read t 0 64 ∧ Gives coins t 64 ⦄) ∧
  ∀ a b : Slice U8, hash.same a b ⦃ r => (r = true ↔ a.val = b.val) ⦄

/-- end appends the digest of a string. whole returns on all bytes, and gives the length of the string on just such forms. -/
def EndsStrings : Prop := ∀ s, Label s →
  (Words64 → ∀ v : alloc.vec.Vec U8, v.val.length < 2 ^ 60 → hash.end (toStr s) v ⦃ r => bytes r.val = ended s (bytes v.val) ⦄) ∧
  ∀ b : Slice U8, hash.whole (toStr s) b ⦃ r => match r with
    | some n => n.val + 64 = b.val.length ∧ bytes b.val = ended s ((bytes b.val).take n.val)
    | none => ¬ ∃ x, bytes b.val = ended s x ⦄

end Refine.SeedEngine
