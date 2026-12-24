import Refine.Frazil.Statement.Draw
import Refine.SeedEngine.Statement.Parts
import Rust.FrazilRun.Funs.Fixed
/-! # Masks for fixed signers

Section 3 of specs/moulin-on-coverings.md: the masks of a move of the key to a set of signers, and the masks of the verdict bits of a
batch. The claims hold on any seeded keys, and they do not say which keys a caller hands in. The strings of eight bytes follow those of
four bytes. -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open Common (Bytes)
open Refine.Mldsa (read)
open Refine.SeedEngine.Large (P)
open Refine.SeedEngine.Batch (bitK lanesOf)

/-- The streams of a move of the key in the batch rid. -/
def ofKeyMove (aes : Cipher) (k : seed_engine.keys.Keys) (rid : Bytes) : Source := ⟨aes, k, digest "frazil/key-move" rid⟩

namespace Source
variable (σ : Source)
/-- The mask of place i of s₁: its wide form at 0, and its signers' form at the point -s of a lane. -/
def keyMask (s i : ℕ) : Fq := if s = 0 then σ.overQ 0 (σ.residue · i) else σ.signersQ s (σ.residue · i)
/-- The mask of g₀ Γ: 128 wide forms, and then 128 signers' forms. Two rounds ask for none. -/
def gammaMask (i : ℕ) : ZMod P :=
  if i < 128 then σ.overM P 0 (σ.value P · (1280 + 2 * i)) else σ.signersM P 0 (σ.value P · (1280 + 2 * (i - 128)))
/-- Bit j of block 320 of kit y, and both forms of this mask in the slot of the kit. -/
def verdictPiece (y j a : ℕ) : K := bitK ((number (read (σ.tape a) (16 * verdictsAt y) 16)).testBit j)
def verdictWide (y j : ℕ) : K := σ.form (pointE σ.deg) (slotE σ.keys.terms (y % σ.keys.terms.slots.val)) 0 (σ.verdictPiece y j)
def verdictSigned (y j : ℕ) : K := σ.signersForm (pointE σ.deg) (slotE σ.keys.terms (y % σ.keys.terms.slots.val)) 0 (σ.verdictPiece y j)
end Source

/-- The point in E that bit j of m planes gives. -/
def planePoint (m : ℕ) (v : Array U128 8#usize) (j : ℕ) : K := ∑ c ∈ Finset.range m, bitK ((v.val[c]!).val.testBit j) * zeta m ^ c
/-- The first m planes hold the points x, and the others are zero. -/
def HoldsBits (m : ℕ) (v : Array U128 8#usize) (x : ℕ → K) : Prop := (∀ c, m ≤ c → (v.val[c]!).val = 0) ∧ ∀ j < 128, planePoint m v j = x j

/-- **The masks of a move,** for up to 31 lanes. -/
def MoveMasks : Prop := ∀ (X : Ext) aes, Real X aes → ∀ k p (rid : Digest) (lanes gamma : Usize), Seeded k → lanes.val < 32 → gamma.val ≤ 128 →
  let σ := ofKeyMove aes k (bytes rid.val)
  fixed.draw p k rid (lanes, gamma) ⦃ x =>
    nats x.long.val.val = residues ((1 + lanes.val) * 1280) (fun n => σ.keyMask (n / 1280) (n % 1280)) ∧
    nats x.large.val.val = residues ((if Three p then 128 else 0) + gamma.val) σ.gammaMask ⦄

/-- **Points less masks, and replies plus masks,** modulo q. put_lanes writes one reply into each lane, from one place on. -/
def MoveSums : Prop := ∀ (X : Ext) (x : Slice U32) (masks : Slice U64), Red x.val → (∀ m ∈ masks.val, m.val < q) →
  (x.val.length ≤ masks.val.length →
    fixed.less x masks ⦃ r => nats r.val = residues x.val.length fun i => ((nats x.val)[i]! - (nats masks.val)[i]! : Fq) ⦄ ∧
    ∀ out : Slice U32, x.val.length ≤ out.val.length → fixed.put_sums out x masks ⦃ r => nats r.val =
      residues x.val.length (fun i => ((nats masks.val)[i]! + (nats x.val)[i]! : Fq)) ++ (nats out.val).drop x.val.length ⦄) ∧
  ∀ (lanes : Slice (alloc.vec.Vec U32)) («from» : Usize), lanes.val.length < 32 → «from».val + x.val.length ≤ 1280 →
    (∀ v ∈ lanes.val, v.val.length = 1280) → masks.val.length = (1 + lanes.val.length) * 1280 →
    fixed.put_lanes lanes «from» x masks ⦃ r => r.val.map (nats ·.val) = lanes.val.mapIdx fun s v => (nats v.val).take «from».val ++
      residues x.val.length (fun i => ((nats masks.val)[1280 * (s + 1) + «from».val + i]! + (nats x.val)[i]! : Fq)) ++
      (nats v.val).drop («from».val + x.val.length) ⦄

/-- **The masks of the verdict bits,** for up to 512 kits. point reads one point, and planes lays the wide forms of the kits of a slot
out as the engine takes given bits, which clears the fill bits. -/
def VerdictMasks : Prop := ∀ (X : Ext) aes, Real X aes → ∀ p, Tabled p →
  (∀ k (rid : Digest) (count : Usize), Seeded k → Serves k.terms p → count.val ≤ 512 → let σ := ofBatch aes k (bytes rid.val)
    fixed.verdict_masks p k rid count ⦃ r => r.val.val.length = count.val ∧ ∀ y (h : y < r.val.val.length),
      HoldsBits (deg p) (r.val.val[y]).val[0]! (σ.verdictWide y) ∧ HoldsBits (deg p) (r.val.val[y]).val[1]! (σ.verdictSigned y) ⦄) ∧
  ∀ j : Usize, j.val < 128 → (∀ v x, HoldsBits (deg p) v x → fixed.point v j ⦃ r => IsE (deg p) r (x j.val) ⦄) ∧
    ∀ (masks : Slice (Array (Array U128 8#usize) 2#usize)) (slot count : Usize), count.val ≤ 512 → slot.val < p.slots.val →
      (∀ i < count.val, p.slots.val * i + slot.val < masks.val.length) →
      fixed.planes p masks (slot, count) j ⦃ r => r.val.length = deg p * ((count.val + 63) / 64) ∧
        lanesOf (deg p) (deg p) count.val r.val = (List.range count.val).map fun i =>
          planePoint (deg p) (masks.val[p.slots.val * i + slot.val]!).val[0]! j.val ⦄

end Refine.Frazil
