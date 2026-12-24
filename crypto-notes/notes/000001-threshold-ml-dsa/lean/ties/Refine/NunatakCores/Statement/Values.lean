import Refine.NunatakCores.Statement.Profile
import SeedEngine.Statement.Moduli
import Rust.NunatakCores.Funs.Key
import Rust.NunatakCores.Funs.Values
/-! # Numbers, their bits, and the places of a slot

The calls of values.rs, and the reader of the four bytes of a profile. A vector of bits has m planes of equal length. -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical

/-- All runs end at place n or before it. -/
def Within (runs : List (ℕ × ℕ)) (n : ℕ) : Prop := ∀ x ∈ runs, x.1 + x.2 ≤ n
/-- The values at the places of a slot, item by item, from items of n places each. -/
def gathered {T : Type} [Inhabited T] (all : List T) (n : ℕ) (places : List ℕ) : List T :=
  (List.range (all.length / n)).flatMap fun x => places.map fun l => all[x * n + l]!
/-- The values of a slot, written at their places. -/
def scattered {T : Type} [Inhabited T] (all : List T) (n : ℕ) (places : List ℕ) (part : List T) : List T :=
  all.mapIdx fun i y => if i / n < all.length / n ∧ i % n ∈ places then part[i / n * places.length + places.idxOf (i % n)]! else y
/-- Bit i of plane c, in planes of w words. -/
def plane (l : List U64) (w c i : ℕ) : Bool := bit l (64 * (c * w) + i)
/-- J, the nearest point to 16 D on the grid of q / 2^m, and the remainder rounded up. -/
def nearest (d m : ℕ) : ℕ := (2 ^ (m + 5) * d + q) / (2 * q)
def remainder (d m : ℕ) : ℤ := ⌈(16 * d - nearest d m * q / 2 ^ m : ℚ)⌉

/-- **The four bytes of a profile.** The reader returns on all bytes, and gives the one row that has them. -/
def ReadsProfile : Prop := Words64 → ∀ b : Slice U8, key.profile_of b ⦃ r => match r with
  | .Ok p => Row p ∧ profileBytes p = bytes b.val
  | .Err e => e = (if b.val.length = 4 then .Order else .Malformed) ∧ ¬ ∃ p, Row p ∧ profileBytes p = bytes b.val ⦄

/-- **Places.** Lists have fewer than 2^32 items. -/
def Places : Prop := Words64 → ∀ runs : alloc.vec.Vec (Usize × Usize), (spread (pairs runs)).length < 2 ^ 32 →
  values.count runs ⦃ r => r.val = (spread (pairs runs)).length ⦄ ∧
  ∀ (T : Type) [Inhabited T] (copy : core.marker.Copy T), (∀ x, copy.cloneInst.clone x = .ok x) →
    ∀ (all part : Slice T) (n : Usize), 0 < n.val → all.val.length < 2 ^ 32 → Within (pairs runs) n.val →
      values.gather copy all n runs ⦃ r => r.val = gathered all.val n.val (spread (pairs runs)) ⦄ ∧
      ((spread (pairs runs)).Nodup → all.val.length / n.val * (spread (pairs runs)).length ≤ part.val.length →
        values.scatter copy all n runs part ⦃ r => r.val = scattered all.val n.val (spread (pairs runs)) part.val ⦄)

/-- **Lanes.** part has m planes of a words and all has m planes of b words. The lanes that are written hold zeros. -/
def Lanes : Prop := Words64 → ∀ (runs : alloc.vec.Vec (Usize × Usize)) (part all : Slice U64) (i j m : Usize) (a b : ℕ),
  let places := spread (pairs runs)
  0 < m.val → part.val.length = m.val * a → all.val.length = m.val * b → m.val * a < 2 ^ 32 → m.val * b < 2 ^ 32 →
  i.val + places.length ≤ 64 * a → (∀ x ∈ pairs runs, j.val + x.1 + x.2 ≤ 64 * b) →
  ((∀ c < m.val, ∀ k < places.length, plane part.val a c (i.val + k) = false) →
    values.gather_bits part i all j m runs ⦃ r => r.val.length = part.val.length ∧ ∀ c < m.val, ∀ k < 64 * a, plane r.val a c k =
      if i.val ≤ k ∧ k < i.val + places.length then plane all.val b c (j.val + places[k - i.val]!) else plane part.val a c k ⦄) ∧
  (places.Nodup → (∀ c < m.val, ∀ l ∈ places, plane all.val b c (j.val + l) = false) →
    values.scatter_bits all j part i m runs ⦃ r => r.val.length = all.val.length ∧ ∀ c < m.val, ∀ k < 64 * b, plane r.val b c k =
      if j.val ≤ k ∧ k - j.val ∈ places then plane part.val a c (i.val + places.idxOf (k - j.val)) else plane all.val b c k ⦄)

/-- **Bits of numbers.** -/
def Bits : Prop := Words64 →
  (∀ (v : Slice U32) (count : Usize), v.val.length < 2 ^ 32 → count.val ≤ 32 → values.planes v count ⦃ r => r.val.length = count.val ∧
    ∀ x ∈ r.val.zipIdx, x.1.val.length = (v.val.length + 63) / 64 ∧ ∀ i, bit x.1.val i = ((nats v.val)[i]!).testBit x.2 ⦄) ∧
  (∀ (v : Slice U32) (b : Slice U64) (w : U32), v.val.length < 2 ^ 32 → v.val.length ≤ 64 * b.val.length → values.add_plane v b w
    ⦃ r => nats r.val = (nats v.val).mapIdx fun i x => (x + w.val * (bit b.val i).toNat) % 2 ^ 32 ⦄) ∧
  (∀ x : U32, x.val < q → values.preimage x ⦃ r => r.val = min (x.val + x.val / 1023) (2 ^ 23 - 1) ⦄) ∧
  (∀ (i : Usize) (h : i.val < 23), values.weight i ⦃ r => r.val = SeedEngine.gammaWeight ⟨i.val, h⟩ ⦄) ∧
  ∀ (d : U32) (m : Usize), m.val ≤ 16 → values.grid d m ⦃ j r => j.val = nearest d.val m.val ∧ r.val = remainder d.val m.val ⦄

end Refine.NunatakCores
