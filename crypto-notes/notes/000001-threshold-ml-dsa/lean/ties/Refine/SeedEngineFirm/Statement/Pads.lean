import Refine.SeedEngine.Statement.Keyed
import Refine.SeedEngine.Statement.ShortRing
import Rust.SeedEngineFirm.Funs
/-! # Pads and covers under keys of sets

The paragraph on pads and covers in section 2 of specs/exact-robust.md, with units of 16 bits for values modulo 2^n. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine Classical
open Common (Bytes)
open Refine.Mldsa (read)

/-- Keys with one seed for each set of f holders without this one. -/
def Seeded (k : keys.Keys) : Prop := Keyed k ∧ nats k.sets.val = sets k.terms.n.val k.terms.f.val (2 ^ k.me.val)
/-- The number of a class. -/
def classNo : firm.pads.Class → ℕ
  | .Bits => 0 | .Long => 1 | .Short => 2 | .Wide => 3 | .Large => 4
/-- The input x for round r after the digest g, a class and the set B. -/
def padInput (setup : Bytes) (r : ℕ) (g : Bytes) (c : firm.pads.Class) (B : ℕ) : Bytes :=
  digest "seed-engine/firm-pad-name" (setup ++ le 2 r ++ g) ++ le 4 B ++ le 1 (classNo c)
/-- The stream of a key for n = 0, and the spares of value n - 1 else. -/
def padTape (key x : Bytes) (n : ℕ) : Tape := prf key "seed-engine/firm-pad" (x ++ le 8 n)
/-- The first good one of 32 strings that takes the place of value i, or 0. -/
def padSpare (key x : Bytes) (short : Bool) (i : ℕ) : ℕ := (firstGood short (read (padTape key x (i + 1)) 0 128)).getD 0
/-- Value i of a stream: a byte, a residue modulo q or p, or a unit of 16 bits. -/
def padValue (key x : Bytes) (c : firm.pads.Class) (i : ℕ) : ℕ :=
  let t := padTape key x 0
  match c with
  | .Bits => (t i).val
  | .Short => if ten t i < 1021 then ten t i else padSpare key x true i
  | .Wide => number (read t (2 * i) 2)
  | _ => if triple t (3 * i) < q then triple t (3 * i) else padSpare key x false i
/-- The first count values under a label, for each key with its set. -/
def padRows (L : firm.pads.Label) (keys : List (Array U8 32#usize)) (sets : List U32) (count : ℕ) : List (List ℕ) :=
  List.zipWith (fun k B => (List.range count).map
    (padValue (bytes k.val) (padInput (bytes L.setup.val) L.round.val (bytes L.view.val) L.«class» B) L.«class»)) keys (nats sets)

/-- **streams gives these values,** as bytes for bits and as words else. No pad has the class of the large prime. -/
def PadStreams : Prop := Words64 → ∀ (L : firm.pads.Label) (keys : Slice (Array U8 32#usize)) (sets : Slice U32) (count : Usize),
  L.«class» ≠ .Large → keys.val.length ≤ sets.val.length → keys.val.length < 2 ^ 32 → count.val < 2 ^ 40 →
  firm.pads.streams L keys sets count ⦃ b v =>
    if L.«class» = .Bits then b.val.map (nats ·.val) = padRows L keys.val sets.val count.val ∧ v.val = []
    else b.val = [] ∧ v.val.map (nats ·.val) = padRows L keys.val sets.val count.val ⦄

/-- A value of n bits takes ⌈n / 16⌉ units. Above 16 bits value i joins two units, side by side or gap units apart. -/
def PadUnits : Prop := (∀ n : Usize, firm.pads.units n ⦃ r => r.val = (n.val + 15) / 16 ⦄) ∧
  ∀ (s : Slice U32) (n i gap : Usize), let low := if gap.val = 0 then 2 * i.val else i.val; let high := low + max gap.val 1
    (∀ x ∈ s.val, x.val < 2 ^ 16) → high ≤ Usize.max → (if 16 < n.val then high else i.val) < s.val.length →
    firm.pads.value s n i gap ⦃ r => r.val = if 16 < n.val then (nats s.val)[low]! + 2 ^ 16 * (nats s.val)[high]! else (nats s.val)[i.val]! ⦄

end Refine.SeedEngineFirm
