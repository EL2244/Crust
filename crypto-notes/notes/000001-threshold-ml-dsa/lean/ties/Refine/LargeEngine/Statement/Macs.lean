import Refine.LargeEngine.Statement.Keys
import Rust.LargeEngineKeys.Funs.Macs
/-! # MACs, pads and the chain

Section 4 of specs/large-engine.md. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)

/-- The MAC for a use on the digest g, from rank a toward rank b. One of the two is the holder. -/
def macOn (k : Keys) (use : ℕ) (g : Bytes) (a b : ℕ) : Bytes :=
  short (pairAt k (a + b - k.me.val)) "large-engine/mac" (le 1 use ++ ends k.terms a b ++ g)
/-- The xor of strings of 32 bytes. -/
def xorAll (l : List Bytes) : Bytes := l.foldl xorBytes (zeros 32)
/-- The MACs toward all others, and the sum of those from all others. -/
def macsTo (k : Keys) (use : ℕ) (g : Bytes) : Bytes := (others k.terms.n.val k.me.val).flatMap (macOn k use g k.me.val)
def macsFrom (k : Keys) (use : ℕ) (g : Bytes) : Bytes := xorAll ((others k.terms.n.val k.me.val).map fun l => macOn k use g l k.me.val)
/-- The sum toward holder v of the MACs that stand in the messages from byte a on. -/
def sumToward (m : List Bytes) (a v : ℕ) : Bytes := xorAll ((others m.length v).map fun j => part j (fun _ => 32) ((m.getD j []).drop a) v)
/-- The sums toward all holders, from messages that start with MACs. -/
def macSums (m : List Bytes) : Except Abort (List Bytes) :=
  if ∀ x ∈ m, 32 * (m.length - 1) ≤ x.length then .ok ((List.range m.length).map (sumToward m 0)) else .error .Malformed
/-- The streams of the pads of round r. -/
def padsOf (k : Keys) (r : ℕ) (g : Bytes) : List Source := (List.range k.terms.n.val).map fun l =>
  (prf (pairAt k l) "large-engine/pad" (le 2 r ++ g ++ both k.terms k.me.val l), 0)
def AreFrom (st : List mldsa.keccak.Stream) (s : List Source) : Prop := List.Forall₂ From st s
/-- Each stream but the own one gives one plane for all values, which the lower end adds and the higher one subtracts. -/
def underPads (ρ : Ring) (me : ℕ) (s : List Source) (x : Grid) : Option (Grid × List Source) :=
  (s.zipIdx.mapM fun y => if y.2 = me then some ([], y.1) else drawPlane ρ (bitsOf ρ) (x.planes * x.count) y.1).map fun d =>
    ({ x with val := fun c i => x.val c i + (d.zipIdx.map fun y => (if me < y.2 then 1 else -1) * (y.1.1.getD (c * x.count + i) 0 : ℤ)).sum },
      d.map (·.2))
def chained (r : ℕ) (g shown : Bytes) : Bytes := digest "large-engine/chain" (le 2 r ++ g ++ shown)
def listName (which : ℕ) (g : Bytes) : Bytes := digest "large-engine/list-name" (le 1 which ++ g)
/-- A few vectors of bounded size. -/
def Light (v : List Vector) : Prop := v.length ≤ 64 ∧ ∀ x ∈ v, x.grid.count < 2 ^ 40 ∧ x.grid.planes * x.grid.count < 2 ^ 46

/-- **MACs.** holds returns on all strings, and sums on all messages. -/
def OnMacs : Prop := Words64 → macs.JOIN.val = 0 ∧ macs.FIRST.val = 1 ∧ macs.SECOND.val = 2 ∧
  (∀ k (use : U8) (g : Digest) (w : U64), Fit k →
    (∀ out : alloc.vec.Vec U8, out.val.length < 2 ^ 60 →
      macs.put_macs k use g out w ⦃ r => bytes r.val = bytes out.val ++ macsTo k use.val (bytes g.val) ⦄) ∧
    ∀ sum : Slice U8, macs.holds k use g sum w ⦃ r => (r = true ↔ bytes sum.val = macsFrom k use.val (bytes g.val)) ⦄) ∧
  (∀ m : Slice (alloc.vec.Vec U8), m.val.length < 2 ^ 32 → macs.sums m ⦃ r => Matches (fun a b => owned a.val = b) r (macSums (owned m.val)) ⦄) ∧
  (∀ (r : Usize) (g : Digest) (b : Slice U8), macs.chain r g b ⦃ d => bytes d.val = chained r.val (bytes g.val) (bytes b.val) ⦄) ∧
  ∀ (which : U8) (g : Digest), macs.list_name which g ⦃ d => bytes d.val = listName which.val (bytes g.val) ⦄

/-- **Pads and texts of vectors.** -/
def OnPads : Prop :=
  (Words64 → ∀ k (r : Usize) (g : Digest), Fit k → macs.pads k r g ⦃ st => AreFrom st.val (padsOf k r.val (bytes g.val)) ⦄) ∧
  (Each fun B ρ => ∀ (me : Usize) (st : Slice _) s x g y, AreFrom st.val s → Holds ρ x g → g.planes * g.count < 2 ^ 44 →
    underPads ρ me.val s g = some y → macs.add_pads B me st x ⦃ st' x' => AreFrom st'.val y.2 ∧ Holds ρ x' y.1 ⦄) ∧
  (Words64 → ∀ t l (x : Slice base.Data) v, Wrote t l → l.length < 2 ^ 59 → AreData x.val v → Light v →
    macs.put t x ⦃ r => Wrote r (l ++ v.flatMap Vector.text) ⦄)

end Refine.LargeEngine
