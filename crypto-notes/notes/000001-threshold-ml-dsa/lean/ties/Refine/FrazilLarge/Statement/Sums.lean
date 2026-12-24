import Refine.FrazilLarge.Statement.List
import Fips204.Statement.Derived
import Rust.FrazilLarge.Funs.CoordinatorSums
/-! # Entries, and what the answers of a step add up to

The last paragraph of section 5 and sections 6 and 7 of specs/frazil-large.md. Here p holds all holders, on the slots of a batch. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open Common (Bytes Vec)
open Refine.Frazil (Ident nameBytes)

/-- An entry: its kind, the short name and the rest. -/
def entry (kind : ℕ) (x : Ident) (rest : Bytes) : Bytes := le 1 kind ++ nameBytes 8 x ++ rest
/-- The sum of the len bytes of all messages from place i on. -/
def xorAt (m : List Bytes) (i len : ℕ) : Bytes := (m.map fun x => (x.drop i).take len).foldl xorBytes (zeros len)
/-- The residue at x of the polynomial through bundle b of the first f' + 1 signers. -/
def valueAt (p : Profile) (S : List ℕ) (Z : List (List ℕ)) (b : ℕ) (x : Pt .Q) : ℤ :=
  let k := deg p.terms + 1
  coord .Q (through ((S.take k).map (pointAt p.terms .Q)) ((Z.take k).map fun z => (z.getD b 0 : ℕ)) x) 0
/-- e plus the values in the slots, if the points of the first f' + 1 signers are residues and the sum lies under 2^21. -/
def response (p : Profile) (S : List ℕ) (points : List Bytes) (e : List ℕ) : Option (Vec 5 Fq) := do
  let Z ← (points.take (deg p.terms + 1)).mapM (unpackQ (bundles p))
  let z : Vec 5 Fq := fun i => (e.getD i 0 : ℕ) + valueAt p S Z (i / turnsOf p) (slotAt .Q (i % turnsOf p))
  if Common.size (Common.centred z) < 2 ^ 21 then some z else none
/-- The points of all signers are residues on polynomials of degree f'. -/
def OnDegree (p : Profile) (S : List ℕ) (points : List Bytes) : Prop := ∃ Z ∈ (points.take p.t.val).mapM (unpackQ (bundles p)),
  ∀ j < p.t.val, deg p.terms < j → ∀ b < bundles p, valueAt p S Z b (pointAt p.terms .Q S[j]!) = (Z[j]!.getD b 0 : ℕ)
/-- The value in slot 0 of the polynomial through the points of the first f + 1 signers, and its values there and at the first f. -/
def inSlot (p : Profile) (S : List ℕ) (x : List (Pt .Wide)) : Pt .Wide :=
  through ((S.take (p.terms.f.val + 1)).map (pointAt p.terms .Wide)) x (slotAt .Wide 0)
def polynomialBytes (p : Profile) (S : List ℕ) (x : List (Pt .Wide)) : Bytes := (inSlot p S x :: x.take p.terms.f.val).flatMap pointBytes

abbrev Messages := Slice (alloc.vec.Vec U8)
/-- **Entries and sums.** entry takes under 2^59 bytes, xor takes messages that hold the bytes that it reads, and response and fit take enough messages, each with any bytes. -/
def Entries : Prop := Words64 →
  (∀ (kind : U8) x (rest : Slice (Slice U8)), (joined rest).length < 2 ^ 59 →
    coordinator.sums.entry kind x rest ⦃ r => bytes r.val = entry kind.val (ident x) (joined rest) ⦄) ∧
  (∀ (m : Messages) (i len : Usize), (∀ x ∈ m.val, i.val + len.val ≤ x.val.length) →
    coordinator.sums.xor m i len ⦃ r => bytes r.val = xorAt (owned m.val) i.val len.val ⦄) ∧
  ∀ k, Listed k → k.few = false → ∀ S : Slice Usize, Rising k.terms.n.val (nats S.val) → S.val.length = k.t.val →
    (∀ x : Slice Element, k.terms.f.val < x.val.length →
      coordinator.sums.number k S x ⦃ r => r.val = traceOf (inSlot k (nats S.val) (x.val.map pointIn)) ⦄ ∧
      coordinator.sums.polynomial k S x ⦃ r => bytes r.val = polynomialBytes k (nats S.val) (x.val.map pointIn) ⦄) ∧
    ∀ slots, 1 ≤ slots → slots ≤ k.terms.slots.val → ∀ points : Messages, let p := onSlots k slots
      (∀ e : Slice U32, deg p.terms < points.val.length → Sized 1280 q e.val → coordinator.sums.response p S points e ⦃ r =>
        Option.Rel (fun v z => Below q v.val z) r (response p (nats S.val) (owned points.val) (nats e.val)) ⦄) ∧
      (k.t.val ≤ points.val.length → coordinator.sums.fit p S points ⦃ r => (r = true ↔ OnDegree p (nats S.val) (owned points.val)) ⦄)

end Refine.FrazilLarge
