import Refine.SeedEngineFirm.Statement.Spot
/-! # The dispute on a sketch

The two ends of a pair have signed different values on one digest, so the key of the pair opens (specs/frazil-robust.md). -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical Finset
open seed_engine.firm.spot (Signed)
open Common (Bytes)

/-- Both ends of the pair, rising, have signed different values. -/
def Disputed (b : Board) (pair : ℕ) (on : Bytes) (claims : List Entry) : Prop := claims.length = 2 ∧ listed pair = claims.map (·.by') ∧
  claims[0]!.values ≠ claims[1]!.values ∧ ∀ e ∈ claims, Signs b .Sketch e.by' on e.values e.sig
/-- The point of the mask after the 32 bytes of the point of the key. -/
def maskIn (ring : Ring) (answer : Bytes) : Option Vec := if 32 ≤ answer.length then decode ring 1 (answer.drop 32) else none
/-- What the answers of the holders H open: the holders that are off, the key and the mask in slot 0. -/
def openedBy (t : keys.Terms) (ring : Ring) (H : ℕ) (answers : List Bytes) : Option (ℕ × Bytes × Vec) :=
  let good := ((listed H).zip answers).filter fun a => (maskIn ring a.2).isSome
  let G := (good.map (2 ^ ·.1)).sum
  let y (l : ℕ) := (maskIn ring answers[(listed H).idxOf l]!).getD .none
  if answers.length = (members H).card ∧ CheckRing ring then do
    let o ← openedKey t G (good.map (·.2.take 32))
    let S ← agreed t ring 1 G y
    pure (H - (o.1 &&& S), o.2, through t ring 1 S y (slotAt t 0))
  else none
def IsOpened (t : keys.Terms) (ring : Ring) (o : firm.sketch.Opened) (y : ℕ × Bytes × Vec) : Prop :=
  o.off.val = y.1 ∧ bytes o.key.val = y.2.1 ∧ IsVec (degreeOf t) 1 ring 1 o.mask y.2.2
/-- The signers are holders, and rise. -/
def Rising (t : keys.Terms) (l : List Entry) : Prop := (l.map (·.by')).Pairwise (· < ·) ∧ ∀ e ∈ l, e.by' < t.n.val
/-- What a judge reads from a certificate: the pair, the digest, the signed sketch and what the points open. -/
def sketchJudged (t : keys.Terms) (b : Board) (ring : Ring) (x : Bytes) : Except Abort (ℕ × Bytes × Entry × ℕ × Bytes × Vec) := do
  let len := ringBytes ring 1; let end' := 70 + len + 4627
  let pair := number ((x.drop 1).take 4); let on := (x.drop 5).take 64
  let e : Entry := ⟨(x.getD 69 0).val, (x.drop 70).take len, (x.drop (70 + len)).take 4627⟩
  let list ← orElse .Malformed ((entriesOf (32 + len) (x.drop end')).filter fun l => end' ≤ x.length ∧ x.getD 0 0 = 2 ∧ Rising t l)
  let o ← orElse .Test (openedBy t ring (signerSet list) (list.map (·.values)))
  if (members pair).card = 2 ∧ e.by' < t.n.val ∧ pair.testBit e.by' ∧ Signs b .Sketch e.by' on e.values e.sig ∧
    ∀ p ∈ list, Signs b .Point p.by' on p.values p.sig then pure (pair, on, e, o) else throw .Test

/-- **A holder gives its point of the key of a pair on two signed sketches alone.** No signature covers the pair, so the caller forms a
digest that binds it. -/
def ShowsKey : Prop := Words64 → ∀ r b (pair : U32) (on : Array U8 64#usize) (claims : Slice Signed), IsRoster r b → Brief claims.val →
  let D := Disputed b pair.val (bytes on.val) (claims.val.map entryIn)
  firm.sketch.disputed r pair on claims ⦃ x => (x = true ↔ D) ⦄ ∧ ∀ k, Seeded k → firm.sketch.point k r pair on claims ⦃ x =>
    Matches (fun a y => bytes a.val = y) x (if pair.val < 2 ^ k.terms.n.val ∧ D then .ok (kBytes (keyPoint k b.kid pair.val)) else .error .Test) ⦄

/-- **Points open key and mask,** among 3f + 1 holders, and a judge returns on all bytes. The ring over P is not served. -/
def Sketches : Prop := Words64 → ∀ t ring, Valid t → t.n.val ≤ 3 * t.f.val + 1 → RingOk ring → ring ≠ .Six →
  (∀ (H : U32) (answers : Slice (alloc.vec.Vec U8)), H.val < 2 ^ t.n.val → firm.sketch.open t ring H answers ⦃ r =>
    Option.Rel (IsOpened t ring) r (openedBy t ring H.val (answers.val.map (bytes ·.val))) ⦄) ∧
  (∀ (pair : U32) (on : Array U8 64#usize) c (points : Slice Signed), Brief (c :: points.val) → firm.sketch.certificate pair on c points ⦃ r =>
    bytes r.val = le 1 2 ++ le 4 pair.val ++ bytes on.val ++ (entryIn c).bytes ++ points.val.flatMap (entryIn · |>.bytes) ⦄) ∧
  ∀ r b (x : Slice U8), IsRoster r b → firm.sketch.judge t r ring x ⦃ z => Matches (fun a y => a.1.val = y.1 ∧ bytes a.2.1.val = y.2.1 ∧
    entryIn a.2.2.1 = y.2.2.1 ∧ IsOpened t ring a.2.2.2 y.2.2.2) z (sketchJudged t b ring (bytes x.val)) ⦄

end Refine.SeedEngineFirm
