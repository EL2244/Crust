import Refine.SeedEngine.Statement.Honest
import Refine.SeedEngine.Statement.PartHash
import Refine.SeedEngine.Statement.Unseen
/-! # A party takes the parts of a reply

The paragraph on parts in section 1 of specs/moulin-on-coverings.md, call by call. Statement/PartsRead joins the calls for a round. No
claim here says in which states they are made, or needs that the place has no further mask and no reply that is read again. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- Place p is a kept place on bits in one of n parts, and its mask and wire, if it has both, have its count. -/
structure InParts (P : Plan) (p n : ℕ) : Prop where
  terms : Valid P.terms
  place : p < P.steps.val.length
  gate : (step P p).kind = .Kept ∧ (step P p).ring = .Bit ∧ 0 < (step P p).count.val ∧ (step P p).count.val < cap ∧
    (step P p).slot.val < P.terms.slots.val
  part : (step P p).unseen.val < 2 ^ P.terms.n.val ∧ (step P p).part.val < n
  wires : ∀ a ∈ (step P p).mask, ∀ o ∈ (step P p).out,
    IsWire P a.val .Bit (step P p).count.val ∧ IsWire P o.val .Bit (step P p).count.val
/-- The point of holder j of μ + e φ, where φ is 1 at the slot of the place and 0 on Z. -/
def veiled (P : Plan) (s : Step) (j : ℕ) (μ e : Vec) : Vec :=
  .k (List.zipWith (fun u b => u + phi (pointE (deg P)) (slotE P.terms s.slot.val) s.unseen.val j * b) μ.ks e.ks)
/-- The place on the bytes b: a refusal or the bytes that its part hashes, and the memory. The points of the mask are used up. A member of Z
keeps its point of the mask as that of the wire. A holder with no such point reads and hashes nothing, a case that specs/moulin-on-coverings.md does not have. -/
def partTaken (P : Plan) (s : Step) (j : ℕ) (b : Bytes) (m : Mem) : Except Abort Bytes × Mem := match s.mask, s.out with
  | some a, some o =>
    let μ := m.points a.val
    let used := update m.points a.val .none
    if s.unseen.val.testBit j ∨ ¬ μ.There then (.ok [], { m with points := update used o.val μ })
    else match decode .Bit s.count.val b with
      | some e => (.ok b, { m with points := update used o.val (veiled P s j μ e) })
      | none => (.error .Malformed, { m with points := used })
  | _, _ => (.error .Order, m)
/-- Sponge number i has taken the bytes E i. -/
def Hashing (l : List mldsa.keccak.Xof) (r : ℕ) (g : Bytes) (E : ℕ → Bytes) : Prop := ∀ i (h : i < l.length), InPart l[i] r g i (E i)

/-- **take_part** returns on all replies that are long enough. Only the store changes. -/
def TakesPart : Prop := Words64 → ∀ (r : run.Run) (p a : Usize) (reply : Slice U8) (parts : Slice mldsa.keccak.Xof) m n g E,
  let s := step r.plan p.val
  InParts r.plan p.val parts.val.length → IsSmall r.small (deg r.plan) → r.me.val < r.plan.terms.n.val → Stands r.plan r.store m →
  a.val + seenBytes s r.me.val ≤ reply.val.length → Hashing parts.val n g E →
  let y := partTaken r.plan s r.me.val (piece (bytes reply.val) a.val (seenBytes s r.me.val)) m
  run.parts.Run.take_part r p reply a parts ⦃ o r' a' parts' => r' = { r with store := r'.store } ∧ Stands r.plan r'.store y.2 ∧
    match y.1 with
    | .ok b => o = .Ok () ∧ a'.val = a.val + seenBytes s r.me.val ∧ parts'.val.length = parts.val.length ∧
        Hashing parts'.val n g (update E s.part.val (E s.part.val ++ b))
    | .error e => o = .Err e ⦄

/-- What holder j feeds to the chain for the parts with the sets Z: its own hash, or the first 64 bytes of rest if it lies in the set. -/
def closing (Z : List ℕ) (j r : ℕ) (g : Bytes) (E : ℕ → Bytes) (rest : Bytes) : Bytes :=
  (List.range Z.length).flatMap fun i => if Z[i]!.testBit j then rest.take 64 else partHash r g i (E i)
/-- **close_parts** returns if a member of a set has 64 bytes left. All rules hold in the build that is translated. -/
def ClosesParts : Prop := ∀ (r : run.Run) (Z : Slice U32) (parts : alloc.vec.Vec mldsa.keccak.Xof) (rest : Slice U8) c n g e E,
  r.me.val < 32 → parts.val.length = Z.val.length → Hashing parts.val n g E → Chains c n g e →
  ((∃ U ∈ Z.val, U.val.testBit r.me.val) → 64 ≤ rest.val.length) →
  run.parts.Run.close_parts r Z parts rest c ⦃ c' => Chains c' n g (e ++ closing (nats Z.val) r.me.val n g E (bytes rest.val)) ⦄

/-- **The chain reads all h_i,** if the holder saw the replies T i of the parts that it sees, and rest starts with the hash of each part
that it does not see. This serves a holder in at most one set. -/
def ReadsAll : Prop := ∀ (Z : List ℕ) j r g (E T : ℕ → Bytes) rest,
  (∀ i < Z.length, if Z[i]!.testBit j then rest.take 64 = partHash r g i (T i) else E i = T i) →
  closing Z j r g E rest = (List.range Z.length).flatMap fun i => partHash r g i (T i)

/-- **The wire shares mask plus reply** at the slot of the place, with the degree d of the mask, if Z has at most d members. -/
def PartShares : Prop := ∀ P p n, InParts P p n → let s := step P p
  ∀ S d (μ : ℕ → Vec) v e, (members s.unseen.val).card ≤ d → e.Fills (deg P) 1 .Bit s.count.val →
  Shares P .Bit s.count.val s.slot.val S d μ v →
  Shares P .Bit s.count.val s.slot.val S d (fun j => if s.unseen.val.testBit j then μ j else veiled P s j (μ j) e) (v.add e)

/-- **The rules on plans give InParts,** if Z is a set of holders. The place finds its own set among those of the round. -/
def PartsFit : Prop := ∀ P, Regular P → PartsOk P → ∀ p < P.steps.val.length, let s := step P p
  s.unseen.val ≠ 0 → s.unseen.val < 2 ^ P.terms.n.val →
  InParts P p (unseenSets P s.round.val).length ∧ (unseenSets P s.round.val)[s.part.val]! = s.unseen.val

/-- The premises of TakesPart on plan and store can be met, on a plan made by hand, at a holder with a point of the mask inside Z and at one outside. -/
def PartsMet : Prop := Words64 → ∀ inside : Bool, ∃ (r : run.Run) (m : Mem), let s := step r.plan 0
  InParts r.plan 0 1 ∧ IsSmall r.small (deg r.plan) ∧ r.me.val < r.plan.terms.n.val ∧ Stands r.plan r.store m ∧
  (members s.unseen.val).card = r.plan.terms.f.val ∧ s.unseen.val.testBit r.me.val = inside ∧ s.out.isSome ∧
  ∃ a ∈ s.mask, (m.points a.val).There

def TakesParts : Prop := PartHashes ∧ TakesPart ∧ ClosesParts ∧ ReadsAll ∧ PartShares ∧ PartsFit ∧ PartsMet

end Refine.SeedEngine.Batch
