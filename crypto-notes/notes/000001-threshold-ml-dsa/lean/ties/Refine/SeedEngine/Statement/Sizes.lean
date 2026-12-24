import Refine.SeedEngine.Statement.Plan
import Refine.SeedEngine.Statement.Tags
/-! # Sizes of messages, the lists of a plan, and the reader of public vectors -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

instance : Inhabited store.Data := ⟨.None⟩
/-- The check rings that have a tested wire. -/
def checkRings (P : Plan) : List Ring := P.folds.val.map (·.ring)
/-- The sides of a vector of ties, and the count of its ties. -/
def sides (P : Plan) (t : ℕ) : List ℕ := nats (P.ties.val[t]!).val
def tied (P : Plan) (t : ℕ) : ℕ := ((sides P t).map fun w => (node P w).count.val).sum
/-- For the modulus m, 0 for q and 1 for p: its value, the ring of its residues and the check ring that tests its ties. -/
def modValue (m : ℕ) : ℕ := if m = 0 then q else 1021
def tieRing (m : ℕ) : Ring := if m = 0 then .Residue else .Short
def gapRing (m : ℕ) : Ring := if m = 0 then .F else .P26
/-- The modulus of a vector of ties. -/
def modOf (P : Plan) (t : ℕ) : ℕ := if ∃ w ∈ (sides P t).head?, (node P w).ring = .Short then 1 else 0
/-- The sides of a vector of ties are wires of residues of its modulus. -/
def TiesOk (P : Plan) : Prop :=
  ∀ t < P.ties.val.length, tied P t < cap ∧ ∀ w ∈ sides P t, w < P.nodes.val.length ∧ (node P w).ring = tieRing (modOf P t)
/-- This check ring tests the gap of the vector of ties t. -/
def GapIn (P : Plan) (ring : Ring) (t : ℕ) : Prop := t < P.ties.val.length ∧ gapRing (modOf P t) = ring
/-- The set U belongs to a family. -/
def InFamily : Family → ℕ → Prop
  | .All, _ => True
  | .Known owner within, U => ¬ U.testBit owner.val ∧ U &&& within.val = within.val
  | .One u, U => U = u.val
/-- The bytes of a unit, and the blocks of 16 bytes that len units fill. Four bytes hold three strings of ten bits. -/
def unitBytes : program.Unit → ℕ
  | .Word | .Prime | .Down | .Large => 8
  | .Number b => b.val
  | _ => 4
def blocksOf (u : program.Unit) (len : ℕ) : ℕ := (unitBytes u * (if u = .Short then (len + 2) / 3 else len) + 15) / 16
/-- The bytes of one element of each ring. -/
def eachBytes (rings : List Ring) : ℕ := (rings.map (ringBytes · 1)).sum
deriving instance Inhabited for runs.Checked
def checkOf (P : Plan) (c : ℕ) : runs.Checked := P.checks.val[c]!
/-- The rings of the check of a batch, or of all checks of a run. -/
def allFolds (P : Plan) : List Folds := P.folds.val ++ P.checks.val.flatMap (·.folds.val)
/-- The check of a run whose Verdict is sent in round r, its rings, and the bytes of one element of each. -/
def verdictIn (P : Plan) (r : ℕ) : Option ℕ := ((List.range P.checks.val.length).filter fun c => (checkOf P c).verdict.val = r).getLast?
def ringsIn (P : Plan) (r : ℕ) : List Ring := (verdictIn P r).elim [] fun c => (checkOf P c).folds.val.map (·.ring)
def tailBytes (P : Plan) (r : ℕ) : ℕ := eachBytes (ringsIn P r)
/-- The bytes of the message of party j in round r before its tags. In a run they end with a Verdict toward each other party if round r has one. -/
def sentIn (P : Plan) (r j : ℕ) : ℕ := sentBy P r j (places P r) +
  if (preparers P).testBit j then ((members (preparers P)).card - 1) * tailBytes P r else 0

/-! ## Seals (section 12) -/
/-- The senders of the place send lists. -/
def SendsLists (s : Step) : Prop := (∃ j, s.kind = .Input j) ∨ (∃ j, s.kind = .Note j) ∨ ∃ c, s.kind = .Cut c
/-- The round before r has a Verdict and no kept place. -/
def AfterVerdict (P : Plan) (r : ℕ) : Prop := 1 < r ∧ (verdictIn P (r - 1)).isSome ∧ ∀ p ∈ places P (r - 1), (step P p).kind ≠ .Kept
/-- Place p is sealed, by the word of the program or by the rule. -/
def Sealed (P : Plan) (p : ℕ) : Prop := ∃ S ∈ P.seals, let s := step P p
  p ∈ nats S.forced.val ∨ ¬ ((¬ SendsLists s ∧ s.packed = none ∧ guards P &&& s.senders.val = guards P) ∨
    if P.run then s.kind = .Open ∧ AfterVerdict P s.round.val else S.lean ∧ s.packed.isSome ∨ s.round.val = 1)
def sendersAt (P : Plan) (l : List ℕ) : ℕ := l.foldl (fun U p => U ||| (step P p).senders.val) 0
/-- The parties that seal their message of round r, and those of them whose message holds a list. -/
def sealers (P : Plan) (r : ℕ) : ℕ := sendersAt P ((places P r).filter (Sealed P))
def listers (P : Plan) (r : ℕ) : ℕ := sealers P r &&& sendersAt P ((places P r).filter fun p => SendsLists (step P p))
/-- The bytes of tags that end the message of j, and of the sum of tags that ends the reply to v. -/
def tagBytes (P : Plan) (r j : ℕ) : ℕ := if (guards P).testBit j then 32 * (besides (sealers P r) j).length else 0
def sumBytes (P : Plan) (r v : ℕ) : ℕ := if (listers P r).testBit v then 32 else 0
/-- Guards meet sealed keys, with no covering and no part of a reply, or there are no guards and no seal. A lean batch holds no value modulo 2^n or a prime
of 49 bits, and a program of sources alone with no guards passes on all keys. The test reads neither the number of guards nor folds on slots. -/
def GuardedAs (P : Plan) (k : keys.Keys) : Prop := match P.seals with
  | none => k.«seal» = none ∨ P.steps.val = [] ∧ P.lines.val = [] ∧ P.run = false
  | some S => k.«seal».isSome ∧ P.covered = false ∧ (∀ s ∈ P.steps.val, s.unseen.val = 0) ∧
      (S.lean → ∀ n ∈ P.nodes.val, PlainRing n.ring ∨ ShortRing n.ring)

/-- The sizes and lists that a plain plan gives. -/
def Sizes : Prop := Words64 → ∀ P, Plain P →
  Plan.targets P ⦃ x => nats x.val = allTargets P ⦄ ∧ Plan.rings P ⦃ x => x.val = checkRings P ⦄ ∧
  Plan.verdict_bytes P ⦃ x => x.val = eachBytes (checkRings P) ⦄ ∧ (∀ n, Plan.held P n ⦃ x => x.val = held P n.val ⦄) ∧
  (∀ p < P.steps.val.length, Step.size (step P p) ⦃ x => x.val = size (step P p) ⦄ ∧ Step.sent (step P p) ⦃ x => x.val = sent (step P p) ⦄ ∧
    ∀ v : Usize, v.val < 32 → Step.replied (step P p) v ⦃ x => x.val = replied (step P p) v.val ⦄) ∧
  ∀ r : Usize, 1 ≤ r.val → r.val ≤ rounds P →
    (∀ ring, Plan.bundle P r ring ⦃ x => x.val = bundle P r.val ring ⦄) ∧ Plan.bundled P r ⦃ x => x.val = bundled P r.val ⦄ ∧
    (Plan.ring_bundles P r ⦃ x => x.val.map (fun b => (b.1.val, b.2.val)) = ringBundles P r.val ⦄ ∧
      Plan.ring_bundled P r ⦃ x => x.val = ringBundled P (ringBundles P r.val) ⦄) ∧ runs.Plan.verdict_in P r ⦃ x => x.map (·.val) = verdictIn P r.val ⦄ ∧ ∀ j : Usize, j.val < 32 →
      Plan.sent P r j ⦃ x => x.val = sentIn P r.val j.val + tagBytes P r.val j.val ⦄ ∧
        Plan.replied P r j ⦃ x => x.val = repliedTo P r.val j.val + tailBytes P r.val + sumBytes P r.val j.val ⦄

/-- The guards, and the parties that seal. -/
def SealSizes : Prop := ∀ P, sealed.Plan.guards P ⦃ U => U.val = guards P ⦄ ∧ (∀ k, sealed.Plan.guarded_as P k ⦃ b => (b = true ↔ GuardedAs P k) ⦄) ∧
  (Regular P → ∀ r : Usize, 1 ≤ r.val → r.val ≤ rounds P →
    sealed.Plan.sealers P r ⦃ a b => a.val = sealers P r.val ∧ b.val = listers P r.val ⦄ ∧ ∀ j : Usize, j.val < 32 →
      sealed.Plan.tags_sent P r j ⦃ x => x.val = tagBytes P r.val j.val ⦄ ∧ sealed.Plan.sum_replied P r j ⦃ x => x.val = sumBytes P r.val j.val ⦄)

/-- The counts of ties, their moduli, and the check rings that test them. -/
def Ties : Prop := Words64 → ∀ P, TiesOk P →
  (∀ t : Usize, t.val < P.ties.val.length → Plan.tied P t ⦃ x => x.val = tied P t.val ⦄ ∧ Plan.modulus P t ⦃ x => x.val = modOf P t.val ⦄) ∧
  ∀ ring, Plan.linked P ring ⦃ a b => (a = true ↔ ∃ t, GapIn P ring t) ∧
    (b = true ↔ ∃ t, GapIn P ring t ∧ ∃ w ∈ sides P t, 0 < (node P w).slot.val) ⦄

/-- Families and blocks. -/
def Draws : Prop := Words64 →
  (∀ (f : Family) (U : U32), (∀ o w, f = .Known o w → o.val < 32) → Family.holds f U ⦃ x => (x = true ↔ InFamily f U.val) ⦄) ∧
  ∀ (u : program.Unit) (len : Usize), unitBytes u ≤ 8 → len.val < 2 ^ 60 → program.Unit.blocks u len ⦃ x => x.val = blocksOf u len.val ⦄

/-- The reader of public vectors returns on all bytes, for counts under 2^48 and points of degree 2, 4 or 8. -/
def Decodes : Prop := Words64 → ∀ m ring (count : Usize) (b : Slice U8), Degree m → RingOk ring → count.val < 2 ^ 48 →
  store.Data.decode ring count b ⦃ r => Matches (IsVec m 1 ring count.val) r (orElse .Malformed (decode ring count.val (bytes b.val))) ⦄

/-- The readings of vectors lose nothing: words and vectors of one width fix each other, and so do public vectors and their bytes. -/
def Exact : Prop := ∀ m ring count, Degree m →
  (∀ planes ≤ m, ∀ d d' v v', IsVec m planes ring count d v → IsVec m planes ring count d' v' →
    (∀ h l h' l', v = .two h l → v' = .two h' l' → h = h') → (d = d' ↔ v = v')) ∧
  (∀ d v, IsVec m 1 ring count d v → v.There → decode ring count (encode m ring v) = some v) ∧
  (RingOk ring → ∀ b v, decode ring count b = some v → encode m ring v = b ∧ b.length = ringBytes ring count)

end Refine.SeedEngine.Batch
