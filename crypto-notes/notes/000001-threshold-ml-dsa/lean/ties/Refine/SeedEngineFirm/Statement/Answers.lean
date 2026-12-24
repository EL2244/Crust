import Refine.SeedEngineFirm.Statement.Sums
import Refine.SeedEngineFirm.Statement.Spot
import Refine.SeedEngineFirm.Statement.Vectors
/-! # Questions of the search, and a preparer's claims

The table of questions in section 5 of specs/exact-robust.md, with section 4 of specs/frazil-robust.md. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open seed_engine.program.firm (Test Last Summed Tallied)
namespace Dispute

/-! ## Questions and spots -/
/-- A question: its kind, the number of a ring of the last tally, and five numbers. -/
structure Ask where
  (kind test : ℕ)
  n : List ℕ
def Ask.encode (a : Ask) : Bytes := le 1 a.kind ++ le 1 a.test ++ a.n.flatMap (le 4)
def Ask.decode (b : Bytes) : Option Ask :=
  if b.length = 22 then some ⟨b[0]!.val, b[1]!.val, (List.range 5).map fun i => number ((b.drop (2 + 4 * i)).take 4)⟩ else none
/-- The vectors of the round of a place, the number of its own, and its first lane in a bundle. -/
structure Carrier where
  loads : List Load
  (i first : ℕ)
def Carrier.load (c : Carrier) : Load := c.loads[c.i]!
def carrier (P : Plan) (p : ℕ) : Option Carrier := let l := loads P (step P p).round.val
  l.zipIdx.findSome? fun a => match a.1.carry with
    | .plain k => if k = p then some ⟨l, a.2, 0⟩ else none
    | .packed s => (s.find? (·.1 = p)).map fun b => ⟨l, a.2, b.2.2⟩
    | _ => none
/-- The places in one element of a bundle, by place and coordinate: slot, coordinate, place and lane. -/
def entries (P : Plan) (l : Load) (e : ℕ) : List (ℕ × ℕ × ℕ × ℕ) := match l.carry with
  | .packed s => s.flatMap fun a => (List.range (if l.ring = .Bit ∨ ∃ n, l.ring = .Z n then deg P else 1)).filterMap fun b =>
      let i := b * l.count + e
      if a.2.2 ≤ i ∧ i < a.2.2 + (step P a.1).count.val then some (a.2.1, b, a.1, i - a.2.2) else none
  | _ => []
/-- The first value under lane i of a place, the count of values and their distance, for a pair of senders or a set with a key for covers. -/
def offsets (P : Plan) (c : Carrier) (i B : ℕ) : ℕ × ℕ × ℕ :=
  let l := c.load; let m := deg P; let e := (c.first + i) % l.count
  match l.ring with
  | .Z n => if l.Packed then (coverAt m c.loads c.i + e, units n.val * m, l.count)
      else (padAt c.loads c.i B + i, units n.val, l.count / units n.val)
  | ring => if l.Packed ∧ classOf ring = 0 then (e, m, l.count) else
      let count := match ring with
        | .L n => 256 * units n.val
        | .K => 256
        | .F => 11
        | .P26 => 26
        | _ => 1
      ((if l.Packed then c.first else padAt c.loads c.i B) * (if classOf ring = 0 then 8 else 1) + i * count, count, 1)
/-- The spot of these values, in the batch rid with the digests g. -/
def siteOf (P : Plan) (rid : Bytes) (g : ℕ → Bytes) (p : ℕ) (c : Carrier) (i B : ℕ) : Site :=
  let r := (step P p).round.val; let a := offsets P c i B
  ⟨rid, g (r - 1), classAt c.load.ring, B, r, a.1, a.2.1, a.2.2⟩
/-- A place with pads or covers that has this lane. -/
def Padded (P : Plan) (p i : ℕ) : Prop :=
  p < P.steps.val.length ∧ i < (step P p).count.val ∧ ((step P p).kind = .Kept ∨ (step P p).kind = .Open ∨ (step P p).kind = .Sum)
/-- The spot of a dispute on the key of B under a lane, if B has a key there. -/
def quarrel (P : Plan) (rid : Bytes) (g : ℕ → Bytes) (covers : List ℕ) (p i B : ℕ) : Option Site :=
  if Padded P p i then (carrier P p).bind fun c =>
    if (if c.load.Packed then B ∈ covers else (members B).card = 2 ∧ B &&& c.load.senders = B) then some (siteOf P rid g p c i B) else none
  else none

/-! ## Claims -/
/-- What a preparer brings: its number, the name of the set-up, its keys of pairs and for covers, its points in the test, its weighted word,
its parts of the gap and its carried points. -/
structure Own (R : Type) where
  me : ℕ
  setup : Bytes
  pairs : ℕ → Bytes
  covers : List (ℕ × Bytes)
  replay : Slots.Replay R
  word : R
  gap : List R
  carried : ℕ → Option R

variable {R T : Type} [CommRing R] (C : Dead R T) (v : View R) (o : Own R)
/-- The point on a lane. A mask that has moved into its wire is this wire less the reply. -/
def point (b : Seen) (w i : ℕ) : R := let ring := (node b.P w).ring
  match maskOf b.P w with
  | some a => if (b.x.points w).There then C.lane ring (b.x.points w) i
      else C.lane ring (b.x.points a.1) i - C.lane ring (b.x.publics a.2) i
  | none => C.lane ring (b.x.points w) i
def value : At → Option R
  | .lane w i => some (point C v.toSeen w i)
  | .carried n => o.carried n
def WholeAt (P : Plan) : At → Prop
  | .lane w _ => IsWhole (node P w).ring
  | .carried _ => False
/-- The entries a to b - 1 of a list, and the ranges between cuts. -/
def range' {α : Type} (l : List α) (a b : ℕ) : List α := (l.drop a).take (b - a)
def between (l : List ℕ) : List (ℕ × ℕ) := l.zip l.tail
/-- The part of a sum on a range of terms. -/
def part (S : Sum R) (r : ℕ × ℕ) : Option R := ((range' S.terms r.1 r.2).mapM fun a => (value C v o a.1).map (a.2 * ·)).map List.sum
/-- The weight at each slot, times the blind of the rows if the test has no level. -/
def factors : List R := (List.range v.P.terms.slots.val).map fun s => C.weight v.P.terms (preparers v.P) o.me s *
  if v.t.levels.val = [] then (v.t.rows.val.getD s none).elim 0 (Slots.head C.toField v.x) else 1
/-- The term on a range of rows. -/
def term (r : ℕ × ℕ) : R := ((range' (rows v) r.1 r.2).map fun a => (lines C v)[a.1]?.elim 0 fun l => factor C l a.2 *
  rowTerm C v l.2.1 a.2 ((reads v.P l.2.1 a.2).map fun b => C.lane l.2.1.ring (v.x.points b.1) b.2) (factors C v o)).sum
/-- The pad with holder l on a lane that both send at a sum place, and the weight of this lane. -/
def pad (l : ℕ) (a : ℕ × ℕ) : R := let p := (summed v.P)[a.1]!.place.val
  (carrier v.P p).elim 0 fun c => small C (number (spotValue o.setup (o.pairs l) (siteOf v.P v.rid v.views p c a.2 (2 ^ o.me + 2 ^ l))))
def laneWeight (a : ℕ × ℕ) : R := tieWeight C v (summed v.P)[a.1]!.tie.val a.2
def weighedPads (l : ℕ) (r : ℕ × ℕ) : R := ((range' (shared v.P (2 ^ o.me + 2 ^ l)) r.1 r.2).map fun a => laneWeight C v a * pad C v o l a).sum
/-- The names of the sums of a question on ties. -/
def tieSums : List (ℕ × ℕ × ℕ) := (gaps v.P C.whole).map (4, ·) ++ if C.whole = .F then (List.range (summed v.P).length).map (5, ·, 0) else []

def onStart : List R :=
  let blinds (l : List (Option Wire)) (f : ℕ → List R) := l.zipIdx.flatMap fun a => a.1.toList.flatMap fun b => Slots.head C.toField v.x b :: f a.2
  o.word :: o.replay.terms ++ v.t.lasts.val.flatMap (fun a => [o.replay.x.getD a.slot.val 0, Slots.head C.toField v.x a.blind]) ++
    blinds v.t.rows.val (fun s => if v.t.levels.val = [] then [] else [o.replay.rows.getD s 0]) ++ blinds v.t.gap.val fun s => [o.gap.getD s 0]
def onLevels : List R := v.t.lasts.val.map (o.replay.y.getD ·.slot.val 0) ++ o.replay.first ++ term C v o (0, (rows v).length) ::
  v.t.levels.val.zipIdx.flatMap fun p => (List.range (step v.P p.1.val).count.val).flatMap fun m =>
    ((step v.P p.1.val).mask.toList.map fun a => point C v.toSeen a.val m) ++ [(o.replay.levels.getD p.2 []).getD m 0 * (factors C v o).getD 0 0]
def onCut (S : Sum R) (a b : ℕ) : Option Bytes :=
  if a < b ∧ b ≤ S.terms.length then
    if 81 < b - a then ((between (cuts a b)).mapM (part C v o S)).map (·.flatMap (C.put True))
    else ((range' S.terms a b).mapM fun u => (value C v o u.1).map (C.put (WholeAt v.P u.1))).map List.flatten
  else none
def onPads (p i : ℕ) : Option Bytes := (carrier v.P p).bind fun c =>
  let keys := if c.load.Packed then o.covers else ((listed c.load.senders).erase o.me).map fun l => (2 ^ o.me + 2 ^ l, o.pairs l)
  if c.load.senders.testBit o.me then ((entries v.P c.load ((c.first + i) % c.load.count)).mapM fun e => (lineOf v.P e.2.2.1).map fun k =>
    let L := line v.P k
    C.put False (formOf C v L e.2.2.2 ((reads v.P L e.2.2.2).map fun a => point C v.toSeen a.1 a.2) e.1)).map fun forms =>
      forms.flatten ++ keys.flatMap fun a => spotValue o.setup a.2 (siteOf v.P v.rid v.views p c i a.1)
  else none
def onTies : Option Bytes :=
  ((tieSums C v).mapM fun a => (sumOf C v a.1 a.2.1 a.2.2).bind fun S => part C v o S (0, S.terms.length)).map fun sums =>
    (sums ++ if C.whole = .F then ((listed (preparers v.P)).erase o.me).filterMap fun l => let n := (shared v.P (2 ^ o.me + 2 ^ l)).length
      if n = 0 then none else some (weighedPads C v o l (0, n)) else []).flatMap (C.put True)
def onPair (l a b : ℕ) : Option Bytes := let all := shared v.P (2 ^ o.me + 2 ^ l)
  if a < b ∧ b ≤ all.length then some (if 81 < b - a then ((between (cuts a b)).map (weighedPads C v o l)).flatMap (C.put True)
    else (range' all a b).flatMap fun u => C.put False (pad C v o l u)) else none
/-- The claims on a question of the kinds 0 to 7, if it names something in the view. -/
def answer (q : Ask) : Option Bytes :=
  let n (i : ℕ) := q.n[i]!
  match q.kind with
  | 0 => some ((onStart C v o).flatMap (C.put True))
  | 1 => if v.t.levels.val = [] then none else some ((onLevels C v o).flatMap (C.put True))
  | 2 => (sumOf C v (n 0) (n 1) (n 2)).bind fun S => onCut C v o S (n 3) (n 4)
  | 3 => if n 0 < n 1 ∧ n 1 ≤ (rows v).length then some (((between (cuts (n 0) (n 1))).map (term C v o)).flatMap (C.put True)) else none
  | 4 => let L := line v.P (n 0)
    if n 0 ∈ Slots.order v.t ∧ n 1 < L.count.val then some ((reads v.P L (n 1)).flatMap fun a => C.put (IsWhole L.ring) (point C v.toSeen a.1 a.2))
    else none
  | 5 => if Padded v.P (n 0) (n 1) ∧ classOf (step v.P (n 0)).ring = C.cls then onPads C v o (n 0) (n 1) else none
  | 6 => if v.t.gap.val = [] then none else onTies C v o
  | 7 => if h : C.whole = .F ∧ ∃ l, l ≠ o.me ∧ n 0 = 2 ^ o.me + 2 ^ l then onPair C v o h.2.choose (n 1) (n 2) else none
  | _ => none

end Dispute
end Refine.SeedEngineFirm
