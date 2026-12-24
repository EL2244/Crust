import Refine.SeedEngineFirm.Statement.Steps
/-! # The coordinator's search: steps 4 to 6, and the answers to a question -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open seed_engine.program.firm (Test Last Summed Tallied)
namespace Dispute

variable {R T : Type} [CommRing R] (C : Dead R T) (v : View R) (W : Walk R) (log : ℕ → ℕ → Bytes)

/-! ## Step 4 -/
/-- The value of a key at a spot, from its bytes in an answer. -/
def keyValue (ring : Ring) (s : Site) (b : Bytes) : Option R :=
  let wide (n low high : ℕ) := low + if 16 < n then high * 2 ^ 16 else 0
  match ring with
  | .Z n => let c := s.count / units n.val
    (unpack 16 s.count b).map fun x => C.ofCoords ((List.range c).map fun i => wide n.val x[i]! x[i + c]!)
  | .L n => (unpack 16 s.count b).map fun x => C.join ((List.range 256).map fun i =>
      if 16 < n.val then wide n.val x[2 * i]! x[2 * i + 1]! else x[i]!)
  | .K => C.take True b
  | .Bit => (unpack s.count 1 b).map fun x => small C x[0]!
  | ring => ((if classOf ring = 1 then unpackQ else unpackS) s.count b).map fun x => if 1 < s.count then C.join x else small C x[0]!
/-- The weight of the value of the key of B in the message of h. -/
def keyWeight (l : Load) (h B : ℕ) : R :=
  if l.Packed then C.pick (zerosAt v.P.terms l.slots none ((preparers v.P).ldiff B) (holderAt (deg v.P) h)) else if B % 2 ^ h ≠ 0 then -1 else 1
/-- The rank of a preparer, and its vector at place p. -/
def rank (P : Plan) (h : ℕ) : ℕ := (members (preparers P % 2 ^ h)).card
def vectorOf (P : Plan) (p : ℕ) (c : Carrier) (h : ℕ) : Option Vec :=
  let s := step P p; let b := ((log s.round.val (rank P h)).drop (loadAt c.loads c.i h)).take c.load.bytes
  if c.load.Packed then takeBundle (deg P) c.load b else decode s.ring s.count.val b
/-- Pieces of these lengths, which fill the bytes. -/
def pieces : List ℕ → Bytes → Option (List Bytes)
  | [], b => if b = [] then some [] else none
  | n :: l, b => if n ≤ b.length then (pieces l (b.drop n)).map (b.take n :: ·) else none
def onPadsOf (terms : List R) (answers : List Bytes) : Out R :=
  let p := W.ask.n[0]!; let i := W.ask.n[1]!; let ring := (step v.P p).ring; let n := bitsOf ring; let asked := listed W.asked
  (carrier v.P p).elim (stop W .order) fun c =>
  let l := c.load
  let e := if l.Packed then (c.first + i) % l.count else i
  let all := entries v.P l e
  let sets := if l.Packed then crewSets v.P.terms (preparers v.P) else
    (List.range (2 ^ v.P.terms.n.val)).filter fun B => (members B).card = 2 ∧ B &&& W.asked = B
  let own (h : ℕ) := sets.filter (·.testBit h)
  let site := siteOf v.P v.rid v.views p c i
  /- The parts, and for each own key its set, its bytes and its value. -/
  let said := asked.mapIdx fun j h => (pieces (all.map (fun _ => C.size False) ++ (own h).map fun B => valueBytes (site B)) answers[j]!).bind
    fun b => ((b.take all.length).mapM (C.take False)).bind fun parts => (((own h).zip (b.drop all.length)).mapM fun a =>
      (keyValue C ring (site a.1) a.2).map fun y => (a.1, a.2, y)).map (parts, ·)
  let factor (h : ℕ) (a : ℕ × ℕ × ℕ × ℕ) := C.pick (indicatorAt v.P.terms l.slots h a.1) * C.z ^ a.2.1
  naming W (names W.asked fun j => let h := asked[j]!; let t := terms.getD (rank v.P h) 0
    ¬ ∃ y ∈ said[j]!, ∃ m ∈ vectorOf log v.P p c h,
      let sum := (if l.Packed then (List.zipWith (factor h · * ·) all y.1).sum else t) + (y.2.map fun a => keyWeight C v l h a.1 * a.2.2).sum
      (∀ a ∈ all.zip y.1, a.1.2.2 = (p, i) → C.Agree n a.2 t) ∧
        if IsWhole ring then C.lane ring m e = sum else C.Agree n (C.lane ring m e) sum) <|
  let parts := said.map (·.elim [] (·.1))
  let mine := ((all.filter (·.2.2 = (p, i))).getLast?).getD (0, 0, 0, 0)
  match all.zipIdx.find? fun a => a.1 ≠ mine ∧ C.coordinate ((asked.mapIdx fun j h =>
      C.weight v.P.terms W.asked h mine.1 * factor h a.1 * cell parts j a.2).sum) mine.2.1 n ≠ 0 with
  | some a => (lineOf v.P a.1.2.2.1).elim (stop W .order) fun k => put W W.asked 4 [k, a.1.2.2.2] (.part (column parts a.2))
  | none =>
    /- All claims on keys in the order of the answers. The last one that differs from the first on its key counts. -/
    let claims := (asked.zip said).flatMap fun a => a.2.elim [] (·.2.map fun b => (b.1, a.1, b.2.1))
    let first (B : ℕ) := ((claims.find? (·.1 = B)).map (·.2)).getD (0, [])
    (claims.filter fun a => a.2.2 ≠ (first a.1).2).getLast?.elim (stop W .order) fun a =>
      toKey v W p i a.1 (2 ^ (first a.1).1 + 2 ^ a.2.1) (first a.1).2 a.2.2

/-! ## Step 5 -/
def onTiesOf (gap : List (List R)) (answers : List Bytes) : Out R :=
  let all := listed (preparers v.P); let names' := tieSums C v; let parts := gaps v.P C.whole; let k := names'.length
  let sums := if C.whole = .F then (summed v.P).zipIdx else []
  let weigh (a : Summed × ℕ) (m : Vec) := ∑ i ∈ Finset.range (node v.P a.1.mu.val).count.val, laneWeight C v (a.2, i) * C.lane .Residue m i
  let constants := parts.map (fun a => (Dispute.gap C v a.1 a.2).constant) ++ sums.map fun a => weigh a (shownAt v.P v.x a.1.place.val)
  let others (h : ℕ) := if C.whole = .F then (all.erase h).filter fun l => shared v.P (2 ^ h + 2 ^ l) ≠ [] else []
  let said := all.mapIdx fun j h => C.takeAll (.replicate (k + (others h).length) True) answers[j]!
  naming W (names (preparers v.P) fun j => ¬ ∃ c ∈ said[j]!, ∀ s < gap.length, cell gap s j =
    ((parts.zipIdx.filter (·.1.2 = s)).map fun a => c.getD a.2 0 + constants.getD a.2 0).sum -
      if s = 0 then (sums.map fun a => c.getD (parts.length + a.2) 0 + constants.getD (parts.length + a.2) 0).sum else 0) <|
  let c := said.map (·.getD [])
  /- The claim of a on its pads with b. -/
  let pads (a b : ℕ) : Option R := if a ∈ all ∧ b ∈ others a then some (cell c (rank v.P a) (k + (others a).idxOf b)) else none
  match names'.zipIdx.find? fun a => ¬ Fits C v (column c a.2) with
  | some a => cut C v W a.1.1 a.1.2.1 a.1.2.2 ((column c a.2).map (· + if a.2 < parts.length then constants.getD a.2 0 else 0))
  | none => match (all ×ˢ all).find? fun a => a.1 < a.2 ∧ pads a.1 a.2 ≠ pads a.2 a.1 with
    | some a => let B := 2 ^ a.1 + 2 ^ a.2
      put W B 7 [B, 0, (shared v.P B).length] (.sum ((pads a.1 a.2).toList ++ (pads a.2 a.1).toList))
    | none => naming W (names (2 ^ v.P.terms.n.val - 1) fun h =>
        ((parts.zipIdx.filter (·.1.1 = h)).map fun a => valueAt C v (column c a.2) a.1.2 + constants.getD a.2 0).sum -
        ((sums.filter fun a => h ∈ all ∧ Sends (step v.P a.1.place.val) h).map fun a =>
          ((carrier v.P a.1.place.val).bind fun u => vectorOf log v.P a.1.place.val u h).elim 0 (weigh a) +
            C.weight v.P.terms (step v.P a.1.place.val).senders.val h 0 * cell c (rank v.P h) (parts.length + a.2)).sum +
        (all.map fun l => (if h < l then 1 else -1) * (pads h l).getD 0).sum ≠ 0) (stop W .order)

/-! ## Step 6 -/
variable (board : Board) (setup : Bytes)
/-- Each of two members repeats its values and signs them. -/
def onSworn (q : Site) (a b : Bytes) (answers : List Bytes) : Out R :=
  let entry (j : ℕ) (y : Bytes) : Entry := ⟨(listed W.asked)[j]!, y, answers[j]!.drop (valueBytes q)⟩
  let good (j : ℕ) (y : Bytes) := valueBytes q < answers[j]!.length ∧ answers[j]!.take (valueBytes q) = y ∧ Claimed board setup q (entry j y)
  naming W (names W.asked fun j => ¬ good j (if j = 0 then a else b))
    (.key (requestOf q (entry 0 a) (entry 1 b)), { W with wait := .key q (entry 0 a) (entry 1 b) })
/-- The points of the key, from any holders U. -/
def onKey (q : Site) (a b : Entry) (U : ℕ) (answers : List (Option Bytes)) : Next R :=
  let held := names U fun j => ∃ y ∈ answers[j]!, y.length = 32
  let bad := names U fun j => ∃ y ∈ answers[j]!, y.length ≠ 32
  let late := names U (answers[·]! = none)
  match namedBy v.P.terms setup q [a, b] held (answers.reduceOption.filter (·.length = 32)) with
  | some S => .named (S ||| bad)
  | none => if bad ≠ 0 then .named bad else if late ≠ 0 then .late late else .order

/-! ## All steps -/
/-- The value m_j that rank j has revealed in the last tally. -/
def revealed (j : ℕ) : Option R := let r := rounds v.P; let b := log r j
  C.take True ((b.drop (b.length - (tails v.P r).1 + eachBytes ((ringsOf v.P 0).take v.test))).take (C.size True))
/-- The answers of the holders U, by rank, where none is a missing one. -/
def take (U : ℕ) (answers : List (Option Bytes)) : Out R :=
  let all := answers.reduceOption
  if answers.length ≠ (members U).card ∨ 2 ^ v.P.terms.n.val ≤ U then stop W .order else match W.wait with
  | .key q a b => stop W (onKey v setup q a b U answers)
  | wait => if U ≠ W.asked then stop W .order else if none ∈ answers then stop W (.late (names U (answers[·]! = none))) else match wait with
    | .start => start C v W (revealed C v log) all
    | .levels left sums => onLevelsOf C v W left sums all
    | .sum before => onParts C v W before all
    | .term before => onRow C v W True before all
    | .part before => onRow C v W False before all
    | .pads terms => onPadsOf C v W log terms all
    | .ties gap => onTiesOf C v W log gap all
    | .claim q a b => onSworn W board setup q a b all
    | _ => stop W .order
/-- The first question. -/
def begin : Out R := let U := preparers v.P
  put ⟨(listed U).map fun h => (List.range v.P.terms.slots.val).map (C.weight v.P.terms U h), ⟨0, v.test, []⟩, U, .over⟩ U 0 [] .start

end Dispute
end Refine.SeedEngineFirm
