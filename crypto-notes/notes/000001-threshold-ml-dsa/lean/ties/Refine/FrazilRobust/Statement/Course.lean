import Refine.FrazilRobust.Statement.Books
/-! # The coordinator in a list

The rules on lists, on a dispute and on a pass that Verify refuses in section 8 of specs/frazil-robust.md, up to the letters that start a
dispute or (Z1). A value is none if the stream of a shift holds too few half-bytes under 9. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)

/-- How the bodies of a message end. -/
inductive Outcome | refused | missed | passed
deriving DecidableEq

namespace Course
variable (g : Group) (c : Course)
def all : List ℕ := rising c.tale.signers
/-- The positions whose bodies have all opened, those that the last step has masked, and those whose bodies it holds. -/
def opened : ℕ := c.voices[0]!.terms.length
def masks : ℕ := c.tale.steps.getLast?.elim 0 (·.masked)
def bodies : ℕ := c.tale.steps.getLast?.elim 0 (·.released)
/-- At a pass, the signers whose points Z are malformed. -/
def torn : ℕ := setOf (((c.all.zip c.voices).filter (·.2.bundles = [])).map (·.1))
/-- The open elements of a signer at a height. -/
def elements (h : ℕ) (v : Voice) : Both := let z := c.tale.sheaves g.profile h
  (z.mapIdx fun i b => let a := (((z.take i).filter (·.kind = b.kind)).map (·.count)).sum
    if b.kind = 3 then ⟨v.terms[b.position]!.1, []⟩ else ⟨v.sent[b.kind]!.k, (v.sent[b.kind]!.p.drop a).take b.count⟩).foldl (· ++ ·) ⟨[], []⟩
/-- The bytes of the terms for keys of the coin, the count of keepers, the place of the tag on the chain, and the bytes of tags and body. -/
def keyBytes : ℕ := if 0 < c.bodies ∧ c.bodies = c.tale.numbers.length then 32 * g.profile.t.val else 0
def keepers : ℕ := if 0 < c.bodies then g.profile.f.val + 1 else 0
def tagAt : ℕ := c.keyBytes g + 37 * c.keepers g
def each : ℕ := 32 + bodyBytes g.profile
/-- The elements in the clear of an answer to the last message, unless it is malformed. -/
def heard (x : Bytes) (v : Voice) : Option Voice :=
  let add (kind : ℕ) (y : Both) (l : List Both) := l.modify kind (· ++ y)
  let stop := c.tagAt g + (if 0 < c.bodies then 16 else 0) + each g * c.bodies
  if c.tale.steps = [] then (if x.length = 64 then some { v with sent := add 0 ⟨elementsIn x, []⟩ v.sent } else none)
  else if x.length = stop + (c.masks * 49 + 7) / 8 then do
    let kept ← (List.range (c.keepers g)).mapM fun k => unpackP 6 ((x.drop (c.keyBytes g + 37 * k)).take 37)
    let masks ← unpackP c.masks (x.drop stop)
    pure { v with sent := add 4 ⟨[], masks.map fun a => inSix a⟩ (add 2 ⟨[], kept.map sixFrom⟩ (add 1 ⟨elementsIn (x.take (c.keyBytes g)), []⟩ v.sent)) }
  else none
/-- All chains move by the keys of this message, and the owners of tags that miss are noted. -/
def chains (got : Got) : Course := let f := g.profile.f.val
  let chain (l j : ℕ) := let a := c.voices[l]!.chain.getD (chainStart c.tale.first j (kBytes (c.voices.map (·.sent[1]!.k.getD l 0)).sum))
    if l ≤ f then chainKept a (sixBytes (c.voices.map fun v => v.sent[2]!.p.getD (v.sent[2]!.p.length - (f + 1) + l) 0).sum) else a
  { c with
    voices := (c.voices.zip c.all).mapIdx fun l x => { x.1 with chain := some (chain l x.2) }
    missed := c.missed ||| setOf ((c.all.zipIdx.filter fun x =>
      tagOf c.tale.d c.opened x.1 2 (chain x.2 x.1) ≠ ((got.at x.1).drop (c.tagAt g)).take 16).map (·.1)) }
/-- Position i opens, from byte a on. All tags of kind 1 that fit give a pass, and all of kind 0 a refusal. -/
def position (got : Got) (i a : ℕ) : Course × Outcome :=
  let p := g.profile; let d := c.tale.d; let n := 32 * p.t.val
  let part (j : ℕ) := ((got.at j).drop a).take (each g)
  let body (x : Voice × ℕ) := wrapped d i (x.1.chain.getD (zeros 64)) ((part x.2).drop 32)
  let terms := (c.voices.zip c.all).map fun x => elementsIn ((body x).take n)
  let key (l : ℕ) := kBytes (terms.map (·.getD l 0)).sum
  let fits (kind : ℕ) := setOf ((c.all.zipIdx.filter fun x => tagOf d i x.1 kind (key x.2) = ((part x.1).drop (16 * kind)).take 16).map (·.1))
  let Pass := fits 1 = c.tale.signers
  ({ c with
    voices := (c.voices.zip c.all).mapIdx fun l x => let chain := x.1.chain.getD (zeros 64)
      { x.1 with terms := x.1.terms ++ [(terms[l]!, chain)], accept := key l, chain := some (chainRejected chain (key l))
                 bundles := if Pass then (unpackQ (bundles p) (locked d i x.2 (key l) ((body x).drop n))).getD [] else x.1.bundles }
    shown := if ¬ Pass ∧ fits 0 ≠ c.tale.signers then some (fits 0, fits 1) else c.shown },
    if Pass then .passed else if fits 0 = c.tale.signers then .refused else .missed)
/-- Chains and their tags, and then the bodies in order while they are refused. It gives the count of tested positions. -/
def opening (got : Got) : Course × Outcome × ℕ := let y := c.chains g got
  if y.missed ≠ 0 then (y, .missed, 0) else
  (List.range' c.opened (c.tale.numbers.length - c.opened)).foldl (init := (y, .refused, 0)) fun x i =>
    if x.2.1 = .refused then let z := x.1.position g got i (c.tagAt g + 16 + each g * (i - c.opened)); (z.1, z.2, x.2.2 + 1) else x
/-- μ + c s₁ at all places from the points Z, if all are well formed. -/
def values : Option (Vec 5 Fq) := let κ := lanes g.profile
  if c.torn = 0 then some fun i => ((c.all.zip c.voices).map fun x =>
    weight pointQ (-((i.val % κ + 1 : ℕ) : Fq)) c.tale.signers x.1 * (x.2.bundles[i.val / κ]! : ℕ)).sum else none
/-- The signature from these values, if the format holds and Verify accepts. -/
def signature (z : Vec 5 Fq) : Option Bytes := c.picks[c.opened - 1]?.bind (Desk.signature g c.mu (z + asVec c.e))
/-- The showing of the accept key to each holder of a set, with further bytes. -/
def showings (U : ℕ) (more : Bytes) : List Bytes := (rising U).map fun j =>
  nameBytes 8 c.coin ++ le 1 (c.opened - 1) ++ c.voices[rankIn c.tale.signers j]!.accept ++ more
end Course

namespace Office
variable (g : Group) (O : Office)
/-- **(D1),** at the count of positions whose bodies have opened. All items of the list are spent. -/
def dispute (c : Course) : Office × Said :=
  let h := c.opened; let dl := digest "frazil-robust/open" (c.voices.flatMap fun v => (c.elements g h v).bytes)
  let N := O.finish c c.positions.length
  { N with score.disputes := N.score.disputes + 1 }.send (.dispute c ⟨c.tale.d, h, dl⟩) c.tale.signers 15
    (c.voices.map fun v : Voice => nameBytes 8 c.coin ++ le 1 h ++ dl ++ if 0 < h then v.terms[h - 1]!.2 else [])
/-- **(Z1)** among the holders U. -/
def lanesWith (c : Course) (U : ℕ) (places : List (List ℕ)) (b : Blamed) : Office × Said := let x := O.draw c.tale.d
  x.1.send (.lanes c ⟨x.2, .replicate g.profile.n.val [], places, b⟩) U 13 (c.showings U x.2)
/-- The first (Z1). The next list of the same signers starts in the same letter, unless one of them has malformed points or too few items are free for them. -/
def lanes (c : Course) : Office × Said := let S := c.tale.signers
  match if c.torn = 0 then O.start g c.mu S else none with
  | none => O.lanesWith g c S [] {}
  | some y => let x := y.1.draw c.tale.d
    let owed := (c.all.zip (c.showings S x.2)).foldl (fun l a => l.modify a.1 ((13, a.2) :: ·)) x.1.owed
    { x.1 with owed, beside := some (y.2.1, []) }.send (.lanes c ⟨x.2, .replicate g.profile.n.val [], [], {}⟩) S 8 [y.2.2]
/-- **A pass** gives the signature, with the showings. If Verify refuses, the parts that spend wait behind (Z1). -/
def passed (c : Course) : Office × Said :=
  let i := c.opened - 1
  let c := { c with e := (O.kept c.positions[i]!.1).elim c.e (nats ·.e.val) }
  let N := { O with score.passed := O.score.passed + 1 }
  match (c.values g).bind (c.signature g) with
  | some σ => ((((c.all.zip (c.showings c.tale.signers [])).foldl (fun N a => N.owe (2 ^ a.1) 10 a.2) N).erase c).finish c (i + 1)).signed g σ
  | none =>
    let M := { N with score.refused := N.score.refused + 1, owed := .replicate g.profile.n.val [] }.finish c (i + 1)
    let x := { M with owed := N.owed }.lanes g c
    ({ x.1 with owed := List.zipWith (· ++ ·) x.1.owed M.owed }, x.2)
/-- The reply and the next positions. A list with no more ends, and a Pick that fails starts a dispute. -/
def goOn (c : Course) : Option (Office × Said) :=
  let named := c.picks.length; let first := c.tale.steps = []
  let sums := (List.range c.masks).map fun i => (c.voices.map fun v => (sixCoeffs (v.sent[4]!.p.getD (named - c.masks + i) 0))[0]!).sum % P
  let reply := (if first then (List.range 2).flatMap fun b => kBytes (c.voices.map (·.sent[0]!.k.getD b 0)).sum else []) ++ pack 49 sums
  if c.opened = c.positions.length then some ((O.finish c c.positions.length).dismiss g c {}) else do
  let shown := if first then reply else c.tale.shown
  let count := min (if 0 < c.masks then O.schedule.ahead.val else O.schedule.width.val) (c.positions.length - named)
  let picks ← (List.range' named count).mapM fun i => (O.kept c.positions[i]!.1).elim (some none) fun k =>
    (shiftOf shown c.tale.first i).map (chosen (matrix g) c.mu fun a => (nats k.w.val)[a.val]!)
  pure <| (picks.mapM id).elim (O.dispute g c) fun picks =>
    let y := c.tale
    O.send (.list { c with picks := c.picks ++ picks, tale := { y with
      steps := y.steps ++ [Stride.mk (stepDigest y.d count (picks.flatMap (challengeBytes ·.pick)) reply) count c.masks]
      hashes := y.hashes ++ picks.map (·.pick.ct), numbers := y.numbers ++ sums, shown } }) y.signers 9 [nameBytes 8 c.coin ++ le 1 count ++ reply]
/-- **The answers to List or to a step.** A missing or malformed one ends the list and spends its items. -/
def step (c : Course) (got : Got) : Option (Office × Said) :=
  match (c.all.zip c.voices).mapM fun x => got[x.1]?.join.bind (c.heard g · x.2) with
  | none => some ((O.finish c c.positions.length).dismiss g c
      (got.blame c.all fun j => got[j]?.join.bind (c.heard g · c.voices[rankIn c.tale.signers j]!) = none))
  | some voices =>
    let x := if 0 < c.bodies then { c with voices }.opening g got else ({ c with voices }, .refused, 0)
    let N := { O with score := { O.score with masked := O.score.masked + c.masks, bodies := O.score.bodies + c.bodies, tested := O.score.tested + x.2.2 } }
    match x.2.1 with
    | .passed => some (N.passed g x.1)
    | .missed => some (N.dispute g x.1)
    | .refused => N.goOn g x.1
end Office

/-! ## Lengths and ranges -/
/-- The view of a list, and the elements of each signer on the first n steps. None came before the answers to List. -/
structure FitCourse (g : Group) (c : Course) (n : ℕ) (Heard : Prop) : Prop where
  tale : c.tale.Public g 0 ∧ c.tale.coin.2 = c.coin.2 ∧ c.tale.shown.length = (if c.tale.steps = [] then 0 else 64) ∧ c.tale.signers < 2 ^ g.profile.n.val
  names : c.coin.1.length = 64 ∧ c.mu.length = 64 ∧ c.tale.seats.length = c.positions.length ∧ c.digests.length = c.positions.length ∧
    0 < c.positions.length ∧ c.positions.length ≤ 16
  picks : c.picks.length = c.tale.masked ∧ c.missed ||| c.cut < 2 ^ g.profile.n.val ∧ ∀ s ∈ c.shown, s.1 ||| s.2 < 2 ^ g.profile.n.val
  voices : c.voices.length = g.profile.t.val ∧ ∀ v ∈ c.voices, v.terms.length = c.opened ∧ (∀ x ∈ v.terms, x.1.length = g.profile.t.val) ∧
    v.sent.map (fun x => (x.k.length, x.p.length)) = (List.range 5).map fun kind => if Heard then
      countsOf (({ c.tale with steps := c.tale.steps.take n }.sheaves g.profile 0).filter (·.kind = kind)) else (0, 0)
/-- A list in work waits for the answers to its last message, and has opened all earlier bodies. -/
def Waits (g : Group) (c : Course) : Prop := FitCourse g c (c.tale.steps.length - 1) (c.tale.steps ≠ []) ∧
  c.opened = c.tale.released - c.bodies ∧ c.missed = 0 ∧ c.shown = none ∧ (0 < c.opened → ∀ v ∈ c.voices, v.chain.isSome)
/-- A list that has ended, and one that has passed. -/
def Ended (g : Group) (c : Course) : Prop := FitCourse g c c.tale.steps.length True ∧ c.opened ≤ c.tale.released
def HasPassed (g : Group) (c : Course) : Prop := Ended g c ∧ 0 < c.opened ∧ Bounded 1280 q c.e ∧
  ∀ v ∈ c.voices, v.accept.length = 32 ∧ (v.bundles = [] ∨ Bounded (bundles g.profile) q v.bundles)

end Refine.FrazilRobust
