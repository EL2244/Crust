import Refine.FrazilRobust.Statement.Course
/-! # The coordinator on held lists, on accounts and on certificates

The rest of section 8 of specs/frazil-robust.md. Summaries and decisions on accounts are calls of the engine, which are taken as they return. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open frazil_robust.watch (Watch Next Inquiry)
open frazil_robust.coordinator.trial (Exhibit)
open seed_engine.firm.claims (Roster)
open seed_engine.firm.account.prover (Account)
open seed_engine.firm.account.sheet (Sheet)
open Refine.SeedEngineFirm (Board Lie through openedBy eachOf ringMark spotOf entriesOf spotBytes spotDigest valueBytes Signs)
open Refine.Frazil.Script (word vec)

abbrev Turns := Calling (Office × Said)
/-- A call for accounts with the rows that were not refused, and a call for a certificate. -/
def inquiryOn (U : ℕ) (ask : Bytes) (l : List (Bytes × Sheet)) : Inquiry :=
  ⟨Script.set U, bytesOf ask, bytesOf (l.getLast?.elim [] (·.1)), vec [], vec (l.map (·.2)), none⟩
def exhibitOf (body head : Bytes) (tag : seed_engine.firm.claims.Tag) (on : Bytes) (rings : List Batch.Ring) : Exhibit :=
  ⟨bytesOf body, bytesOf head, tag, digestOf on, vec rings⟩
/-- The value of a script, or none if it refuses. -/
def unless' {α : Type} (x : Calling α) : Calling (Option α) := ⟨thenMap x.run fun y => .ok y.toOption⟩
/-- One body for all or one for each, with under 2^36 bytes in all. -/
def Bodies (U : ℕ) (l : Strings) : Prop := (l.val.length = 1 ∨ card U ≤ l.val.length) ∧ (owned l.val).flatten.length < 2 ^ 36
/-- A part with an answer for holders, and at most one part that goes ahead of it. -/
def Asks (g : Group) (kind : U8) (U : ℕ) (l : Strings) : Prop := kind.val < 128 ∧ Answered kind.val ∧ U < 2 ^ g.profile.n.val ∧ Bodies U l
def Leads (U : ℕ) (l : List (U8 × Strings)) : Prop := l.length ≤ 1 ∧ ∀ x ∈ l, x.1.val < 128 ∧ Bodies U x.2
def residuesBy (y : ℕ → List ℕ) (j : ℕ) : Batch.Vec := .q ((y j).map fun (x : ℕ) => (x : Fq))

namespace Office
variable (g : Group) (t : Terms) (B : Board) (R : Roster) (O : Office)
/-! ## (Z1) and (Z2) -/
/-- The list beside (Z1) stops, and the senders of malformed answers to it are named. -/
def stop : Office × ℕ := O.beside.elim (O, 0) fun x => (({ O with beside := none }.finish x.1 x.1.positions.length).erase x.1,
  those (List.range x.2.length) fun j => ∃ a ∈ x.2[j]?.join, a.length ≠ 64)
/-- The response comes from f + 1 or more points that fit, each place in its lane. -/
def decoded (c : Course) (U : ℕ) (y : ℕ → List ℕ) (b : Blamed) : Office × Said :=
  let z : Vec 5 Fq := fun i => (through t .Residue 1280 U (residuesBy y) (SeedEngineFirm.slotAt t (i.val % Frazil.lanes g.profile + 1))).qs.getD i.val 0
  match if card U ≤ g.profile.f.val then none else c.signature g z with
  | none => O.dismiss g c b
  | some σ => ((O.erase c).settle g b).signed g σ
/-- The holders U have true sums. Those whose points Z, or points of (Z2), miss them are named. -/
def tested (c : Course) (z : Summing) (U : ℕ) : Turns := do
  let p := g.profile; let i := c.opened - 1
  let χ ← rich (chi p ((c.tale.sentUnder i).getD (zeros 64)) i z.v)
  let Good (j : ℕ) := if z.places = [] then (z.sums[j]!.mapIdx fun s x => x * inF (laneWeight p s j)).sum =
    dot χ (c.voices[rankIn c.tale.signers j]!.bundles.map fun (x : ℕ) => (x : F)) else laneSums p χ z.places[j]! = z.sums[j]!
  let b : Blamed := ⟨z.blame.named ||| those (rising U) (¬ Good ·), z.blame.late⟩
  match O.beside.filter fun _ => b.any = 0 with
  | some x => rich (({ O with beside := none }.erase c).step g x.1 x.2)
  | none =>
    let x := O.stop; let b : Blamed := ⟨b.named ||| x.2, b.late⟩; let left := U.ldiff b.any
    pure (if z.places ≠ [] then x.1.decoded g t c left (z.places[·]!) b
      else if b.any = 0 ∨ card left ≤ p.f.val then x.1.dismiss g c b else x.1.send (.places c b) left 14 (c.showings left []))
def placed (c : Course) (b : Blamed) (got : Got) : Office × Said :=
  let points (j : ℕ) := got[j]?.join.bind (unpackQ 1280); let all := rising O.asked
  let U := those all fun j => (points j).isSome; let b := b.join (got.blame all (points · = none))
  let y (j : ℕ) := if U.testBit j then (points j).getD [] else []
  if Lie t .Residue 1280 U (residuesBy y) then O.decoded g t c U y b else O.lanesWith g c U ((List.range g.profile.n.val).map y) b

/-! ## Accounts -/
/-- Parts that go ahead of the next one. -/
def ahead (U : ℕ) (l : List (U8 × Strings)) : Office := l.foldl (init := O) fun N x =>
  (rising U).zipIdx.foldl (fun N a => N.owe (2 ^ a.1) x.1.val (bodyFor (owned x.2.val) a.2)) N
def summon (l : List (U8 × Strings)) (I : Inquiry) (e : Ending) : Office × Said :=
  (O.ahead I.provers.val l).send (.trial I none {} e) I.provers.val 18 [bytes I.ask.val]
/-- The owners of tags that miss, for the bit that f + 1 owners show. -/
def byTags (c : Course) : ℕ := c.missed ||| c.shown.elim 0 fun s => c.tale.signers.ldiff (if g.profile.f.val < card s.2 then s.2 else s.1)
def judged (e : Ending) (b : Blamed) (cleared : ℕ) : Turns := match e with
  | .batch s last => pure (O.lose g s last b)
  | .lanes c z => O.tested g t c { z with blame := z.blame.join b } cleared
  | .dispute c => pure (O.dismiss g c ⟨b.named ||| if cleared = c.tale.signers then byTags g c else 0, b.late⟩)
variable [X : Ext]
/-- The summary of an account, or the holders that its refusal names or counts as late. -/
def summary (I : Inquiry) (rows : Sheet) (x : Bytes) : Calling (Option Account × Blamed) := do
  let y ← ask (seed_engine.firm.account.prover.summarize R g.kid (sliceOf I.case) rows (sliceOf (bytesOf x)))
  match y with
  | .Ok a => pure (some a, {})
  | .Err (.Named U) => pure (none, ⟨U.val, 0⟩)
  | .Err (.Late U) => pure (none, ⟨0, U.val⟩)
  | .Err .Order => pure (none, {})
/-- The accounts are summed up from the last prover down, and all holders that are not named answer on the tails of the others. If the rows of a
prover are missing among those that the call holds by position, no answer is read and no account counts for or against a holder.
The run for u gives rows by prover, so that a refusal there drops one account alone. -/
def proved (I : Inquiry) (e : Ending) (got : Got) : Turns :=
  let N := { O with score.trials := O.score.trials + 1 }
  if I.run.isNone ∧ I.shadows.val.length ≠ card I.provers.val then N.judged g t e {} 0 else do
  let x ← (rising I.provers.val).reverse.foldlM (init := (I, [], ({} : Blamed))) fun s j => do
    let y ← ask (Inquiry.last s.1 (word j))
    let z ← match got[j]?.join, y.1 with
      | none, _ => pure (none, ⟨0, 2 ^ j⟩)
      | some a, .Ok rows => summary g R I rows a
      | some _, .Err _ => pure (none, {})
    pure (y.2, z.1.toList ++ s.2.1, s.2.2.join z.2)
  let accounts := x.2.1
  demand (x.2.2.any < 2 ^ g.profile.n.val ∧ (accounts.map (·.j.val)).Sublist (rising I.provers.val) ∧
    ∀ a ∈ accounts, 4627 ≤ a.tail.val.length ∧ a.tail.val.length < 2 ^ 24 ∧ a.rings.val ≠ [] ∧ a.rings.val.Sublist SeedEngineFirm.accountRings)
  let tails (l : ℕ) := (accounts.filter (·.j.val ≠ l)).map (bytes ·.tail.val)
  let holders := (rising (O.unnamed g)).filter (tails · ≠ [])
  if holders = [] then N.judged g t e x.2.2 0 else
  pure (N.send (.trial { x.1 with run := none } (some accounts) x.2.2 e) (setOf holders) 19 (holders.map fun l => le 1 (tails l).length ++
    joinUp (bytes I.case.val :: (if I.provers.val.testBit l then [] else bytes I.beside.val) :: tails l)))
/-- The accounts are decided from the last one down. A false one is filed for a certificate. -/
def answered (I : Inquiry) (accounts : List Account) (b : Blamed) (e : Ending) (got : Got) : Turns := do
  let theirs (l : ℕ) := accounts.filter (·.j.val ≠ l); let all := rising O.asked
  let parts (l : ℕ) := got[l]?.join.bind (splitUp (theirs l).length)
  let x ← accounts.reverse.foldlM (init := (O, 0, 0)) fun s a => do
    let values := all.flatMap fun l => (((theirs l).zip ((parts l).getD [])).filter (·.1.j = a.j)).map fun v => (word l, bytesOf v.2)
    let d ← ask (seed_engine.firm.account.holder.decide t a (sliceOf (vec values)))
    let tail := bytes a.tail.val
    let x := exhibitOf (le 1 0 ++ joinUp [bytes I.case.val, bytes I.beside.val, tail]) ([0] ++ le 1 a.j.val ++ bytes a.summary.val ++
      tail.drop (tail.length - 4627) ++ le 1 (ringMark a.rings.val)) .Value (bytes a.summary.val) a.rings.val
    pure ({ s.1 with docket := s.1.docket ++ if d.cleared = some false ∧ O.choice.certify then [x] else [] }, s.2.1 ||| d.named.val,
      s.2.2 ||| if d.cleared = some true then 2 ^ a.j.val else 0)
  demand (x.2.1 < 2 ^ g.profile.n.val)
  x.1.judged g t e ((b.join (got.blame all (parts · = none))).join ⟨x.2.1, 0⟩) x.2.2
/-- The answers to (Z1). One names a signer with malformed points. Sums that do not fit call for accounts. -/
def summed (c : Course) (z : Summing) (got : Got) : Turns := do
  let κ := Frazil.lanes g.profile; let all := rising O.asked; let i := c.opened - 1
  let sums (j : ℕ) := if j ∈ all ∧ (got.at j).length = 32 * κ then
    (List.range κ).filterMap fun s => (unpackQ 11 (((got.at j).drop (32 * s)).take 32)).map fOf else []
  let U := those all fun j => (sums j).length = κ ∧ ¬ c.torn.testBit j
  let z := { z with sums := (List.range g.profile.n.val).map sums, blame := z.blame.join (got.blame all (¬ U.testBit ·)) }
  if Lie t .F κ U (.f <| sums ·) then O.tested g t c z U else
  let x := O.stop
  let made ← (rising U).mapM fun j => unless' (lanesShadow g t j c.tale i z.v (sums j))
  pure (x.1.summon [] (inquiryOn U (le 1 0 ++ nameBytes 8 c.coin ++ le 1 i) made.reduceOption) (.lanes c { z with blame := z.blame.join ⟨x.2, 0⟩ }))

/-! ## A dispute -/
/-- The answers to (D1). The first pair whose sketches differ goes to (D3). Unless all are in and agree, only malformed accounts count. -/
def sketched (c : Course) (x : Feud) (got : Got) : Turns := do
  let wide := 0 < (countsOf (c.tale.sheaves g.profile x.height)).2; let n := c.all.length - 1; let len := n * if wide then 69 else 32
  let sketch (j ring o : ℕ) := ((got.at j).drop (if ring = 0 then 32 * o else 32 * n + 37 * o)).take (if ring = 0 then 32 else 37)
  let ψ (j : ℕ) : Option Both := if got[j]?.join.isSome ∧ len ≤ (got.at j).length then
    ((List.range (if wide then n else 0)).mapM fun o => unpackP 6 (sketch j 1 o)).map fun l => ⟨(List.range n).map (kOf <| sketch j 0 ·), l.map sixFrom⟩ else none
  let b := got.blame c.all (ψ · = none)
  let made ← (c.all.zip c.voices).mapM fun a => (ψ a.1).elim (pure none) fun y =>
    (·.map (a.1, ·)) <$> unless' (disputeShadow g t a.1 c.tale x (c.elements g x.height a.2) y)
  let made := made.reduceOption; let I := inquiryOn c.tale.signers [] (made.map (·.2))
  let pairs := (List.range (if wide then 2 else 1)).flatMap fun ring => (pairsOf (List.range c.all.length)).map fun e =>
    (c.all[e.1]!, c.all[e.2]!, ring, sketch c.all[e.1]! ring (e.2 - 1), sketch c.all[e.2]! ring e.1)
  let pair := (pairs.find? fun a => a.2.2.2.1 ≠ a.2.2.2.2).filter fun _ => b.any = 0
  if b.any = 0 ∧ pair = none then
    O.proved g t R I (.dispute c) ((List.range g.profile.n.val).map fun j => if j ∈ made.map (·.1) then some ((got.at j).drop len) else none) else
  let cut ← made.reverse.mapM fun a => summary g R I a.2.2 ((got.at a.1).drop len)
  let c := { c with cut := cut.foldl (· ||| ·.2.named) 0 }
  demand (c.cut < 2 ^ g.profile.n.val)
  pure (pair.elim (O.dismiss g c b) fun (j, l, ring, u, v) => O.send (.signs c x j l ring u v) (2 ^ j ||| 2 ^ l) 16
    [nameBytes 8 c.coin ++ le 1 l ++ le 1 ring, nameBytes 8 c.coin ++ le 1 j ++ le 1 ring])
omit X in
/-- The digest of a sketch, with the count of open elements in its ring. -/
def signedOn (c : Course) (x : Feud) (j l ring : ℕ) : Bytes × ℕ := let n := countsOf (c.tale.sheaves g.profile x.height)
  let count := if ring = 0 then n.1 else n.2
  (x.signedOn (bytes g.kid.val) j l ring count, count)
omit X in
/-- An end with no valid signature is late. Else all holders that are not named give their points. -/
def signedBy (c : Course) (x : Feud) (j l ring : ℕ) (u v : Bytes) (got : Got) : Office × Said :=
  let on := signedOn g c x j l ring; let Holds (a : ℕ × Bytes) := ∃ σ ∈ got[a.1]?.join, Signs B .Sketch a.1 on.1 a.2 σ
  if Holds (j, u) ∧ Holds (l, v) then
    let claims : List SeedEngineFirm.Entry := [⟨j, u, got.at j⟩, ⟨l, v, got.at l⟩]
    let request := le 1 j ++ le 1 l ++ le 1 ring ++ x.input ++ le 2 on.2 ++ claims.flatMap (·.bytes)
    O.send (.pair c x ring claims request) (O.unnamed g) 17 [request]
  else O.dismiss g c ⟨0, setOf (([(j, u), (l, v)].filter (¬ Holds ·)).map (·.1))⟩
omit X in
/-- Key and mask of the pair open. Ends whose sketches differ from the true one are named, and so are holders whose points are off. -/
def paired (c : Course) (x : Feud) (ring : ℕ) (claims : List SeedEngineFirm.Entry) (request : Bytes) (got : Got) : Turns := do
  let r := sketchRing ring; let all := rising O.asked
  let Formed (j : ℕ) := ∃ a ∈ got[j]?.join, 32 ≤ a.length ∧ (Batch.decode r 1 (a.drop 32)).isSome
  let b := got.blame all (¬ Formed ·)
  match openedBy t r (those all Formed) ((all.filter (Formed ·)).map got.at) with
  | none => pure (O.dismiss g c b)
  | some z =>
    let j := (claims.map (·.by'))[0]!; let l := (claims.map (·.by'))[1]!; let on := (signedOn g c x j l ring).1
    let value ← rich (sketchOf g c.tale x j l ring z.2.1 z.2.2)
    let wrong := claims.filter (·.values ≠ value)
    let filed := wrong.map fun e => exhibitOf (le 1 2 ++ request) (le 1 2 ++ joinUp [prefaceOf c.tale c.picks c.mu c.coin c.digests x ring,
      [2] ++ le 4 (2 ^ j ||| 2 ^ l) ++ on ++ e.bytes]) .Point on [.K, r]
    pure ({ O with docket := O.docket ++ if O.choice.certify then filed else [] }.dismiss g c (b.join ⟨z.1 ||| setOf (wrong.map SeedEngineFirm.Entry.by'), 0⟩))

/-! ## Certificates and batches -/
omit X in
/-- A call for points on each disputed claim on a key. -/
def file (request : Bytes) : Office := ((spotOf t (request.take 147)).bind fun s => (entriesOf (valueBytes s) (request.drop 147)).map fun l =>
  { O with docket := O.docket ++ l.map fun e => exhibitOf (le 1 1 ++ request) ([1] ++ spotBytes s ++ e.bytes) .Point (spotDigest (bytes g.setup.val) s) [.K] }).getD O
omit X in
/-- The certificate from all entries that are well formed and signed. The other senders are named, and so are those that it names. -/
def sealed (x : Exhibit) (got : Got) : Turns := do
  let n := SeedEngine.Batch.eachBytes x.rings.val; let head := bytes x.head.val; let all := List.range got.length
  let Good (l : ℕ) := ∃ a ∈ got[l]?.join, a.length = n + 4627 ∧ (eachOf x.rings.val a).isSome ∧
    Signs B x.tag l (bytes x.on.val) ((if x.tag = .Value then [head.getLast!] else []) ++ a.take n) (a.drop n)
  let whole := head ++ (all.filter (Good ·)).flatMap fun l => le 1 l ++ got.at l
  let found ← unless' (tried (namedIn g t B whole))
  pure (({ O with certificates := O.certificates ++ found.toList.map (·, whole) }.settle g
    ⟨(got.blame all (¬ Good ·)).named ||| found.getD 0, 0⟩).next g)
omit X in
/-- What follows a round of a batch. One whose last digest has the first eight bytes of a batch in stock is abandoned. -/
def follow (w : Watch) (next : Next) : Turns := do
  let s := w.source; let U := crew s; let last := bytes w.digest.val; let n := 2 ^ g.profile.n.val
  if last ≠ zeros 64 ∧ ∃ b ∈ O.batches, last.take 8 <+: bytes b.1.digest.val then pure (O.lose g s (zeros 64) {}) else
  match next with
  | .Send kind V l => do
    demand (Asks g kind V.val l ∧ w.terms = t)
    pure (O.send (.batch w) V.val kind.val (owned l.val))
  | .After before kind V l => do
    demand (Asks g kind V.val l ∧ w.terms = t ∧ Leads U before.val ∧ (kind.val = 21 → 147 ≤ (owned l.val)[0]!.length))
    let N := O.ahead U before.val
    pure ((if kind.val = 21 ∧ O.choice.certify then N.file g t (owned l.val)[0]! else N).send (.batch w) V.val kind.val (owned l.val))
  | .Accounts before I => do
    demand (Leads U before.val ∧ IsSource g s ∧ I.provers.val = U ∧ ∀ x ∈ [I.ask, I.case, I.beside], x.val.length < 2 ^ 24)
    pure (O.summon before.val I (.batch s last))
  | .End named late => do
    demand (named.val ||| late.val < n)
    pure (O.lose g s last ⟨named.val, late.val⟩)
  | .Done x commitments => do
    demand (last ≠ zeros 64 ∧ (x.digest, x.source) = (w.digest, s) ∧ commitments.val.length < 2 ^ 36 ∧
      ∀ b ∈ O.batches, b.1.source.rid = s.rid → b.1.source = s)
    let kept := (List.range s.order.attempts.val).filter fun y => x.attempts.val[y]?.join.isSome
    let names := [kept, List.range s.order.kits.val, List.range s.order.coins.val].map (·.map (last, ·))
    pure (({ O with free := List.zipWith (· ++ ·) O.free names, batches := O.batches ++ [(x, names.flatten.length, U)] }.owe U 5 (bytes commitments.val)).next g)
/-- The request, once all salts are in. A plan that is refused stops the coordinator. -/
def request (o : items.Order) (U : ℕ) (got : Got) : Turns := do
  let all := rising U; let salts := (all.map got.at).filter (·.length = 64); let b := got.blame all fun j => (got.at j).length ≠ 64
  let x := O.draw salts.flatten
  let made ← if b.any = 0 then unless' (requests g t (Script.set U) (sliceOf (vec (salts.map digestOf))) o O.choice.audited.val (salted x.2)) else pure none
  pure (made.elim (({ x.1 with broken := x.1.broken || b.any = 0 }.settle g b).next g) fun y => x.1.send (.batch y.1) U 1 [y.2])
end Office

end Refine.FrazilRobust
