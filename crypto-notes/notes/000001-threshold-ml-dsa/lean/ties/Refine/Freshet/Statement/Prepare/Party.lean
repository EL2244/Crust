import Refine.Freshet.Statement.Prepare.Values
/-!
# The preparation on bytes: the nine steps of a party

One function for each step, from the state and the incoming bytes to the next state and the reply, or to the kind of refusal.
Tests come in the order of the code. Where the party signs with its identity key, the step gives the body, and the caller
appends the signature.
-/
noncomputable section
namespace Refine.Freshet.Prepare
open Common Rust Classical Spec
open Refine.Nilas (label field byteList)
open Refine.RangeKeys.Spec (Vals cut zeros pack lagrange points blend inner addVals subVals numbers SeedsFit bodyOf)
variable (O : Oracles) (g : Group)

/-! ## Echoes and sessions -/

/-- The links of one party: from its own dealing, and from the dealings that passed. -/
structure Links where (me : ℕ) (out back : List Bytes) (heard : List Bool)
/-- One tag for each party, with zeros at the own place. -/
def Links.echo (k : Links) (d : Bytes) : Bytes :=
  (List.range k.out.length).flatMap fun j => if j + 1 = k.me then zeros 32 else echoTag O k.out[j]! d
/-- Passes if T - 1 other parties, whose dealings passed, sent a valid tag. -/
def Links.hold (k : Links) (d tags : Bytes) : Except Abort Unit :=
  if tags.length ≠ 32 * g.s.n then .error .Malformed
  else if g.s.t ≤ 1 + ((List.range g.s.n).filter fun j =>
    j + 1 ≠ k.me ∧ k.heard[j]! = true ∧ cut tags (32 * j) 32 = echoTag O k.back[j]! d).length then .ok () else .error .Quorum
structure Session where (group : Bytes) (me : ℕ) (shape : Shape) (sid : Bytes)
def Session.on (s : Session) : Except Abort Unit := if s.group = g.mark then .ok () else .error .Session
/-- The public and the secret one-time key of ML-DSA-87 that seals a header. -/
def oneTime (seed : Bytes) : Except Abort (Bytes × Bytes) :=
  match O.keygen 87 (fix 32 seed) with
  | some k => .ok k
  | none => .error .Signature

/-! ## Rounds 1 and 2 -/

structure Greeted where (group : Bytes) (me : ℕ) (life once : Bytes)
/-- The reply is the life of the process, the digest of its one-time key. -/
def hello (me : ℕ) (seed lasting : Bytes) : Except Abort (Greeted × Bytes) :=
  if me ∉ g.s.parties then .error .Members else do
    let once := onceSeed O seed lasting g.m.hash me
    let k ← oneTime O once
    pure (⟨g.mark, me, keyDig O k.1, once⟩, keyDig O k.1)
structure Joined where (session : Session) (lives once : Bytes) (seeds : List Bytes) (keys : Bytes)
/-- To give the shape is to approve it. The step gives one encapsulation key for each other party, and the body to sign. -/
def Greeted.join (x : Greeted) (sh : Shape) (lives seed lasting : Bytes) : Except Abort (Joined × Bytes × Bytes) :=
  if ¬ sh.Fits g ∨ lives.length ≠ 64 * g.s.n then .error .Malformed
  else if x.group ≠ g.mark ∨ cut lives (64 * (x.me - 1)) 64 ≠ x.life then .error .Session else
  let sid := sessionId O x.group lives sh
  let seeds := g.s.parties.map fun i => bytesG O "freshet/kem" (seed ++ lasting ++ sid ++ le 1 x.me ++ le 1 i) 64
  let ek i := O.kemKey seeds[i - 1]!
  let keys := g.s.parties.flatMap fun i => if i = x.me then zeros 64 else keyDig O (ek i)
  .ok (⟨⟨x.group, x.me, sh, sid⟩, lives, x.once, seeds, keys⟩, (g.s.parties.filter (· ≠ x.me)).flatMap ek, joinBody O sid x.me keys)

/-! ## Round 3 -/

/-- The request holds one flag for each party, then the joins of the flagged ones. The step gives these parties. -/
def Joined.admit (x : Joined) (req : Bytes) : Except Abort (List ℕ) := do
  x.session.on g
  let n := g.s.n; let me := x.session.me
  let P := g.s.parties.filter fun l => l ≠ me ∧ req[l - 1]! = 1
  let part j := cut req (n + g.shownJoinLen * j) g.shownJoinLen
  if req.length < n ∨ ∃ l < n, 1 < req[l]!.val then .error .Malformed
  else if P.length + 1 < g.s.t then .error .Session
  else if req.length ≠ n + g.shownJoinLen * P.length then .error .Malformed
  else if ∀ j < P.length, cut (part j) (64 * (me - 1)) 64 = keyDig O (cut (part j) (64 * n) 1568) ∧
    g.m.Signed O P[j]! (joinBody O x.session.sid P[j]! ((part j).take (64 * n))) ((part j).drop (64 * n + 1568)) then pure P
  else .error .Signature
/-- For each party the digest of its key, the ciphertext and the secret. An absent party has no ciphertext, and its secret is
the coins. -/
structure Keys where (digests ciphertexts secrets : List Bytes)
def sealAll (P : List ℕ) (parts coins : Bytes) : Except Abort Keys :=
  let key l := cut parts (g.shownJoinLen * P.idxOf l + 64 * g.s.n) 1568
  let r l := cut coins (32 * (l - 1)) 32
  let y l := (O.encaps (key l) (r l)).getD ([], [])
  if ∀ l ∈ P, (O.encaps (key l) (r l)).isSome then
    .ok ⟨g.s.parties.map fun l => if l ∈ P then keyDig O (key l) else zeros 64,
      g.s.parties.map fun l => if l ∈ P then (y l).1 else [], g.s.parties.map fun l => if l ∈ P then (y l).2 else r l⟩
  else .error .Malformed
structure Drawn where (joined : Joined) (present : List ℕ) (keys : Keys) (rnd : Bytes) (dealing : Dealing)
/-- All coins of a dealing come from the seed, the lasting secret, the session and the request. -/
def Joined.draw (x : Joined) (req seed lasting : Bytes) : Except Abort Drawn := do
  let P ← x.admit O g req
  let s := x.session; let n := g.s.n
  let input := seed ++ lasting ++ s.sid ++ bytesG O "freshet/request" req 64
  let head := bytesG O "freshet/dealer" input (32 * (n + 1))
  let keys ← sealAll O g P (req.drop n) head
  let d := Dealing.new O g s.shape s.sid s.me (valsG O "freshet/dealer" input (32 * (n + 1)) (s.shape.fresh g))
  pure ⟨x, P, keys, head.drop (32 * n), (g.followers s.me).foldl (fun d l =>
    d.addStream (stream O s.sid s.me l keys.secrets[l - 1]! (s.shape.low g + s.shape.high g))) d⟩
/-- What a party holds of all dealings. Points are empty unless they passed. For each power of Y, rows holds the coefficients
of the rows that the party dealt. -/
structure Held where (low high : List Vals) (digests headers : List Bytes) (links : Links) (sieves : List Bytes) (rows : List Vals)
/-- Header, seal and digests; bodies and listed openings; one parcel for each party that joined. -/
structure Deal where (front back : Bytes) (parcels : List Bytes)
structure Dealt where
  (session : Session) (seeds : List Bytes) (keys : Bytes) (lives : List Bytes) (held : Held) (verdicts : Bytes) (complaints : List Bytes)
namespace Drawn
variable (x : Drawn)
/-- The root over the points of l, or zeros for an absent party. -/
def rootFor (l : ℕ) : Bytes :=
  let s := x.joined.session
  if x.keys.ciphertexts[l - 1]! = [] ∧ l ≠ s.me then zeros 48
  else root O (leaves O g s.shape (sieve O s.sid s.me l x.keys.secrets[l - 1]!) (x.dealing.highAt g s.me l))
/-- The ciphertext, and the points less the stream unless l reads the stream. -/
def parcel (l : ℕ) : Bytes :=
  let s := x.joined.session; let ct := x.keys.ciphertexts[l - 1]!
  let v := x.dealing.lowAt g s.me l ++ x.dealing.highAt g s.me l
  if ct = [] ∨ l = s.me then [] else if g.Streams s.me l then ct
  else ct ++ pack (subVals v (stream O s.sid s.me l x.keys.secrets[l - 1]! v.length))
def header : Bytes :=
  let s := x.joined.session
  x.dealing.close O g s.shape s.sid s.me (digestsDig O x.dealing.digests ++ backDig O x.dealing.back ++
    g.s.parties.flatMap (fun l => if x.parcel O g l = [] then zeros 64 else parcelDig O x.keys.digests[l - 1]! (x.parcel O g l)) ++
    g.s.parties.flatMap (x.rootFor O g))
def «seal» : Except Abort (Dealt × Deal) := do
  let s := x.joined.session; let me := s.me; let n := g.s.n; let d := x.dealing
  s.on g
  let digest := headerDig O s.sid me (x.header O g)
  let once ← oneTime O x.joined.once
  match O.sign 87 once.2 (Nilas.formatted (label "freshet/deal") digest) (fix 32 x.rnd) with
  | none => .error .Signature
  | some σ =>
    let own {α : Type} (a b : α) := (List.replicate n a).set (me - 1) b
    let links : Links := ⟨me, g.s.parties.map fun l => link O s.sid me l x.keys.secrets[l - 1]!, .replicate n (zeros 98), .replicate n false⟩
    pure (⟨s, x.joined.seeds, x.joined.keys,
        g.s.parties.map fun l => if l ∈ x.present then cut x.joined.lives (64 * (l - 1)) 64 else zeros 64,
        ⟨own [] (d.lowAt g me me), own [] (d.highAt g me me), own [] d.digests, own (zeros 64) digest, links,
          own (zeros 98) (sieve O s.sid me me x.keys.secrets[me - 1]!),
          coefficients d.low (g.lowBase me) (s.shape.locksAt g) (36 * s.shape.views)⟩,
        own 1 0, .replicate n []⟩,
      ⟨x.header O g ++ once.1 ++ σ ++ d.digests, d.back, g.s.parties.map (x.parcel O g)⟩)
end Drawn
def Joined.deal (x : Joined) (req seed lasting : Bytes) : Except Abort (Dealt × Deal) := do
  (← x.draw O g req seed lasting).«seal» O g

/-! ## Round 4 -/

/-- Takes the front of dealer i and the parcel for this party, and gives the verdict: 0 for good, 1 for missing and 2 for a
complaint. Only a verdict of missing can change. -/
def Dealt.take (x : Dealt) (i : ℕ) (front pc : Bytes) : Except Abort (ℕ × Dealt) := do
  let s := x.session; let h := x.held; let header := front.take g.headerLen
  s.on g
  if i ∉ g.s.parties then .error .Malformed
  else if ¬ (x.verdicts[i - 1]! = 1 ∧ front.length = s.shape.frontLen g ∧ pc.length = s.shape.parcelLen g i s.me ∧
    Named O front s.me (cut x.keys (64 * (i - 1)) 64) pc ∧ Sealed O g s.sid i x.lives[i - 1]! front) then
    pure (x.verdicts[i - 1]!.val, x)
  else match receive O g s.shape s.sid i s.me header pc x.seeds[i - 1]! with
    | .ok r => pure (0, { x with
        verdicts := x.verdicts.set (i - 1) 0
        held := { h with
          low := h.low.set (i - 1) r.low, high := h.high.set (i - 1) r.high
          digests := h.digests.set (i - 1) (front.drop (g.headerLen + 7219))
          headers := h.headers.set (i - 1) (headerDig O s.sid i header), sieves := h.sieves.set (i - 1) r.sieve
          links := { h.links with back := h.links.back.set (i - 1) r.link, heard := h.links.heard.set (i - 1) true } } })
    | .error _ => pure (2, { x with verdicts := x.verdicts.set (i - 1) 2, complaints := x.complaints.set (i - 1) pc })
structure Checked where (session : Session) (held : Held)
/-- The reply holds one verdict for each dealer, then seed and parcel of each complaint. -/
def Dealt.check (x : Dealt) : Checked × Bytes :=
  (⟨x.session, x.held⟩, x.verdicts ++ (List.range x.verdicts.length).flatMap fun i =>
    if x.verdicts[i]! = (2 : Fin 256) then x.seeds[i]! ++ x.complaints[i]! else [])

/-! ## Rounds 5 to 7 -/

structure DealEchoed where (session : Session) (held : Held) (counted : List ℕ) (deal : Bytes)
/-- The request holds the salt, then T or more counted dealers. -/
def Checked.echo (x : Checked) (req : Bytes) : Except Abort (DealEchoed × Bytes) := do
  x.session.on g
  let S := numbers (req.drop 32)
  if req.length < 32 then .error .Malformed
  else if S.length < g.s.t ∨ ¬ g.s.Rising S ∨ ∃ i ∈ S, x.held.low[i - 1]! = [] then .error .Dealers else
  let d := dealDig O x.session.sid req (S.flatMap fun i => x.held.headers[i - 1]!)
  pure (⟨x.session, x.held, S, d⟩, x.held.links.echo O d)
structure Spared where (earlier : DealEchoed) (sorted : List Sorted) (base : List ℕ)
/-- The values at X = j of all columns of this party, from its points of the dealers of the base. -/
def DealEchoed.column (x : DealEchoed) (base : List ℕ) (j : ℕ) : Vals :=
  blend (rowsAt x.held.low base) (lagrange (points base) j) (x.session.shape.locksAt g) (36 * x.session.shape.views)
/-- The same under the pad of the link to j, with a tag, or nothing for this party and for the base. -/
def DealEchoed.covered (x : DealEchoed) (base : List ℕ) (j : ℕ) : Bytes :=
  let k := x.held.links.out[j - 1]!; let v := x.column g base j
  let y := pack (addVals v (columnPad O k v.length))
  if j = x.session.me ∨ j ∈ base then [] else y ++ stamp O k y
/-- The reply holds the shares that open the spares, then two sums for each dealer. The step also gives one string of columns
for each party. -/
def DealEchoed.spares (x : DealEchoed) (tags : Bytes) : Except Abort (Spared × Bytes × List Bytes) := do
  x.session.on g
  x.held.links.hold O g x.deal tags
  let sh := x.session.shape; let sorted := sortAll O g sh x.deal x.counted; let base := x.counted.take g.s.t
  let opens i := let low := x.held.low[i - 1]!; let spare := sorted[i - 1]!.spare
    seedsOf low spare ++ seedsOf (low.drop (sh.openingsAt g)) (spare.take (sh.keys * sh.spareKeys))
  let sums i := spotSums O g sh x.deal i (gather g x.held.high[i - 1]! sorted[i - 1]!.spare)
  pure (⟨x, sorted, base⟩, pack (x.counted.flatMap opens ++ x.counted.flatMap sums), g.s.parties.map (x.covered O g base))
/-- On request: for each listed dealer, all leaves, then salt and points of each spare. -/
def Spared.show (x : Spared) (dealers : Bytes) : Except Abort Bytes := do
  let e := x.earlier; let S := numbers dealers
  e.session.on g
  if ¬ g.s.Rising S ∨ ¬ S ⊆ e.counted then .error .Dealers else
  pure (S.flatMap fun i => let k := e.held.sieves[i - 1]!; let high := e.held.high[i - 1]!
    leaves O g e.session.shape k high ++ x.sorted[i - 1]!.spare.flatMap (salted O g k high))
/-- The passing dealers in the order in which they serve, the dealers of the keys, and for each key the sum of the bodies of
their kept lots. -/
structure Plan where (passing makers : List ℕ) (sums : List (Vec 6 Fq))
def readPlan (sh : Shape) (counted : List ℕ) (x : Bytes) : Except Abort Plan :=
  let a := 4416 * sh.keys; let K := numbers (cut x a (g.s.f + 1)); let P := numbers (x.drop (a + (g.s.f + 1)))
  if x.length < a + (g.s.f + 1) ∨ ∃ k < sh.keys, ∃ i < 1536, q ≤ field 23 (x.drop (4416 * k)) i then .error .Malformed
  else if g.s.Rising K ∧ P.Nodup ∧ P ⊆ counted ∧ K ⊆ P then .ok ⟨P, K, (List.range sh.keys).map fun k => bodyOf (x.drop (4416 * k))⟩
  else .error .Dealers
/-- The keys, if each opening holds values below q and gives its digest, and else the last dealer whose opening fails. The
openings go by key, then by maker. -/
def Plan.keys (π : Plan) (sid : Bytes) (sorted : List Sorted) (digests : List Bytes) (ops : Bytes) : Except ℕ Bytes :=
  let d := π.makers.length
  let i x := π.makers[x % d]!; let a x := sorted[i x - 1]!.keys[x / d]!
  let y x := commit O sid (i x) (a x) (cut ops (51 * x) 51)
  match ((List.range (π.sums.length * d)).filter fun x =>
    ¬ (SeedsFit (cut ops (51 * x) 51) ∧ cut digests[i x - 1]! (64 * a x) 64 = (y x).1)).getLast? with
  | some x => .error (i x)
  | none => .ok ((List.range π.sums.length).flatMap fun k =>
      (PK.of g.a (π.sums[k]! - ∑ j ∈ Finset.range d, (y (k * d + j)).2)).encode)
structure PlanEchoed where (earlier : Spared) (plan : Plan) (digest : Bytes)
def Spared.echo (x : Spared) (req : Bytes) : Except Abort (PlanEchoed × Bytes) := do
  let e := x.earlier
  e.session.on g
  let π ← readPlan g e.session.shape e.counted req
  pure (⟨x, π, planDig O e.deal req⟩, e.held.links.echo O (planDig O e.deal req))

/-! ## Rounds 8 and 9 -/

/-- The shares of keys and nonces, the values of the columns at the base, and the rows of a party of the base or else its own
column at its own point. -/
structure Opened where
  (session : Session) (links : Links) (digests : List Bytes) (sorted : List Sorted) (base : List ℕ) (plan : Plan)
  (digest : Bytes) (keys : Vals) (nonces columns rows : List Vals)
/-- The share of nonce v, the sum of the turned shares of its lots. -/
def PlanEchoed.nonce (x : PlanEchoed) (v : ℕ) : Vals := List.ofFn (∑ j ∈ Finset.range (g.s.f + 1),
  let e := place g x.earlier.sorted x.plan.passing v j
  rot (spin O x.digest v j) (vecAt x.earlier.earlier.held.high[e.1 - 1]! (g.s.width * e.2) g.s.groups))
/-- The reply holds the shares of the openings of the kept key lots, then those of the masters of all passing dealers. -/
def PlanEchoed.open (x : PlanEchoed) (tags : Bytes) : Except Abort (Opened × Bytes) := do
  let e := x.earlier.earlier; let s := e.session; let sh := s.shape; let h := e.held; let base := x.earlier.base
  s.on g
  h.links.hold O g x.digest tags
  let lot k i := x.earlier.sorted[i - 1]!.keys[k]!
  let keys := (List.range sh.keys).flatMap fun k =>
    List.ofFn (x.plan.makers.map fun i => vecAt h.high[i - 1]! (g.s.width * lot k i) g.s.groups).sum
  let ops := (List.range sh.keys).flatMap fun k => x.plan.makers.flatMap fun i => cut h.low[i - 1]! (sh.openingsAt g + 17 * lot k i) 17
  pure (⟨s, h.links, h.digests, x.earlier.sorted, base, x.plan, x.digest, keys,
      (List.range (sh.nonces g x.plan.passing.length)).map (x.nonce O g),
      g.s.parties.map fun i => if i ∈ base then cut h.low[i - 1]! (sh.locksAt g) (36 * sh.views) else [],
      if s.me ∈ base then h.rows else [e.column g base s.me]⟩,
    pack (ops ++ x.plan.passing.flatMap fun i => cut h.low[i - 1]! (sh.masterAt g) 17))
/-- The senders whose folded values y lie on one polynomial of degree f. The decoder reads them less the polynomial through the
first f + 1. -/
def sift (S : List ℕ) (y : ℕ → Fq) : List ℕ :=
  let e (l : ℕ) := y l - inner (lagrange (points (S.take (g.s.f + 1))) l) (S.map y)
  match nearest S (S.map e) g.s.f with
  | some p => S.filter fun l => p.eval (l : Fq) = e l
  | none => []
/-- The table of a session, which the reader tests. -/
def tableFrom (sh : Shape) (plan keys : Bytes) (base : List ℕ) (entries : Bytes) : Except Abort Table :=
  readTable O g.s (plan ++ (sh.terms keys).bytes ++ byteList base ++ entries)
/-- The table, the bytes of the holding and the body of the vouch. -/
structure Finished where (table : Table) (holding body : Bytes)
namespace Opened
variable (x : Opened)
/-- The values that l sent, without their pad, or nothing if the tag fails. -/
def uncover (l : ℕ) (column : Bytes) : Vals :=
  let e := column.length - 32; let k := x.links.back[l - 1]!
  if column.drop e ≠ stamp O k (column.take e) then [] else
  match readVals (column.take e) (36 * x.session.shape.views) with
  | .ok v => subVals v (columnPad O k v.length)
  | .error _ => []
/-- The rows of a party outside the base: the polynomials of degree f that fit 2f + 1 senders under two folds. -/
def decodeRows (columns : List Bytes) (seed : Bytes) : Except Abort (List Vals) :=
  let f := g.s.f; let len := 36 * x.session.shape.views
  let sent l := if l = x.session.me then x.rows[0]! else
    if l ≤ columns.length ∧ x.links.heard[l - 1]! = true then x.uncover O l columns[l - 1]! else []
  let w := coins O seed (2 * len)
  let fold r (S : List ℕ) := if 2 * f < S.length then sift g S fun l => inner (sent l) (w.drop (len * r)) else S
  let S := fold 1 (fold 0 (g.s.parties.filter (sent · ≠ [])))
  if S.length ≤ 2 * f then .error .Columns else .ok (coefficients ((S.take (f + 1)).map sent) (points (S.take (f + 1))) 0 len)
variable [Lock]
/-- The record of the view at place p: four rows, four columns and the share of its nonce. -/
def record (rows : List Vals) (p nonce : ℕ) : Bytes :=
  encs ((List.range 4).flatMap fun k => rows.map (ofVals · (36 * p + 9 * k))) ++
    encs ((List.range 4).flatMap fun k => (rowsAt x.columns x.base).map (ofVals · (36 * p + 9 * k))) ++
    pack (if nonce = noNonce then .replicate g.s.width 0 else x.nonces[nonce]!)
/-- The request holds the openings of the kept key lots and the entries. columns holds what each party sent in round 6. -/
def vouch (req : Bytes) (columns : List Bytes) (seed lasting : Bytes) : Except Abort Finished := do
  let s := x.session; let a := 51 * s.shape.keys * x.plan.makers.length
  s.on g
  if req.length ≠ a + 774 * s.shape.views then .error .Malformed else
  let keys ← (x.plan.keys O g s.sid x.sorted x.digests req).mapError fun _ => .Opening
  let T ← tableFrom O g s.shape x.digest keys x.base (req.drop a)
  if ∃ v < s.shape.views, (T.entry v).nonce ≠ noNonce ∧ x.nonces.length ≤ (T.entry v).nonce then .error .Nonces else
  let own := onceSeed O seed lasting T.tab s.me
  let rows ← if x.columns[s.me - 1]! = [] then x.decodeRows O g columns own else pure x.rows
  pure ⟨T, holdingHead s.me T.tab own x.keys ++ (List.range s.shape.views).flatMap fun v => x.record g rows v (T.entry v).nonce,
    vouchBody g.m T.tab T.terms⟩
end Opened

end Refine.Freshet.Prepare
