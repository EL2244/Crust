import Refine.RangeKeys.Statement.Values
import Refine.Mldsa.Abs
/-!
# Range keys on bytes: the steps of a party and of the verifier

One function for each step, from the state and the incoming bytes to the next state and the reply, or to the kind of
refusal. Tests come in the order of the code.
-/
noncomputable section
namespace Refine.RangeKeys.Spec
open Common Rust Classical
open Refine.Nilas (label first field byteList)
abbrev Terms := Nilas.Terms
variable (O : Oracles) (g : Group)

/-! ## Identity keys, links and sessions -/

structure Identity where (set : ℕ) (pub sec : Bytes)
def Identity.sign (id : Identity) (ctx : String) (m rnd : Bytes) : Except Abort Bytes :=
  match O.sign id.set id.sec (Nilas.formatted (label ctx) m) (fix 32 rnd) with
  | some σ => .ok σ
  | none => .error .Identity
/-- The one-time key of ML-DSA-87 that seals a header. -/
def oneTime (seed : Bytes) : Except Abort Identity :=
  match O.keygen 87 (fix 32 seed) with
  | some k => .ok ⟨87, k.1, k.2⟩
  | none => .error .Identity
def keyDig (k : Bytes) : Bytes := dig O "range-keys/ek" k
/-- What a party signs at Join: the digests of its keys, for this session. -/
def joinDig (sid : Bytes) (l : ℕ) (keys : Bytes) : Bytes := dig O "range-keys/join" (sid ++ le 1 l ++ keys)
def headerDig (sid : Bytes) (i : ℕ) (header : Bytes) : Bytes := dig O "range-keys/header" (sid ++ le 1 i ++ header)
def stream (sid : Bytes) (i l : ℕ) (secret : Bytes) (n : ℕ) : Vals :=
  vals O "range-keys/stream" (sid ++ le 1 i ++ le 1 l ++ secret) 0 n
def tagKey (sid : Bytes) (i l : ℕ) (secret : Bytes) : Bytes := short O "range-keys/tagkey" (sid ++ le 1 i ++ le 1 l ++ secret)
def tag (key : Bytes) (i l : ℕ) (d : Bytes) : Bytes := short O "range-keys/tag" (key ++ le 1 i ++ le 1 l ++ d)

/-- The tag keys of one party: for the tags that it sends, and for those that it hears. -/
structure Links where (me : ℕ) (out back : List Bytes) (heard : List Bool)
/-- One tag for each party, with zeros at the own place. -/
def Links.echo (k : Links) (d : Bytes) : Bytes :=
  (List.range k.out.length).flatMap fun j => if j + 1 = k.me then zeros 32 else tag O k.out[j]! k.me (j + 1) d
/-- The tag at place j counts: its sender is another party whose dealing passed, and the tag is right. -/
def Links.Counts (k : Links) (d tags : Bytes) (j : ℕ) : Prop :=
  j + 1 ≠ k.me ∧ k.heard[j]! = true ∧ cut tags (32 * j) 32 = tag O k.back[j]! (j + 1) k.me d
def Links.hold (k : Links) (d tags : Bytes) : Except Abort Unit :=
  if tags.length ≠ 32 * g.n then .error .Malformed
  else if g.quorum ≤ 1 + ((Finset.range g.n).filter (k.Counts O d tags)).card then .ok () else .error .Quorum
structure Session where (group : Bytes) (shape : Shape) (terms : Terms) (sid : Bytes) (links : Links)
def Session.on (s : Session) : Except Abort Unit := if s.group = g.mark then .ok () else .error .List

/-! ## Rounds 1 and 2: hello and join -/

structure Greeted where (group : Bytes) (me : ℕ) (life once : Bytes)
/-- The reply is the life of the process, the digest of its one-time key. -/
def hello (me : ℕ) (seed lasting : Bytes) : Except Abort (Greeted × Bytes) :=
  if ¬ (1 ≤ me ∧ me ≤ g.n) then .error .Identity else do
    let once := short O "range-keys/once" (seed ++ lasting ++ g.h ++ le 1 me)
    let k ← oneTime O once
    pure (⟨g.mark, me, keyDig O k.pub, once⟩, keyDig O k.pub)
def sessionId (sh : Shape) (τ : Terms) (lives : Bytes) : Bytes := 
  dig O "range-keys/session" (g.mark ++ g.rule ++ sh.bytes ++ lives ++ τ.bytes)
structure Joined where
  (group : Bytes) (me : ℕ) (shape : Shape) (terms : Terms) (sid lives once : Bytes) (seeds : List Bytes) (keys : Bytes)
/-- To give the shape and the terms is to approve them. -/
def Greeted.join (x : Greeted) (id : Identity) (sh : Shape) (τ : Terms) (lives seed lasting rnd : Bytes) :
    Except Abort (Joined × Bytes) :=
  let me := x.me
  if x.group ≠ g.mark then .error .List
  else if g.key me ≠ id.pub then .error .Identity
  else if lives.length ≠ 64 * g.n ∨ ¬ sh.Fits g then .error .Malformed
  else if ¬ g.Allows τ then .error .Terms
  else if cut lives (64 * (me - 1)) 64 ≠ x.life then .error .Life else do
    let sid := sessionId O g sh τ lives
    let seeds := g.parties.map fun i => dig O "range-keys/kem" (seed ++ lasting ++ sid ++ le 1 me ++ le 1 i)
    let ek i := O.kemKey seeds[i - 1]!
    let keys := g.parties.flatMap fun i => if i = me then zeros 64 else keyDig O (ek i)
    let σ ← id.sign O "range-keys/join" (joinDig O sid me keys) rnd
    pure (⟨x.group, me, sh, τ, sid, lives, x.once, seeds, keys⟩, (g.parties.filter (· ≠ me)).flatMap ek ++ σ)

/-! ## Round 3: deal -/

/-- The bytes by which a request shows one other party: its digests, its key for the dealer and its signature. -/
def cardLen : ℕ := 64 * g.n + 1568 + g.sigLen
/-- The other parties whose flag is set. -/
def others (me : ℕ) (flags : Bytes) : List ℕ := g.parties.filter fun l => l ≠ me ∧ flags[l - 1]! = 1
/-- Party l signed the part of its join that dealer i is shown, for this session. -/
def JoinedBy (sid : Bytes) (i l : ℕ) (part : Bytes) : Prop :=
  cut part (64 * (i - 1)) 64 = keyDig O (cut part (64 * g.n) 1568) ∧
    g.Signed O l "range-keys/join" (joinDig O sid l (part.take (64 * g.n))) (part.drop (64 * g.n + 1568))
def Joined.admit (x : Joined) (req : Bytes) : Except Abort (List ℕ) :=
  let P := others g x.me req
  if x.group ≠ g.mark then .error .List
  else if ¬ g.Flagged req then .error .Malformed
  else if P.length + 1 < g.quorum then .error .Life
  else if req.length ≠ g.n + cardLen g * P.length then .error .Malformed
  else if ∀ j < P.length, JoinedBy O g x.sid x.me P[j]! (cut req (g.n + cardLen g * j) (cardLen g)) then .ok P
  else .error .Join
/-- The key that party l shows to the dealer. -/
def keyFor (P : List ℕ) (parts : Bytes) (l : ℕ) : Bytes := cut parts (cardLen g * P.idxOf l + 64 * g.n) 1568
/-- The ciphertext and secret for party l. An absent party gets no ciphertext, and its secret is the coins. -/
def sealFor (P : List ℕ) (parts coins : Bytes) (l : ℕ) : Option (Bytes × Bytes) :=
  let r := cut coins (32 * (l - 1)) 32
  if l ∈ P then O.encaps (keyFor g P parts l) r else some ([], r)
def sealAll (P : List ℕ) (parts coins : Bytes) : Except Abort (List (Bytes × Bytes)) :=
  if ∀ l ∈ P, (sealFor O g P parts coins l).isSome then .ok (g.parties.map fun l => (sealFor O g P parts coins l).getD ([], []))
  else .error .Join
/-- The weights of the degree test, from the part of the header before the scores. -/
def testWeights (sh : Shape) (sid : Bytes) (i : ℕ) (front : Bytes) : Vals :=
  vals O "range-keys/weights" (dig O "range-keys/core" (sid ++ le 1 i ++ front)) 0 (8 * (1314 + sh.lots g))
/-- What receiver l gets alone: the ciphertext, and its points less its stream unless the stream is its points. -/
def parcel (sid : Bytes) (i : ℕ) (rows : List Vals) (l : ℕ) (ct secret : Bytes) : Bytes :=
  if g.Streams i l then ct else ct ++ pack (subVals (pointsAt g i rows l) (stream O sid i l secret rows[0]!.length))

/-- The digest of the key that the dealer used for a receiver, given by its digest, and of the parcel. -/
def leaf (key pc : Bytes) : Bytes := dig O "range-keys/leaf" (key ++ pc)

/-- One dealing: the lots, the ciphertexts with their secrets, the digests of the receivers' keys, and the rows at the base. -/
structure Dealing where (lots : List Lot) (keys : List (Bytes × Bytes)) (eks : List Bytes) (rows : List Vals)
/-- The lots from fresh values, which hold a seed for each lot and then the masks. -/
def formLots (sh : Shape) (sid : Bytes) (i : ℕ) (fresh : Vals) : List Lot :=
  (List.range (sh.lots g)).map fun a => form O g sh sid i a (cut fresh (17 * a) 17)
/-- The values at zero, then the streams of the f parties that follow the dealer. -/
def baseRows (sid : Bytes) (i : ℕ) (v : Vals) (keys : List (Bytes × Bytes)) : List Vals :=
  v :: (g.base i).tail.map fun l => stream O sid i l keys[l - 1]!.2 v.length
/-- All coins of a dealing come from the seed and the bytes that follow it. -/
def dealing (sh : Shape) (sid : Bytes) (i : ℕ) (P : List ℕ) (parts seed rest : Bytes) : Except Abort Dealing := do
  let x := seed ++ rest
  let keys ← sealAll O g P parts (first (O.g (label "range-keys/dealer") x) (32 * g.n))
  let fresh := vals O "range-keys/dealer" x (32 * g.n) (17 * sh.lots g + 8)
  let lots := formLots O g sh sid i fresh
  pure ⟨lots, keys, g.parties.map fun l => if l ∈ P then keyDig O (keyFor g P parts l) else zeros 64, baseRows O g sid i
    (lots.flatMap (·.values) ++ cut fresh (17 * sh.lots g) 8) keys⟩
namespace Dealing
variable (d : Dealing) (sh : Shape) (sid : Bytes) (i : ℕ)
def cms : Bytes := d.lots.flatMap (·.cm)
def bodies : Bytes := d.lots.flatMap (·.body)
/-- The parcel for l, which is empty for the dealer and for absent parties. -/
def sent (l : ℕ) : Bytes := if d.keys[l - 1]!.1 = [] then [] else parcel O g sid i d.rows l d.keys[l - 1]!.1 d.keys[l - 1]!.2
def front : Bytes := dig O "range-keys/digests" d.cms ++ dig O "range-keys/bodies" d.bodies ++
  g.parties.flatMap fun l => if d.keys[l - 1]!.1 = [] then zeros 64 else leaf O d.eks[l - 1]! (d.sent O g sid i l)
def header : Bytes := d.front O g sid i ++
  pack (d.rows.flatMap fun row => scores row (sh.lots g) (testWeights O g sh sid i (d.front O g sid i)))
end Dealing

/-- What a party holds of all dealings. Points are empty unless they passed. -/
structure Holdings where (points : List Vals) (digests headers : List Bytes)
structure Dealt where (session : Session) (seeds : List Bytes) (keys : Bytes) (once : List Bytes) (held : Holdings)
/-- What the dealer keeps: its tag keys, the lives that joins back, and its own points, digests and header. -/
def Joined.close (x : Joined) (P : List ℕ) (keys : List (Bytes × Bytes)) (own : Vals) (cms header : Bytes) : Dealt :=
  let me := x.me
  ⟨⟨x.group, x.shape, x.terms, x.sid, me, g.parties.map fun l => tagKey O x.sid me l keys[l - 1]!.2,
      g.parties.map fun l => tagKey O x.sid me l keys[l - 1]!.2, .replicate g.n false⟩, x.seeds, x.keys,
    g.parties.map fun l => if l ∈ P then cut x.lives (64 * (l - 1)) 64 else zeros 64,
    (List.replicate g.n []).set (me - 1) own, (List.replicate g.n []).set (me - 1) cms,
    (List.replicate g.n (zeros 64)).set (me - 1) (headerDig O x.sid me header)⟩
def Joined.rest (x : Joined) (lasting req : Bytes) : Bytes := lasting ++ x.sid ++ le 1 x.me ++ req
def Joined.deal (x : Joined) (req seed lasting rnd : Bytes) : Except Abort (Dealt × Bytes) := do
  let P ← x.admit O g req
  let d ← dealing O g x.shape x.sid x.me P (req.drop g.n) seed (x.rest lasting req)
  let header := d.header O g x.shape x.sid x.me
  let once ← oneTime O x.once
  let σ ← once.sign O "range-keys/deal" (headerDig O x.sid x.me header) rnd
  pure (x.close O g P d.keys (pointsAt g x.me d.rows x.me) d.cms header,
    header ++ once.pub ++ σ ++ d.cms ++ d.bodies ++ g.parties.flatMap (d.sent O g x.sid x.me))

/-! ## Round 4: check -/

def parcelLen (sh : Shape) (i l : ℕ) : ℕ := if g.Streams i l then 1568 else 1568 + packedLen (sh.values g)
/-- The bytes by which a request shows the dealing of i to l: header, seal, digests and parcel. -/
def shownLen (sh : Shape) (i l : ℕ) : ℕ := g.headerLen + 7219 + 64 * sh.lots g + parcelLen g sh i l
/-- The one-time key with the digest once signed the header. -/
def Sealed (sid : Bytes) (i : ℕ) (once header sl : Bytes) : Prop :=
  once = keyDig O (sl.take 2592) ∧
    O.verify 87 (sl.take 2592) (Nilas.formatted (label "range-keys/deal") (headerDig O sid i header)) (sl.drop 2592) = true
def Authentic (sid : Bytes) (i l : ℕ) (once key header sl cms pc : Bytes) : Prop :=
  header.take 64 = dig O "range-keys/digests" cms ∧ cut header (128 + 64 * (l - 1)) 64 = leaf O key pc ∧
    Sealed O sid i once header sl
/-- The values at l of the polynomials that the scores in the header fix. -/
def claimed (i l : ℕ) (header : Bytes) : Except Abort Vals := do
  let v ← unpack (header.drop (128 + 64 * g.n)) (8 * (g.f + 1))
  pure (blend ((List.range (g.f + 1)).map fun j => cut v (8 * j) 8) (lagrange (points (g.base i)) l) 0 8)
/-- The points of l in the dealing of i, if they pass the degree test. -/
def receive (sh : Shape) (sid : Bytes) (i l : ℕ) (header pc secret : Bytes) : Except Abort Vals := do
  let expected ← claimed g i l header
  let s := stream O sid i l secret (sh.values g)
  let v ← if g.Streams i l then pure s else addVals s <$> unpack (pc.drop 1568) (sh.values g)
  if scores v (sh.lots g) (testWeights O g sh sid i (header.take (128 + 64 * g.n))) = expected then .ok v else .error .Dealers
/-- The verdict on a dealing. A good one comes with the points, the tag key, the digests and the header's digest. -/
inductive Verdict | good (v : Vals) (key cms header : Bytes) | missing | complaint
def Dealt.verdict (x : Dealt) (i : ℕ) (shown : Bytes) : Verdict :=
  let s := x.session; let me := s.links.me
  let a := g.headerLen; let b := a + 7219; let c := b + 64 * s.shape.lots g
  if ¬ Authentic O s.sid i me x.once[i - 1]! (cut x.keys (64 * (i - 1)) 64) (shown.take a) (cut shown a 7219)
    (cut shown b (c - b)) (shown.drop c) then .missing else
    let secret := O.decaps x.seeds[i - 1]! (cut shown c 1568)
    match receive O g s.shape s.sid i me (shown.take a) (shown.drop c) secret with
    | .ok v => .good v (tagKey O s.sid i me secret) (cut shown b (c - b)) (headerDig O s.sid i (shown.take a))
    | .error _ => .complaint
/-- The request flags the dealing of i. -/
def Dealt.Flags (x : Dealt) (req : Bytes) (i : ℕ) : Prop := i ≠ x.session.links.me ∧ req[i - 1]! = 1
/-- The place in the request at which the dealing of i would begin. -/
def Dealt.place (x : Dealt) (req : Bytes) (i : ℕ) : ℕ :=
  g.n + ∑ j ∈ Finset.Ico 1 i, if x.Flags req j then shownLen g x.session.shape j x.session.links.me else 0
def Dealt.verdicts (x : Dealt) (req : Bytes) (i : ℕ) : Verdict :=
  if x.Flags req i then x.verdict O g i (cut req (x.place g req i) (shownLen g x.session.shape i x.session.links.me))
  else .missing
structure Checked where (session : Session) (held : Holdings)
/-- A list with one entry for each party, changed at the dealers whose dealings are good. -/
def withGood {α : Type} [Inhabited α] (V : ℕ → Verdict) (old : List α) (new : Vals → Bytes → Bytes → Bytes → α) : List α :=
  g.parties.map fun i => match V i with | .good v k c h => new v k c h | _ => old[i - 1]!
/-- The state and the reply after the verdicts V: one byte for each dealer, then the seeds of the complaints. -/
def Dealt.settle (x : Dealt) (V : ℕ → Verdict) : Checked × Bytes :=
  let k := x.session.links
  let links := { k with back := withGood g V k.back fun _ key _ _ => key, heard := withGood g V k.heard fun _ _ _ _ => true }
  (⟨{ x.session with links }, withGood g V x.held.points fun v _ _ _ => v, withGood g V x.held.digests fun _ _ c _ => c,
      withGood g V x.held.headers fun _ _ _ h => h⟩,
    (g.parties.map fun i => if i = k.me then (0 : Fin 256) else match V i with | .good .. => 0 | .missing => 1 | .complaint => 2) ++
      g.parties.flatMap fun i => match V i with | .complaint => x.seeds[i - 1]! | _ => [])
def Dealt.check (x : Dealt) (req : Bytes) : Except Abort (Checked × Bytes) := do
  x.session.on g
  if ¬ g.Flagged req ∨ x.place g req (g.n + 1) ≠ req.length then .error .Malformed else pure (x.settle g (x.verdicts O g req))

/-! ## Rounds 5 to 9 -/

/-- Bytes as numbers of parties. -/
def numbers (x : Bytes) : List ℕ := x.map Fin.val
structure DealEchoed where (session : Session) (held : Holdings) (counted : List ℕ) (deal : Bytes)
def Checked.echo (x : Checked) (req : Bytes) : Except Abort (DealEchoed × Bytes) := do
  x.session.on g
  let S := numbers (req.drop 32)
  if req.length < 32 then .error .Malformed
  else if S.length < g.f + 1 ∨ ¬ g.Rising S ∨ ∃ i ∈ S, x.held.points[i - 1]! = [] then .error .Dealers else
  let d := dig O "range-keys/deal" (x.session.sid ++ req ++ S.flatMap fun i => x.held.headers[i - 1]!)
  pure (⟨x.session, x.held, S, d⟩, x.session.links.echo O d)
/-- What round 6 opens for one dealer: the seeds of its spares, then two weighted sums of the rest. -/
def spotValues (sh : Shape) (deal : Bytes) (i : ℕ) (v : Vals) : Vals :=
  let spare := (sort O g sh deal i).spare
  let w := vals O "range-keys/spot" (deal ++ le 1 i) 0 (2 * (1314 + spare.length))
  (spare.flatMap fun a => cut v (1314 * a) 17) ++ (List.range 2).map fun r => score v spare 17 w r
def DealEchoed.spares (x : DealEchoed) (tags : Bytes) : Except Abort (DealEchoed × Bytes) := do
  x.session.on g
  x.session.links.hold O g x.deal tags
  pure (x, pack (x.counted.flatMap fun i => spotValues O g x.session.shape x.deal i x.held.points[i - 1]!))
/-- The passing dealers in the order in which they serve, the dealers of the key, the sum of the bodies of their kept key
lots, and for each nonce 32 bytes that fix the sum of its bodies. -/
structure Plan where (passing makers : List ℕ) (sum : Vec 6 Fq) (marks : Bytes)
def readPlan (sh : Shape) (counted : List ℕ) (x : Bytes) : Except Abort Plan :=
  let a := 4416 + (g.f + 1); let p := x[a]!.val
  let K := numbers (cut x 4416 (g.f + 1)); let P := numbers (cut x (a + 1) p)
  if x.length ≠ a + 1 + p + 32 * sh.usable g p ∨ ¬ ∀ i < 1536, field 23 x i < q then .error .Malformed
  else if g.Rising K ∧ P.Nodup ∧ (∀ i ∈ K, i ∈ P) ∧ ∀ i ∈ P, i ∈ counted then .ok ⟨P, K, bodyOf x, x.drop (a + 1 + p)⟩
  else .error .Dealers
structure PlanEchoed where (earlier : DealEchoed) (plan : Plan) (digest : Bytes)
def DealEchoed.echo (x : DealEchoed) (req : Bytes) : Except Abort (PlanEchoed × Bytes) := do
  x.session.on g
  let π ← readPlan g x.session.shape x.counted req
  let d := dig O "range-keys/plan" (x.deal ++ req)
  pure (⟨x, π, d⟩, x.session.links.echo O d)

/-- A party's part of one nonce. -/
structure Nonce where (stage : range_keys.signer.Stage) (share openings : Vals) (digests mark request mu sum : Bytes)
instance : Inhabited Nonce := ⟨⟨.Fresh, [], [], [], [], [], [], []⟩⟩
/-- The party's shares of the listed lots: the sum of the vectors, the openings and the digests. -/
def Holdings.gather (h : Holdings) (lots : List (ℕ × ℕ)) : Vals × Vals × Bytes :=
  ((List.range 1280).map fun k => (lots.map fun e => (h.points[e.1 - 1]!)[1314 * e.2 + 34 + k]!).sum,
    lots.flatMap fun e => cut h.points[e.1 - 1]! (1314 * e.2 + 17) 17, lots.flatMap fun e => cut h.digests[e.1 - 1]! (64 * e.2) 64)
def Holdings.nonce (h : Holdings) (y : Layout) (marks : Bytes) (v : ℕ) : Nonce :=
  let t := h.gather ((List.range (g.f + 1)).map (y.place v))
  ⟨.Fresh, t.1, t.2.1, dig O "range-keys/group" t.2.2, cut marks (32 * v) 32, zeros 64, zeros 64, []⟩
structure KeyOpened where
  (session : Session) (plan : Plan) (digest : Bytes) (lots : List ℕ) (digests : Bytes) (share : Vals) (layout : Layout)
  (nonces : List Nonce)
def PlanEchoed.open (x : PlanEchoed) (tags : Bytes) : Except Abort (KeyOpened × Bytes) := do
  let e := x.earlier; let s := e.session
  s.on g
  s.links.hold O g x.digest tags
  let lots := x.plan.makers.map fun i => (sort O g s.shape e.deal i).key
  let t := e.held.gather (x.plan.makers.zip lots)
  let y := layout O g s.shape e.deal x.plan.passing
  pure (⟨s, x.plan, x.digest, lots, t.2.2, t.1, y, (List.range y.nonces).map (e.held.nonce O g y x.plan.marks)⟩,
    pack t.2.1)
structure Signer where
  (session : Session) (plan pk tr : Bytes) (share : Vec 5 Fq) (layout : Layout) (nonces : List Nonce) (ledger : Fin 128 → ℕ)
/-- The string for which a party vouches. -/
def statement (pk : Bytes) (τ : Terms) : Bytes := g.h ++ pk ++ τ.bytes
def KeyOpened.vouch (x : KeyOpened) (id : Identity) (ops rnd : Bytes) : Except Abort (Signer × Bytes) := do
  x.session.on g
  if g.key x.session.links.me ≠ id.pub then .error .Identity else
  let t ← openKey O x.session.sid x.plan.makers x.lots x.digests ops x.plan.sum
  let pk := (PK.of g.a t).encode
  let σ ← id.sign O "range-keys/vouch" (statement g pk x.session.terms) rnd
  pure (⟨x.session, x.digest, pk, take 64 (O.h pk), vec5 x.share, x.layout, x.nonces, 0⟩, σ)

/-! ## Signing -/

def index (req : Bytes) : Except Abort ℕ := if req.length < 4 then .error .Malformed else .ok (number (req.take 4))
def Signer.stage (x : Signer) (v : ℕ) : Except Abort range_keys.signer.Stage :=
  if v < x.nonces.length then .ok x.nonces[v]!.stage else .error .Index
def Signer.put (x : Signer) (v : ℕ) (e : Nonce) : Signer := { x with nonces := x.nonces.set v e }
/-- A step that may refuse after it has changed the state. -/
abbrev Step (α : Type) := ExceptT Abort (StateM Signer) α
/-- A test that reads no state. -/
def need {α : Type} (r : Except Abort α) : Step α := fun x => (r, x)
/-- Round 1. To give the context and the message is to approve them for the index u. A repeat of the echoed request gets
the same tags. -/
def echo (req : Bytes) (u : ℕ) (ctx M : Bytes) : Step Bytes := fun x =>
  let r : Except Abort ℕ := do
    x.session.on g
    let v ← index req
    if req.length ≠ 4 + 192 * g.b then .error .Malformed else
    if v ≠ u ∨ x.nonces.length ≤ v then .error .Index else
    if short O "range-keys/mark" (req.drop 4) ≠ x.nonces[v]!.mark then .error .Sum else
    if 255 < ctx.length then .error .Malformed else pure v
  match r with
  | .error k => (.error k, x)
  | .ok v =>
    let mu := take 64 (O.h (x.tr ++ Nilas.formatted ctx M))
    let d := dig O "range-keys/request" (x.plan ++ mu ++ req)
    if x.nonces[v]!.stage = .Fresh then
      (.ok (x.session.links.echo O d), x.put v { x.nonces[v]! with stage := .Echoed, request := d, mu, sum := req.drop 4 })
    else if d ≠ x.nonces[v]!.request then (.error .Index, x) else (.ok (x.session.links.echo O d), x)
/-- Passes if the party holds the request for v, now or by these tags. -/
def hold (v : ℕ) (tags : Bytes) : Step Unit := fun x =>
  match x.stage v with
  | .error k => (.error k, x)
  | .ok .Fresh => (.error .Index, x)
  | .ok .Echoed => match x.session.links.hold O g x.nonces[v]!.request tags with
    | .error k => (.error k, x)
    | .ok () => (.ok (), x.put v { x.nonces[v]! with stage := .Held })
  | .ok _ => (.ok (), x)
/-- Round 2. The reply holds the shares of the openings. -/
def «open» (req : Bytes) : Step Bytes := do
  need ((← get).session.on g)
  let v ← need (index req)
  hold O g v (req.drop 4)
  pure (pack (← get).nonces[v]!.openings)
/-- Computes the challenge of a held nonce, charges it, and turns the share of the nonce into that of the response. -/
def charge (v : ℕ) (ops : Bytes) : Step Unit := fun x =>
  let e := x.nonces[v]!
  let y := x.layout.opened O x.session.sid v ops (padFrom g.b e.sum)
  let c := (challenge O g e.mu y.2).2
  if ¬ (SeedsFit ops ∧ dig O "range-keys/group" y.1 = e.digests) then (.error .Opening, x)
  else if ¬ ∀ j, x.ledger j + ShortLived.charge c j ≤ g.row.budget.val * 2 ^ 32 then (.error .Budget, x)
  else (.ok (), { x.put v { e with stage := .Charged, share := List.ofFn (vec5 e.share + scale c x.share), sum := [] } with
    ledger := x.ledger + ShortLived.charge c })
/-- The lower indexes whose challenge is not charged. -/
def Signer.unknown (x : Signer) (v : ℕ) : ℕ := ((Finset.range v).filter fun u => x.nonces[u]!.stage ≠ .Charged).card
/-- Round 3. The reply is the share of the response, or empty if none is wanted. -/
def answer (req : Bytes) : Step Bytes := do
  need ((← get).session.on g)
  let v ← need (index req)
  let e := 5 + 51 * (g.f + 1)
  need (if (req.length ≠ e ∧ req.length ≠ e + 32 * g.n) ∨ 1 < req[4]!.val then .error .Malformed else .ok ())
  hold O g v (req.drop e)
  if (← get).nonces[v]!.stage = .Held then charge O g v (cut req 5 (e - 5)) else pure ()
  let x ← get
  need (if req[4]! ≠ 1 then .ok []
    else if (g.row.budget.val * 2 ^ 32 - Finset.univ.sup x.ledger) / 2 ^ 32 < 2402 * x.unknown v then .error .Budget
    else .ok (pack x.nonces[v]!.share))
/-- Wipes the share of the response of a charged nonce. The shares of the openings stay. -/
def Signer.forget (x : Signer) (v : ℕ) : Signer :=
  if v < x.nonces.length ∧ x.nonces[v]!.stage = .Charged then x.put v { x.nonces[v]! with share := [] } else x

/-! ## The card -/

/-- Terms from place a, and the place after them. -/
def readTerms (x : Bytes) (a : ℕ) : Except Abort (Terms × ℕ) :=
  let e := a + 17 + x[a + 16]!.val
  if x.length < a + 17 ∨ x.length < e then .error .Malformed
  else .ok (⟨number (cut x a 8), number (cut x (a + 8) 8), cut x (a + 17) (e - (a + 17))⟩, e)
/-- ExpandA ends within the bound of the code on the seed of this key. -/
def Expands (pk : Bytes) : Prop :=
  (Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (Fips204.pkDecode Fips204.ml65 pk).1).isSome
/-- A card is the key, the terms, f + 1 rising numbers of parties and their signatures. The key begins with the seed of the
group's matrix. -/
def checkCard (x : Bytes) : Except Abort (Bytes × Terms) :=
  if x.length < 1952 then .error .Malformed else do
    let (τ, a) ← readTerms x 1952
    let d := g.f + 1; let S := numbers (cut x a d); let pk := x.take 1952
    if x.length ≠ a + d * (1 + g.sigLen) ∨ ¬ g.Rising S then .error .Malformed
    else if ¬ g.Allows τ then .error .Terms
    else if x.take 32 ≠ List.ofFn g.a.1 then .error .List
    else if (∀ j < d, g.Signed O S[j]! "range-keys/vouch" (statement g pk τ) (cut x (a + d + g.sigLen * j) g.sigLen)) ∧
      Expands pk then .ok (pk, τ) else .error .Vouch

end Refine.RangeKeys.Spec
