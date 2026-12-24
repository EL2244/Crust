import Refine.Freshet.Statement.Prepare.Ends
import Refine.Freshet.Proof.Bridge.Sharing
import Refine.Freshet.Proof.Bridge.Layout
import Refine.RangeKeys.Proof.Honest.Plan
/-! # The values of an honest preparation, and the facts that join them -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical Polynomial
open Refine.RangeKeys.Spec (Vals cut zeros pack seedBytes shuffled bodyOf blend lagrange points)
open Refine.RangeKeys.Honest (Curve)
open Refine.Nilas (label byteList bodyBytes)

structure Run where
  (O : Oracles) (g : Group) (S : List ℕ) (sh : Shape) (lasting : ℕ → Bytes) (seed : ℕ → ℕ → Bytes) (salt : Bytes)
  (sign : ℕ → Bytes → Bytes) (shifts count : ℕ)

namespace Run
variable (R : Run)
/-- One value for each party: x for those of T, and else z. -/
def on {α : Type} (T : List ℕ) (x : ℕ → α) (z : α) : List α := R.g.s.parties.map fun l => if l ∈ T then x l else z
def all (x : ℕ → Bytes) : List Bytes := R.on R.S x []

/-! ## Rounds 1 to 3 -/
def onceSeed (l : ℕ) : Bytes := Prepare.onceSeed R.O (R.seed l 1) (R.lasting l) R.g.m.hash l
def onceKey (l : ℕ) : Option (Bytes × Bytes) := R.O.keygen 87 (fix 32 (R.onceSeed l))
def once (l : ℕ) : Bytes × Bytes := (R.onceKey l).getD ([], [])
def life (l : ℕ) : Bytes := keyDig R.O (R.once l).1
def greeted (l : ℕ) : Greeted := ⟨R.g.mark, l, R.life l, R.onceSeed l⟩
def lives : Bytes := Prepare.lives R.g (R.all R.life)
def sid : Bytes := sessionId R.O R.g.mark R.lives R.sh
def session (l : ℕ) : Session := ⟨R.g.mark, l, R.sh, R.sid⟩
def seeds (l : ℕ) : List Bytes :=
  R.g.s.parties.map fun i => bytesG R.O "freshet/kem" (R.seed l 2 ++ R.lasting l ++ R.sid ++ le 1 l ++ le 1 i) 64
/-- The key that party l makes for dealer i. -/
def ek (l i : ℕ) : Bytes := R.O.kemKey (R.seeds l)[i - 1]!
def keys (l : ℕ) : Bytes := R.g.s.parties.flatMap fun i => if i = l then zeros 64 else keyDig R.O (R.ek l i)
def joined (l : ℕ) : Joined := ⟨R.session l, R.lives, R.onceSeed l, R.seeds l, R.keys l⟩
def joinKeys (l : ℕ) : Bytes := (R.g.s.parties.filter (· ≠ l)).flatMap (R.ek l)
def joinBody (l : ℕ) : Bytes := Prepare.joinBody R.O R.sid l (R.keys l)
def joinSig (l : ℕ) : Bytes := R.sign l (R.joinBody l)
def opened : Checking :=
  ⟨R.sh, R.sid, R.lives, R.all R.keys, .replicate R.g.s.n [], .replicate R.g.s.n [], .replicate R.g.s.n false, []⟩
def rest (i : ℕ) : List ℕ := R.S.filter (· ≠ i)
def invite (i : ℕ) : Bytes := R.on R.S (fun _ => 1) 0 ++ (R.rest i).flatMap fun l => R.keys l ++ R.ek l i ++ R.joinSig l
def input (i : ℕ) : Bytes := R.seed i 3 ++ R.lasting i ++ R.sid ++ bytesG R.O "freshet/request" (R.invite i) 64
def head (i : ℕ) : Bytes := bytesG R.O "freshet/dealer" (R.input i) (32 * (R.g.s.n + 1))
def coin (i l : ℕ) : Bytes := cut (R.head i) (32 * (l - 1)) 32
def capsule (i l : ℕ) : Bytes × Bytes := (R.O.encaps (R.ek l i) (R.coin i l)).getD ([], [])
/-- The secret from dealer i to party l. -/
def secret (i l : ℕ) : Bytes := if l ∈ R.rest i then (R.capsule i l).2 else R.coin i l
def capsules (i : ℕ) : Keys := ⟨R.on (R.rest i) (fun l => keyDig R.O (R.ek l i)) (zeros 64),
  R.on (R.rest i) (fun l => (R.capsule i l).1) [], R.g.s.parties.map (R.secret i)⟩
def fresh (i : ℕ) : Vals := valsG R.O "freshet/dealer" (R.input i) (32 * (R.g.s.n + 1)) (R.sh.fresh R.g)
def dealing (i : ℕ) : Dealing := (R.g.followers i).foldl (fun d l => d.addStream
  (stream R.O R.sid i l (R.capsules i).secrets[l - 1]! (R.sh.low R.g + R.sh.high R.g))) (Dealing.new R.O R.g R.sh R.sid i (R.fresh i))
def drawn (i : ℕ) : Drawn := ⟨R.joined i, R.rest i, R.capsules i, (R.head i).drop (32 * R.g.s.n), R.dealing i⟩
def lot (i a : ℕ) : Lot := form R.O R.g R.sh R.sid i a (seedBytes (cut (R.fresh i) (17 * a) 17))
/-- The points of l in the dealing of i. At l = 0 the low points are the dealt values. -/
def low (i l : ℕ) : Vals := (R.dealing i).lowAt R.g i l
def high (i l : ℕ) : Vals := (R.dealing i).highAt R.g i l
def header (i : ℕ) : Bytes := (R.drawn i).header R.O R.g
def digest (i : ℕ) : Bytes := headerDig R.O R.sid i (R.header i)
def sealSig (i : ℕ) : Option Bytes :=
  R.O.sign 87 (R.once i).2 (Nilas.formatted (label "freshet/deal") (R.digest i)) (fix 32 (R.drawn i).rnd)
def front (i : ℕ) : Bytes := R.header i ++ (R.once i).1 ++ (R.sealSig i).getD [] ++ (R.dealing i).digests
def parcel (i l : ℕ) : Bytes := (R.drawn i).parcel R.O R.g l
def deal (i : ℕ) : Deal := ⟨R.front i, (R.dealing i).back, R.g.s.parties.map (R.parcel i)⟩
def rows (l : ℕ) : List Vals := coefficients (R.dealing l).low (R.g.lowBase l) (R.sh.locksAt R.g) (36 * R.sh.views)
/-- What l holds once it has the dealings of T, its own among them. -/
def linksOn (T : List ℕ) (l : ℕ) : Links := ⟨l, R.g.s.parties.map fun j => link R.O R.sid l j (R.secret l j),
  R.on (T.filter (· ≠ l)) (fun i => link R.O R.sid i l (R.secret i l)) (zeros 98), R.on (T.filter (· ≠ l)) (fun _ => true) false⟩
def heldOn (T : List ℕ) (l : ℕ) : Held := ⟨R.on T (R.low · l) [], R.on T (R.high · l) [], R.on T (fun i => (R.dealing i).digests) [],
  R.on T R.digest (zeros 64), R.linksOn T l, R.on T (fun i => sieve R.O R.sid i l (R.secret i l)) (zeros 98), R.rows l⟩
def taken (T : List ℕ) (l : ℕ) : Dealt := ⟨R.session l, R.seeds l, R.keys l,
  R.on (R.rest l) (fun j => cut R.lives (64 * (j - 1)) 64) (zeros 64), R.heldOn T l, R.on T (fun _ => 0) 1, .replicate R.g.s.n []⟩

/-! ## Rounds 4 to 6 -/
def links (l : ℕ) : Links := R.linksOn R.S l
def held (l : ℕ) : Held := R.heldOn R.S l
/-- The coordinator once it has the dealings of T. -/
def checkingOn (T : List ℕ) : Checking := { R.opened with fronts := R.on T R.front [], backs := R.on T (fun i => (R.dealing i).back) [] }
def checking : Checking := R.checkingOn R.S
def verdicts : Bytes := R.on R.S (fun _ => 0) 1
def checked (l : ℕ) : Checked := ⟨R.session l, R.held l⟩
def dealReq : Bytes := R.salt ++ byteList R.S
def dealt : Bytes := dealDig R.O R.sid R.dealReq (R.S.flatMap R.digest)
def sorted : List Sorted := sortAll R.O R.g R.sh R.dealt R.S
def lots (i : ℕ) : Sorted := sort R.O R.g R.sh R.dealt i
def counted : Counted := ⟨R.checking, R.S, R.dealt, R.sorted⟩
def echoed (l : ℕ) : DealEchoed := ⟨R.session l, R.held l, R.S, R.dealt⟩
/-- The tags on the digest d that the coordinator relays to l. -/
def tags (d : Bytes) (l : ℕ) : Bytes := (relay R.g (R.all fun j => (R.links j).echo R.O d))[l - 1]!
def base : List ℕ := R.S.take R.g.s.t
def spared (l : ℕ) : Spared := ⟨R.echoed l, R.sorted, R.base⟩
def opens (i l : ℕ) : Vals := seedsOf (R.low i l) (R.lots i).spare ++
  seedsOf ((R.low i l).drop (R.sh.openingsAt R.g)) ((R.lots i).spare.take (R.sh.keys * R.sh.spareKeys))
def sums (i l : ℕ) : Vals := spotSums R.O R.g R.sh R.dealt i (gather R.g (R.high i l) (R.lots i).spare)
def spareReply (l : ℕ) : Bytes := pack (R.S.flatMap (R.opens · l) ++ R.S.flatMap (R.sums · l))
/-- The columns that l sends to j. -/
def covered (l j : ℕ) : Bytes := (R.echoed l).covered R.O R.g R.base j
def judging : Judging := ⟨R.counted, R.S.flatMap (R.opens · 0), R.S, R.S.map fun l => R.S.flatMap (R.sums · l)⟩
def spareOps (i : ℕ) : Bytes := (R.lots i).spare.flatMap fun a => if a < R.sh.keyLots then [] else (R.lot i a).op
def examined : List Examined := R.S.map fun i => ⟨i, true, false, R.spareOps i, []⟩

/-! ## Rounds 7 and 8 -/
def order : List ℕ := shuffled R.S (fun j => (coins R.O (R.seed 0 7) R.S.length)[j]!.val) R.S.length
def makers : List ℕ := R.g.s.parties.filter (· ∈ R.order.take (R.g.s.f + 1))
def keyLot (i κ : ℕ) : ℕ := (R.lots i).keys[κ]!
def keySums : List (Vec 6 Fq) :=
  (List.range R.sh.keys).map fun κ => (R.makers.map fun i => bodyOf (R.lot i (R.keyLot i κ)).body).sum
def plan : Plan := ⟨R.order, R.makers, R.keySums⟩
def planReq : Bytes := R.keySums.flatMap bodyBytes ++ byteList R.makers ++ byteList R.order
def planDigest : Bytes := planDig R.O R.dealt R.planReq
def planned : Planned := ⟨R.counted, R.plan, R.planDigest, R.all R.spareOps⟩
def planEchoed (l : ℕ) : PlanEchoed := ⟨R.spared l, R.plan, R.planDigest⟩
def supply : ℕ := R.sh.nonces R.g R.S.length
def keyShare (κ l : ℕ) : Vec R.g.s.groups Fq := (R.makers.map fun i => vecAt (R.high i l) (R.g.s.width * R.keyLot i κ) R.g.s.groups).sum
def keyShares (l : ℕ) : Vals := (List.range R.sh.keys).flatMap fun κ => .ofFn (R.keyShare κ l)
def final (l : ℕ) : Opened := ⟨R.session l, R.links l, (R.held l).digests, R.sorted, R.base, R.plan, R.planDigest, R.keyShares l,
  (List.range R.supply).map ((R.planEchoed l).nonce R.O R.g),
  R.on R.base (fun i => cut (R.low i l) (R.sh.locksAt R.g) (36 * R.sh.views)) [],
  if l ∈ R.base then R.rows l else [(R.echoed l).column R.g R.base l]⟩
def opening (l : ℕ) : Vals := ((List.range R.sh.keys).flatMap fun κ => R.makers.flatMap fun i =>
  cut (R.low i l) (R.sh.openingsAt R.g + 17 * R.keyLot i κ) 17) ++ R.order.flatMap fun i => cut (R.low i l) (R.sh.masterAt R.g) 17
def ops : Bytes := seedBytes ((List.range R.sh.keys).flatMap fun κ => R.makers.flatMap fun i => (R.lot i (R.keyLot i κ)).vals)
def master (i : ℕ) : Bytes := seedBytes (cut (R.fresh i) (R.sh.openingsAt R.g) 17)
def key (κ : ℕ) : Pair := (R.makers.map fun i => (R.lot i (R.keyLot i κ)).x).sum
def pks : Bytes := (List.range R.sh.keys).flatMap fun κ => (PK.of R.g.a (image R.g.a.2 (R.key κ))).encode
def tabling : Tabling := ⟨R.planned, R.pks, R.ops, R.all R.master⟩

/-! ## Round 9 and the card -/
def spot (v j : ℕ) : ℕ × ℕ := place R.g R.sorted R.order v j
def nonce (v : ℕ) : List (ZMod 512 × Pair) :=
  (List.range (R.g.s.f + 1)).map fun j => (spin R.O R.planDigest v j, (R.lot (R.spot v j).1 (R.spot v j).2).x)
def entry (v : ℕ) : Entry := steer R.O R.g.a.2 v
  (ShortLived.dec ((R.nonce v).map fun y => rot y.1 (ShortLived.enc R.g.s.bits (image R.g.a.2 y.2))).sum) R.shifts
def entries : Bytes := (List.range R.sh.views).flatMap fun v => if v < R.supply then (R.entry v).bytes else be 4 noNonce ++ zeros 770
def terms : Terms := R.sh.terms R.pks
def tableBytes : Bytes := R.planDigest ++ R.terms.bytes ++ byteList R.base ++ R.entries
def table : Table := ⟨R.g.s, bytesG R.O "freshet/table" (le 1 R.g.s.n ++ R.tableBytes) 64, R.terms, R.base, R.tableBytes,
  64 + R.terms.bytes.length + R.g.s.t⟩
def lastReq : Bytes := R.ops ++ R.entries
def own (l : ℕ) : Bytes := Prepare.onceSeed R.O (R.seed l 9) (R.lasting l) R.table.tab l
/-- For each power, the coefficients of the rows of l in the polynomials that the base deals. -/
def trueRows (l : ℕ) : List Vals := (List.range (R.g.s.f + 1)).map fun e =>
  blend (R.base.map fun b => (R.rows b)[e]!) (lagrange (points R.base) l) 0 (36 * R.sh.views)
def body : Bytes := vouchBody R.g.m R.table.tab R.terms
def done [Lock] (l : ℕ) : Finished := ⟨R.table, holdingHead l R.table.tab (R.own l) (R.keyShares l) ++
  (List.range R.sh.views).flatMap fun v => (R.final l).record R.g (R.trueRows l) v (R.table.entry v).nonce, R.body⟩
def card : Bytes := R.table.tab ++ R.terms.bytes ++ listHead R.g.s (R.S.take R.count) ++ (R.S.take R.count).flatMap (R.sign · R.body)
def ended [Lock] : Ended :=
  ⟨R.drawn, fun _ => R.verdicts, R.spared, R.judging, R.examined, R.tabling, R.table, R.done, R.card⟩

/-! ## Premises, in the order in which a run meets them -/
structure Fair : Prop where
  (std : Lawful R.O R.g) (ok : R.g.s.Ok) (rising : R.g.s.Rising R.S) (quorum : R.g.s.t ≤ R.S.length) (fits : R.sh.Fits R.g)
  (shifts : R.shifts ≤ 16) (count : R.g.s.f < R.count ∧ R.count ≤ R.S.length) (salt : R.salt.length = 32)
def Signed (body : ℕ → Bytes) : Prop :=
  ∀ l ∈ R.S, (R.sign l (body l)).length = 3309 ∧ R.g.m.Signed R.O l (body l) (R.sign l (body l))
structure Joins : Prop extends R.Fair where (once : ∀ l ∈ R.S, (R.onceKey l).isSome) (join : R.Signed R.joinBody)
structure Deals : Prop extends R.Joins where
  (sealed : ∀ l ∈ R.S, (R.sealSig l).isSome)
  decaps : ∀ i ∈ R.S, ∀ l ∈ R.rest i, R.O.decaps (R.seeds l)[i - 1]! (R.capsule i l).1 = R.secret i l
structure Vouches : Prop extends R.Deals where (vouch : R.Signed fun _ => R.body)

/-! ## Facts -/
/-- From Fair. -/
structure Greets : Prop where
  hello : ∀ l ∈ R.S, hello R.O R.g l (R.seed l 1) (R.lasting l) =
    if (R.onceKey l).isSome then .ok (R.greeted l, R.life l) else .error .Signature
  lives : R.lives.length = 64 * R.g.s.n ∧ ∀ l ∈ R.S, cut R.lives (64 * (l - 1)) 64 = R.life l
  keys : ∀ l, (R.keys l).length = 64 * R.g.s.n ∧
    ∀ i ∈ R.g.s.parties, i ≠ l → cut (R.keys l) (64 * (i - 1)) 64 = keyDig R.O (R.ek l i)
  join : ∀ l ∈ R.S, (R.greeted l).join R.O R.g R.sh R.lives (R.seed l 2) (R.lasting l) = .ok (R.joined l, R.joinKeys l, R.joinBody l)
  joinKeys : ∀ l ∈ R.S, (R.joinKeys l).length = 1568 * (R.g.s.n - 1)
  hold : ∀ d, ∀ l ∈ R.S, (R.links l).hold R.O R.g d (R.tags d l) = .ok ()
/-- From Joins. -/
structure Invites : Prop where
  opens : Checking.new R.O R.g R.sh R.lives (R.all fun l => R.joinKeys l ++ R.joinSig l) = .ok (R.opened, R.all R.invite)
  draw : ∀ i ∈ R.S, (R.joined i).draw R.O R.g (R.invite i) (R.seed i 3) (R.lasting i) = .ok (R.drawn i)
  «seal» : ∀ i ∈ R.S, (R.drawn i).«seal» R.O R.g = if (R.sealSig i).isSome then .ok (R.taken [i] i, R.deal i) else .error .Signature
/-- From Fair: what a dealing holds. -/
structure Values : Prop where
  curve : ∀ i, Curve R.g.s.f (R.sh.low R.g) (R.low i)
  zero : ∀ i, R.low i 0 = (R.dealing i).low[0]!
  seeds : ∀ i, ∀ a < R.sh.lots R.g, cut (R.low i 0) (17 * a) 17 = cut (R.fresh i) (17 * a) 17
  vals : ∀ i, ∀ a < R.sh.keyLots, cut (R.low i 0) (R.sh.openingsAt R.g + 17 * a) 17 = (R.lot i a).vals
  master : ∀ i, seedBytes (cut (R.low i 0) (R.sh.masterAt R.g) 17) = R.master i ∧ (R.master i).length = 51
  highLen : ∀ i l, (R.high i l).length = R.sh.high R.g
  high : ∀ i, ∀ a < R.sh.lots R.g, ∀ k < R.g.s.width, ∃ P : Fq[X], P.natDegree ≤ R.g.s.degree ∧
    (∀ l : ℕ, (R.high i l)[R.g.s.width * a + k]! = P.eval (l : Fq)) ∧
    ∀ u < R.g.s.slots, P.eval (slot u) = ((R.lot i a).atSlot R.g.s u)[k]!
  rows : ∀ i, Sized (R.rows i) (R.g.s.f + 1) (36 * R.sh.views) ∧ ∀ k < 36 * R.sh.views, ∀ l : ℕ,
    (R.low i l)[R.sh.locksAt R.g + k]! = ∑ e ∈ Finset.range (R.g.s.f + 1), ((R.rows i)[e]!)[k]! * (l : Fq) ^ e
  digests : ∀ i, (R.dealing i).digests.length = 64 * R.sh.keyLots ∧
    ∀ a < R.sh.keyLots, cut (R.dealing i).digests (64 * a) 64 = (R.lot i a).digest
  back : ∀ i, (R.dealing i).back.length = R.sh.listedAt R.g (R.sh.lots R.g) ∧ ∀ a < R.sh.lots R.g,
    cut (R.dealing i).back (R.sh.bodyAt R.g a) (R.sh.bodyAt R.g (a + 1) - R.sh.bodyAt R.g a) = (R.lot i a).body ∧ (R.sh.keyLots ≤ a →
      cut (R.dealing i).back (R.sh.listedAt R.g a) 48 = listed R.O R.sid i a (R.master i) (R.lot i a).op ∧ (R.lot i a).op.length = 48)
  sorted : ∀ i, (R.lots i).Ok R.g R.sh ∧ (i ∈ R.S → R.sorted[i - 1]! = R.lots i)
  decodes : ∀ r len w, Curve R.g.s.f len r → w.length = 2 * len → Refine.RangeKeys.Spec.robust R.S (R.S.map r) R.g.s.f w = some (r 0, [])
  vectors : ∀ (r : ℕ → Vals) len, 0 < len → (∀ l, (r l).length = len) → vectors R.g (R.all fun l => pack (r l)) len = (R.S, R.S.map r)
/-- From Deals. -/
structure Checks : Prop where
  takes : R.S.foldl (fun c i => (c.take R.O R.g i (R.front i) (R.dealing i).back).2) R.opened = R.checking
  fits : ∀ i ∈ R.S, ∀ l ∈ R.S, l ≠ i → R.checking.Fits R.O R.g i l (R.parcel i l)
  receives : ∀ l ∈ R.S,
    R.S.foldlM (fun x i => Prod.snd <$> x.take R.O R.g i (R.front i) (R.parcel i l)) (R.taken [l] l) = .ok (R.taken R.S l)
  check : ∀ l, (R.taken R.S l).check = (R.checked l, R.verdicts)
  judge : ∀ l, R.checking.judge R.O R.g l R.verdicts = R.checking
  count : R.checking.count R.O R.g R.salt = .ok (R.counted, R.dealReq)
  echo : ∀ l ∈ R.S, (R.checked l).echo R.O R.g R.dealReq = .ok (R.echoed l, (R.links l).echo R.O R.dealt)
  parts : ∀ i ∈ R.S, R.counted.digests R.g i = (R.dealing i).digests ∧ (∀ a < R.sh.lots R.g, R.counted.body R.g i a = (R.lot i a).body ∧
      (R.sh.keyLots ≤ a → R.counted.opening R.O R.g i a (R.master i) = (R.lot i a).op)) ∧
    ∀ l ∈ R.S, cut (R.front i) (R.g.rootsAt + 48 * (l - 1)) 48 =
      root R.O (leaves R.O R.g R.sh (sieve R.O R.sid i l (R.secret i l)) (R.high i l))
/-- From Deals. -/
structure Spares : Prop where
  spares : ∀ l ∈ R.S, (R.echoed l).spares R.O R.g (R.tags R.dealt l) =
    .ok (R.spared l, R.spareReply l, R.g.s.parties.map (R.covered l))
  opens : R.counted.spares R.O R.g (R.all R.spareReply) (R.seed 0 6) = .ok R.judging
  examine : ∀ j < R.S.length, R.judging.examine R.O R.g j = R.examined[j]!
/-- From Deals. -/
def Shows : Prop := ∀ l ∈ R.S, ∀ D : List ℕ, D.Sublist R.S → ∃ y, (R.spared l).show R.O R.g (byteList D) = .ok y ∧
  let n := R.sh.showingLen R.g
  y.length = n * D.length ∧ ∀ k < D.length, R.judging.Stands R.O R.g (R.S.idxOf D[k]!) l (cut y (n * k) n)
/-- From Fair. -/
structure Lays : Prop where
  order : R.order.Perm R.S
  makers : R.makers.length = R.g.s.f + 1 ∧ R.g.s.Rising R.makers ∧ R.makers ⊆ R.order ∧ R.makers ⊆ R.S
  base : R.g.s.Rising R.base ∧ R.base.length = R.g.s.t ∧ R.base ⊆ R.S
  keyLot : ∀ i, ∀ κ < R.sh.keys, R.keyLot i κ < R.sh.keyLots
  spot : ∀ v < R.supply, ∀ j ≤ R.g.s.f,
    (R.spot v j).1 ∈ R.S ∧ R.sh.keyLots ≤ (R.spot v j).2 ∧ (R.spot v j).2 < R.sh.lots R.g
  supply : R.supply ≤ R.sh.views ∧ (R.S = R.g.s.parties → R.supply = R.sh.views)
  sizes : 0 < R.sh.views ∧ R.sh.views ≤ 16 * 1024 ∧ 0 < R.sh.keys ∧ R.sh.keys ≤ 16
/-- From Deals. -/
structure Plans : Prop where
  plan : R.judging.plan R.O R.g R.examined (R.seed 0 7) = .ok (R.planned, R.planReq)
  echo : ∀ l ∈ R.S, (R.spared l).echo R.O R.g R.planReq = .ok (R.planEchoed l, (R.links l).echo R.O R.planDigest)
  short : R.planReq.length < 2 ^ 20
  opens : ∀ l ∈ R.S, (R.planEchoed l).open R.O R.g (R.tags R.planDigest l) = .ok (R.final l, pack (R.opening l))
  keys : ∀ (ds : List Bytes) rest, (∀ i ∈ R.makers, ds[i - 1]! = (R.dealing i).digests) →
    R.plan.keys R.O R.g R.sid R.sorted ds (R.ops ++ rest) = .ok R.pks
  ops : R.ops.length = 51 * R.sh.keys * (R.g.s.f + 1)
  tabling : R.planned.open R.O R.g (R.all fun l => pack (R.opening l)) (R.seed 0 8) = .ok R.tabling
/-- From Deals. -/
structure Tables : Prop where
  nonces : R.tabling.nonces R.g = R.supply
  entry : ∀ v < R.supply, R.tabling.entry R.O R.g v R.shifts = (R.entry v).bytes ∧ (R.entry v).bytes.length = 774
  table : tableFrom R.O R.g R.sh R.planDigest R.pks R.base R.entries = .ok R.table ∧ R.table.Ok ∧
    R.entries.length = 774 * R.sh.views ∧ R.table.terms.count = R.sh.keys
  close : R.tabling.close R.O R.g ((List.range R.supply).map fun v => (R.entry v).bytes) = .ok (R.table, R.lastReq)
  reads : ∀ v < R.sh.views, if v < R.supply then R.table.entry v = R.entry v ∧ (R.entry v).nonce = v ∧ v ≠ noNonce
    else (R.table.entry v).nonce = noNonce
/-- From Deals. -/
structure Holds [Lock] : Prop where
  short : ∀ l j, (R.covered l j).length < 2 ^ 30
  vouch : ∀ l ∈ R.S, (R.final l).vouch R.O R.g R.lastReq (R.all (R.covered · l)) (R.seed l 9) (R.lasting l) = .ok (R.done l)
  load : ∀ l ∈ R.S, ∃ h, load R.table (R.done l).holding = .ok h
/-- From Deals. -/
def Votes [Lock] : Prop := ∀ M coins p (who : List ℕ), let T := R.table
  T.placeOf M = .ok p → who.Nodup → who ⊆ R.S → who.length = R.g.s.t →
  ∃ (h h' h'' : ℕ → Holding) (a b : ℕ → Bytes) (r : Spec.Rows) (head : Bytes) (c : Claim) (z : Spec.Shares) (ch : Challenge),
    (∀ l ∈ R.S, load T (R.done l).holding = .ok (h l) ∧ (h l).notarize R.O T M = .ok (a l, h' l) ∧
      (h' l).finalize R.O T M c.accept = .ok (b l, h'' l)) ∧
    who.foldlM (fun r l => r.add R.g.s l (a l)) (Spec.Rows.new R.O R.g.s T.tab M) = .ok r ∧ (r.open R.O R.g.s who).1.map (·.1) = some head ∧
    readClaim R.O R.g.s M head = .ok c ∧ (∀ l ∈ who, c.body R.O l = statement T.tab ((a l).take 32) M) ∧
    who.foldlM (fun z l => z.add R.g.s l (b l)) (Spec.Shares.new R.O R.g.s T.tab M) = .ok z ∧ c.accept.challenge R.O T = .ok ch ∧
    ∀ σ ∈ signed (T.terms.keyFor p) ch (modq (((R.nonce p).map fun y => rot y.1 y.2.1).sum +
      scale ch.c (R.key (p / T.terms.span)).1) + shiftOf ch.entry.shift), (z.assemble R.O T c.accept coins who).1 = some (c.salt ++ σ, [])
/-- From Vouches. -/
structure Cards : Prop where
  card : Prepare.card R.O R.g R.table (R.all (R.sign · R.body)) R.count = .ok R.card
  check : checkCard R.O R.g.s R.g.m R.count R.card = .ok ⟨R.table.tab, R.terms⟩ ∧ R.card.length < 2 ^ 30
end Run

/-! ## Lists with one entry for each party -/
variable {R : Run} {α : Type} {T : List ℕ}
theorem parties_length (s : Setting) : s.parties.length = s.n := List.length_range' ..
theorem parties_at [Inhabited α] {s : Setting} (f : ℕ → α) {l : ℕ} (h : l ∈ s.parties) : (s.parties.map f)[l - 1]! = f l := by
  obtain ⟨a, b⟩ := mem_parties.1 h
  rw [getElem!_pos _ (l - 1) (by simp [Setting.parties]; omega)]
  simp only [Setting.parties, List.getElem_map, List.getElem_range']
  congr 1; omega
theorem on_length (x : ℕ → α) (z : α) : (R.on T x z).length = R.g.s.n := by rw [Run.on, List.length_map, parties_length]
theorem on_at [Inhabited α] (x : ℕ → α) (z : α) {l : ℕ} (h : l ∈ R.g.s.parties) :
    (R.on T x z)[l - 1]! = if l ∈ T then x l else z := parties_at _ h
theorem on_congr {x y : ℕ → α} (z : α) (h : ∀ l ∈ T, x l = y l) : R.on T x z = R.on T y z :=
  List.map_congr_left fun l _ => by split; exacts [h l ‹_›, rfl]
theorem rising_mem {s : Setting} (h : s.Rising T) {l : ℕ} (hl : l ∈ T) : l ∈ s.parties := mem_parties.2 (h.2 l hl)
theorem rising_nodup {s : Setting} (h : s.Rising T) : T.Nodup := h.1.imp Nat.ne_of_lt
theorem parties_rising (s : Setting) : s.Rising s.parties := ⟨List.pairwise_lt_range', fun _ h => mem_parties.1 h⟩
theorem on_mem [Inhabited α] {S : List ℕ} (h : R.g.s.Rising S) (x : ℕ → α) (z : α) {l : ℕ} (hl : l ∈ S) : (R.on S x z)[l - 1]! = x l :=
  (on_at x z (rising_mem h hl)).trans (if_pos hl)
/-- A rising list is the list of the parties that it holds. -/
theorem filter_eq {s : Setting} (h : s.Rising T) {p : ℕ → Bool} (hp : ∀ l ∈ s.parties, p l = true ↔ l ∈ T) : s.parties.filter p = T :=
  List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ a b => absurd a (Nat.lt_asymm b))
    ((parties_rising s).1.filter _) h.1 ((List.perm_ext_iff_of_nodup ((rising_nodup (parties_rising s)).filter _) (rising_nodup h)).2
      fun l => by rw [List.mem_filter]; exact ⟨fun c => (hp l c.1).1 c.2, fun c => ⟨rising_mem h c, (hp l (rising_mem h c)).2 c⟩⟩)
theorem rising_length {s : Setting} (h : s.Rising T) : T.length ≤ s.n := by
  rw [← filter_eq h (p := fun l => decide (l ∈ T)) fun _ _ => decide_eq_true_iff, ← parties_length s]
  exact List.length_filter_le ..
theorem Run.mem_rest {i l : ℕ} : l ∈ R.rest i ↔ l ∈ R.S ∧ l ≠ i := by simp [Run.rest]
theorem Run.Fair.sizes (h : R.Fair) : 1 ≤ R.g.s.f ∧ 2 * R.g.s.f + 1 ≤ R.g.s.t ∧ R.g.s.t ≤ R.S.length ∧ R.S.length ≤ R.g.s.n ∧
    R.g.s.n ≤ 128 := by
  obtain ⟨a, -, b, -, c, -⟩ := h.ok.sizes
  exact ⟨a, by omega, h.quorum, rising_length h.rising, h.ok.2⟩

end Refine.Freshet.Prepare.Honest
