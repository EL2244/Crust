import Refine.RangeKeys.Statement.Signs
import Refine.RangeKeys.Proof.Game.Dealing
import Refine.RangeKeys.Proof.Game.Decodes
/-! # The values of an honest run in the specification, and the facts that join them -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Aeneas.Std Common Rust Spec Bridge Classical
open Refine.Nilas (label first byteList bodyBytes padBytes FullBall)

/-- One string for each party, empty for those outside T. -/
def fill (g : Group) (T : List ℕ) (x : ℕ → Bytes) : List Bytes := g.parties.map fun l => if l ∈ T then x l else []
def got (r : Except Abort Bytes) : Bytes := r.toOption.getD []
/-- The values at the parties lie on a polynomial of degree f. -/
def Low (f : ℕ) (φ : ℕ → Fq) : Prop := ∃ P : Polynomial Fq, P.natDegree ≤ f ∧ ∀ l : ℕ, φ l = P.eval (l : Fq)
/-- Rows of len values, each place of which lies on a polynomial of degree f. Row 0 holds the shared values. -/
def Curve (f len : ℕ) (r : ℕ → Vals) : Prop := (∀ l, (r l).length = len) ∧ ∀ k : ℕ, Low f fun l => (r l)[k]!

structure Run where
  (O : Oracles) (g : Group) (S : List ℕ) (id : ℕ → Identity) (lasting : ℕ → Bytes) (seed rnd : ℕ → ℕ → Bytes)
  (sh : Shape) (τ : Terms) (salt : Bytes) (v : ℕ) (ctx M : Bytes)

namespace Run
variable (R : Run)
abbrev all (x : ℕ → Bytes) : List Bytes := fill R.g R.S x

/-! ## Rounds 1 to 3 -/
def onceSeed (l : ℕ) : Bytes := short R.O "range-keys/once" (R.seed l 1 ++ R.lasting l ++ R.g.h ++ le 1 l)
def once (l : ℕ) : Identity := (oneTime R.O (R.onceSeed l)).toOption.getD ⟨87, [], []⟩
def life (l : ℕ) : Bytes := keyDig R.O (R.once l).pub
def greeted (l : ℕ) : Greeted := ⟨R.g.mark, l, R.life l, R.onceSeed l⟩
def lives : Bytes := Spec.lives R.g (R.all R.life)
def sid : Bytes := sessionId R.O R.g R.sh R.τ R.lives
def seeds (l : ℕ) : List Bytes :=
  R.g.parties.map fun i => dig R.O "range-keys/kem" (R.seed l 2 ++ R.lasting l ++ R.sid ++ le 1 l ++ le 1 i)
/-- The key that party l makes for dealer i. -/
def ek (l i : ℕ) : Bytes := R.O.kemKey (R.seeds l)[i - 1]!
def keys (l : ℕ) : Bytes := R.g.parties.flatMap fun i => if i = l then zeros 64 else keyDig R.O (R.ek l i)
def joinSign (l : ℕ) : Except Abort Bytes := (R.id l).sign R.O "range-keys/join" (joinDig R.O R.sid l (R.keys l)) (R.rnd l 2)
def joined (l : ℕ) : Joined := ⟨R.g.mark, l, R.sh, R.τ, R.sid, R.lives, R.onceSeed l, R.seeds l, R.keys l⟩
def joinMsg (l : ℕ) : Bytes := (R.g.parties.filter (· ≠ l)).flatMap (R.ek l) ++ got (R.joinSign l)
def opened : Opened := ⟨R.sh, R.τ, R.sid, R.lives, R.all R.keys, R.g.mark⟩
def rest (i : ℕ) : List ℕ := R.S.filter (· ≠ i)
def invite (i : ℕ) : Bytes := (R.g.parties.map fun l => if l ∈ R.S then (1 : Fin 256) else 0) ++
  (R.rest i).flatMap fun l => R.keys l ++ R.ek l i ++ got (R.joinSign l)
def dealing (i : ℕ) : Dealing :=
  (dealingOf R.O R.g (R.joined i) (R.invite i) (R.seed i 3) (R.lasting i)).getD ⟨[], [], [], []⟩
def fresh (i : ℕ) : Vals := vals R.O "range-keys/dealer" (R.seed i 3 ++ (R.joined i).rest (R.lasting i) (R.invite i))
  (32 * R.g.n) (17 * R.sh.lots R.g + 8)
def lot (i a : ℕ) : Lot := form R.O R.g R.sh R.sid i a (cut (R.fresh i) (17 * a) 17)
def header (i : ℕ) : Bytes := (R.dealing i).header R.O R.g R.sh R.sid i
def sealSign (i : ℕ) : Except Abort Bytes :=
  (R.once i).sign R.O "range-keys/deal" (headerDig R.O R.sid i (R.header i)) (R.rnd i 3)
/-- The points of l in the dealing of i. At l = 0 they are the dealt values. -/
def pts (i l : ℕ) : Vals := pointsAt R.g i (R.dealing i).rows l
def dealt (i : ℕ) : Dealt :=
  (R.joined i).close R.O R.g (R.rest i) (R.dealing i).keys (R.pts i i) (R.dealing i).cms (R.header i)
def dealMsg (i : ℕ) : Bytes := R.header i ++ (R.once i).pub ++ got (R.sealSign i) ++ (R.dealing i).cms ++ (R.dealing i).bodies ++
  R.g.parties.flatMap ((R.dealing i).sent R.O R.g R.sid i)

/-! ## Rounds 4 and 5 -/
def checking : Checking :=
  ⟨R.opened, R.all R.dealMsg, R.g.parties.map fun i => if i ∈ R.S then R.opened.ends R.g i else [],
    .replicate (R.g.n * R.g.n) [], .replicate R.g.n false⟩
def shows (l : ℕ) : Bytes := (R.g.parties.map fun i => if i ∈ R.rest l then (1 : Fin 256) else 0) ++
  R.g.parties.flatMap fun i => if i ∈ R.rest l then shownTo R.O R.g (R.joined i) (R.dealing i) (R.dealMsg i) l else []
def secret (i l : ℕ) : Bytes := (R.dealing i).keys[l - 1]!.2
def links (l : ℕ) : Links := ⟨l, R.g.parties.map fun m => tagKey R.O R.sid l m (R.secret l m),
  R.g.parties.map fun i => if i ∈ R.rest l then tagKey R.O R.sid i l (R.secret i l) else tagKey R.O R.sid l i (R.secret l i),
  R.g.parties.map fun i => decide (i ∈ R.rest l)⟩
def session (l : ℕ) : Session := ⟨R.g.mark, R.sh, R.τ, R.sid, R.links l⟩
def held (l : ℕ) : Holdings := ⟨R.g.parties.map fun i => if i ∈ R.S then R.pts i l else [], R.all fun i => (R.dealing i).cms,
  R.g.parties.map fun i => if i ∈ R.S then headerDig R.O R.sid i (R.header i) else zeros 64⟩
def verdicts : Bytes := R.g.parties.map fun i => if i ∈ R.S then 0 else 1
def dealReq : Bytes := R.salt ++ byteList R.S
def deal : Bytes := dig R.O "range-keys/deal"
  (R.sid ++ R.salt ++ byteList R.S ++ R.S.flatMap fun i => headerDig R.O R.sid i (R.header i))
def counted : Spec.Counted :=
  ⟨R.opened, R.all fun i => (R.dealMsg i).take (bodyAt R.g R.sh (R.sh.lots R.g)), R.S, R.deal, []⟩
def echoed (l : ℕ) : DealEchoed := ⟨R.session l, R.held l, R.S, R.deal⟩
/-- The tags on the digest d that the coordinator relays to l. -/
def tags (d : Bytes) (l : ℕ) : Bytes := (relay R.g (R.all fun j => (R.links j).echo R.O d))[l - 1]!

/-! ## Rounds 6 and 7 -/
def spot (l : ℕ) : Vals := R.S.flatMap fun i => spotValues R.O R.g R.sh R.deal i (R.pts i l)
def order : List ℕ :=
  let len := (17 * R.sh.spares + 2) * R.S.length
  shuffled R.S (fun j => (own R.O (R.seed 0 6) (2 * len + R.g.n))[2 * len + j]!.val) R.S.length
def makers : List ℕ := R.g.parties.filter (· ∈ R.order.take (R.g.f + 1))
def keyLot (i : ℕ) : ℕ := (sort R.O R.g R.sh R.deal i).key
def sum : Vec 6 Fq := (R.makers.map fun i => bodyOf (R.counted.body R.g i (R.keyLot i))).sum
def layout : Layout := Spec.layout R.O R.g R.sh R.deal R.order
def marks : Bytes := (List.range R.layout.nonces).flatMap fun v =>
  short R.O "range-keys/mark" (padBytes (R.counted.nonceSum R.g R.layout v))
def planReq : Bytes := bodyBytes R.sum ++ byteList R.makers ++ le 1 R.order.length ++ byteList R.order ++ R.marks
def plan : Plan := ⟨R.order, R.makers, R.sum, R.marks⟩
def planDig : Bytes := dig R.O "range-keys/plan" (R.deal ++ R.planReq)
def planned : Planned := ⟨R.counted, R.plan, R.planDig, []⟩
def planEchoed (l : ℕ) : PlanEchoed := ⟨R.echoed l, R.plan, R.planDig⟩

/-! ## Rounds 8 and 9, and the card -/
def keyPlaces : List (ℕ × ℕ) := R.makers.zip (R.makers.map R.keyLot)
/-- The listed lots are f + 1 lots of parties of S. -/
def Places (L : List (ℕ × ℕ)) : Prop := L.length = R.g.f + 1 ∧ ∀ e ∈ L, e.1 ∈ R.S ∧ e.2 < R.sh.lots R.g
/-- The shares of l in the sum of the vectors and in the openings of the listed lots. -/
def share (L : List (ℕ × ℕ)) (l : ℕ) : Vals := ((R.held l).gather L).1
def opening (L : List (ℕ × ℕ)) (l : ℕ) : Vals := ((R.held l).gather L).2.1
def ops (L : List (ℕ × ℕ)) : Bytes := seedBytes (L.flatMap fun e => (R.lot e.1 e.2).op)
def total (L : List (ℕ × ℕ)) : Pair := (L.map fun e => (R.lot e.1 e.2).x).sum
def nonces (l : ℕ) : List Nonce := (List.range R.layout.nonces).map ((R.held l).nonce R.O R.g R.layout R.marks)
def keyOpened (l : ℕ) : KeyOpened := ⟨R.session l, R.plan, R.planDig, R.makers.map R.keyLot,
  ((R.held l).gather R.keyPlaces).2.2, R.share R.keyPlaces l, R.layout, R.nonces l⟩
def s : Pair := R.total R.keyPlaces
def pk : Bytes := (PK.of R.g.a (image R.g.a.2 R.s)).encode
def key : Key := ⟨R.counted, R.planDig, R.layout, R.pk, []⟩
def vouchSign (l : ℕ) : Except Abort Bytes := (R.id l).sign R.O "range-keys/vouch" (statement R.g R.pk R.τ) (R.rnd l 9)
def signer (l : ℕ) : Signer :=
  ⟨R.session l, R.planDig, R.pk, take 64 (R.O.h R.pk), vec5 (R.share R.keyPlaces l), R.layout, R.nonces l, 0⟩
def card : Bytes := R.pk ++ R.τ.bytes ++ byteList (R.S.take (R.g.f + 1)) ++
  (R.S.take (R.g.f + 1)).flatMap fun l => got (R.vouchSign l)

/-! ## Signing -/
def mu : Bytes := take 64 (R.O.h (take 64 (R.O.h R.pk) ++ Nilas.formatted R.ctx R.M))
def request : Bytes := le 4 R.v ++ padBytes (R.counted.nonceSum R.g R.layout R.v)
def attempt : Attempt R.g.b := ⟨R.v, R.mu, R.counted.nonceSum R.g R.layout R.v, none, R.planDig, []⟩
def requestDig : Bytes := dig R.O "range-keys/request" (R.planDig ++ R.mu ++ R.request)
/-- The signer with the nonce v at a stage after its echo. -/
def signing (st : range_keys.signer.Stage) (l : ℕ) : Signer := (R.signer l).put R.v
  { (R.nonces l)[R.v]! with stage := st, request := R.requestDig, mu := R.mu, sum := R.request.drop 4 }
def places : List (ℕ × ℕ) := R.layout.lots R.g R.v
def y : Pair := R.total R.places
def w : Pad R.g.b := (R.places.map fun e => ShortLived.enc R.g.b (image R.g.a.2 (R.lot e.1 e.2).x)).sum
def c : Bytes × (Fin 256 → ℤ) := challenge R.O R.g R.mu R.w
def found : Found := let r : ℤ := R.g.row.radius.val
  ⟨(ShortLived.pick r R.g.a.2 (ShortLived.dec R.w)).val, ShortLived.steered r R.g.a.2 (ShortLived.dec R.w), R.c.1, R.c.2⟩
def asked : Attempt R.g.b := { R.attempt with found := some R.found }
def response (l : ℕ) : Vals := List.ofFn (vec5 (R.share R.places l) + scale R.c.2 (vec5 (R.share R.keyPlaces l)))

/-! ## Premises, in the order in which a run meets them -/
structure Fair : Prop where
  (ok : R.g.Ok) (std : Standard R.O R.g) (rising : R.g.Rising R.S) (quorum : R.g.quorum ≤ R.S.length) (fits : R.sh.Fits R.g)
  (allows : R.g.Allows R.τ) (salt : R.salt.length = 32) (index : R.v < R.sh.usable R.g R.S.length)
  (ctx : R.ctx.length ≤ 255)
  ids : ∀ l ∈ R.S, (R.id l).set = R.g.set ∧ (R.id l).pub = R.g.key l ∧ ∀ m r, ∀ σ ∈ R.O.sign R.g.set (R.id l).sec m r,
    σ.length = R.g.sigLen ∧ R.O.verify R.g.set (R.g.key l) m σ = true
structure Joins : Prop extends R.Fair where
  (once : ∀ l ∈ R.S, (oneTime R.O (R.onceSeed l)).toBool = true) (join : ∀ l ∈ R.S, (R.joinSign l).toBool = true)
structure Deals : Prop extends R.Joins where
  (sealed : ∀ l ∈ R.S, (R.sealSign l).toBool = true)
  decaps : ∀ i ∈ R.S, ∀ l ∈ R.rest i, R.O.decaps (R.seeds l)[i - 1]! (R.dealing i).keys[l - 1]!.1 = R.secret i l
structure Vouches : Prop extends R.Deals where (vouch : ∀ l ∈ R.S, (R.vouchSign l).toBool = true)

def Quiet : Prop :=
  let A := R.g.a.2; let r : ℤ := R.g.row.radius.val; let W := ShortLived.dec R.w
  let z := modq (R.y.1 + scale R.c.2 R.s.1) + modq (Nilas.unit (ShortLived.pick r A W))
  size (centred (_root_.RangeKeys.Progress.noise A R.c.2 R.s R.y W)) < 261888 ∧ size (centred z) < 524288 - 196 ∧
    weight (Nilas.hintsFor (A.app z - scale R.c.2 (scaleUp (high (image A R.s)))) (ShortLived.steered r A W)) ≤ 55 ∧ FullBall R.c.1

/-! ## Facts -/
/-- From Fair. -/
structure Greets : Prop where
  hello : ∀ l ∈ R.S, hello R.O R.g l (R.seed l 1) (R.lasting l) =
    if (oneTime R.O (R.onceSeed l)).toBool = true then .ok (R.greeted l, R.life l) else .error .Identity
  lives : R.lives.length = 64 * R.g.n ∧ ∀ l ∈ R.S, cut R.lives (64 * (l - 1)) 64 = R.life l
  keys : ∀ l, (R.keys l).length = 64 * R.g.n ∧
    ∀ i ∈ R.g.parties, i ≠ l → cut (R.keys l) (64 * (i - 1)) 64 = keyDig R.O (R.ek l i)
  join : ∀ l ∈ R.S, (R.greeted l).join R.O R.g (R.id l) R.sh R.τ R.lives (R.seed l 2) (R.lasting l) (R.rnd l 2) =
    if (R.joinSign l).toBool = true then .ok (R.joined l, R.joinMsg l) else .error .Identity
  hold : ∀ d, ∀ l ∈ R.S, (R.links l).hold R.O R.g d (R.tags d l) = .ok ()
/-- From Joins. -/
structure Invites : Prop where
  opens : Opened.new R.O R.g R.sh R.τ R.lives (R.all R.joinMsg) = .ok (R.opened, R.all R.invite)
  admits : ∀ i ∈ R.S, (R.joined i).admit R.O R.g (R.invite i) = .ok (R.rest i)
  draws : ∀ i ∈ R.S, Spec.dealing R.O R.g R.sh R.sid i (R.rest i) ((R.invite i).drop R.g.n) (R.seed i 3)
    ((R.joined i).rest (R.lasting i) (R.invite i)) = .ok (R.dealing i)
  of : ∀ i ∈ R.S, dealingOf R.O R.g (R.joined i) (R.invite i) (R.seed i 3) (R.lasting i) = some (R.dealing i)
  sealed : ∀ i ∈ R.S, ∀ l ∈ R.g.parties, if l ∈ R.rest i then
    (R.dealing i).keys[l - 1]!.1.length = 1568 ∧ (R.dealing i).eks[l - 1]! = keyDig R.O (R.ek l i) else (R.dealing i).keys[l - 1]!.1 = []
  lots : ∀ i ∈ R.S, (R.dealing i).lots = (List.range (R.sh.lots R.g)).map (R.lot i)
  values : ∀ i ∈ R.S, ∀ a < R.sh.lots R.g, cut (R.pts i 0) (1314 * a) 1314 = (R.lot i a).values ∧
    cut (R.dealing i).cms (64 * a) 64 = (R.lot i a).cm
  curve : ∀ i ∈ R.S, Curve R.g.f (R.sh.values R.g) (R.pts i)
  deal : ∀ i ∈ R.S, (R.joined i).deal R.O R.g (R.invite i) (R.seed i 3) (R.lasting i) (R.rnd i 3) =
    if (R.sealSign i).toBool = true then .ok (R.dealt i, R.dealMsg i) else .error .Identity
/-- From Deals. -/
structure Checks : Prop where
  cuts : (R.opened.check R.O R.g (R.all R.dealMsg)).1 = R.checking ∧
    (∀ l ∈ R.S, (R.opened.check R.O R.g (R.all R.dealMsg)).2[l - 1]! = R.shows l) ∧
    enough R.g (R.opened.check R.O R.g (R.all R.dealMsg)) = .ok (R.opened.check R.O R.g (R.all R.dealMsg))
  check : ∀ l ∈ R.S, (R.dealt l).check R.O R.g (R.shows l) = .ok (⟨R.session l, R.held l⟩, R.verdicts)
  count : R.checking.count R.O R.g (R.all fun _ => R.verdicts) [] R.salt = .ok (R.counted, R.dealReq)
  parts : ∀ i ∈ R.S, ∀ a < R.sh.lots R.g, R.counted.cm R.g i a = (R.lot i a).cm ∧ R.counted.body R.g i a = (R.lot i a).body
  echo : ∀ l ∈ R.S, Checked.echo R.O R.g ⟨R.session l, R.held l⟩ R.dealReq = .ok (R.echoed l, (R.links l).echo R.O R.deal)
/-- From Fair: decoding of rows that all lie on polynomials. -/
structure Decodes : Prop where
  vectors : ∀ (T : List ℕ) (r : ℕ → Vals) len, R.g.Rising T → 0 < len → (∀ l, (r l).length = len) →
    vectors R.g (fill R.g T fun l => pack (r l)) len = (T, T.map r)
  zero : ∀ r len, Curve R.g.f len r → atZero (points R.S) (R.S.map r) (R.g.f + 1) = r 0
  zeroOn : ∀ T r len, R.g.Rising T → R.g.f + 1 ≤ T.length → Curve R.g.f len r → atZero (points T) (T.map r) (R.g.f + 1) = r 0
  robust : ∀ r len w, Curve R.g.f len r → w.length = 2 * len → robust R.S (R.S.map r) R.g.f w = some (r 0, [])
/-- From Deals. -/
structure Plans : Prop where
  spares : ∀ l ∈ R.S, (R.echoed l).spares R.O R.g (R.tags R.deal l) = .ok (R.echoed l, pack (R.spot l))
  plan : R.counted.plan R.O R.g (R.all fun l => pack (R.spot l)) (R.seed 0 6) = .ok (R.planned, R.planReq)
  echo : ∀ l ∈ R.S, (R.echoed l).echo R.O R.g R.planReq = .ok (R.planEchoed l, (R.links l).echo R.O R.planDig)
/-- From Fair. -/
structure Lays : Prop where
  order : R.order.Perm R.S
  makers : R.makers.length = R.g.f + 1 ∧ R.g.Rising R.makers ∧ ∀ i ∈ R.makers, i ∈ R.S
  nonces : R.layout.nonces = R.sh.usable R.g R.S.length ∧ R.layout.width = R.g.f + 1 ∧ R.v < 2 ^ 32
  key : R.Places R.keyPlaces ∧ ∀ e ∈ R.keyPlaces, e.2 < R.sh.keyLots
  nonce : R.Places R.places ∧ ∀ e ∈ R.places, R.sh.keyLots ≤ e.2
  mark : cut R.marks (32 * R.v) 32 = short R.O "range-keys/mark" (padBytes (R.counted.nonceSum R.g R.layout R.v))
/-- From Deals: the shares of any f + 1 lots. -/
structure Gathers : Prop where
  share : ∀ L, R.Places L → Curve R.g.f 1280 (R.share L) ∧ R.share L 0 = List.ofFn (modq (R.total L).1)
  digests : ∀ L, R.Places L → ∀ l, ((R.held l).gather L).2.2 = L.flatMap fun e => (R.lot e.1 e.2).cm
  openings : ∀ L seed, R.Places L → R.counted.openings R.O R.g L (R.all fun l => pack (R.opening L l)) seed = (.ok (R.ops L), [])
  ops : ∀ L, R.Places L → (R.ops L).length = 51 * (R.g.f + 1) ∧ SeedsFit (R.ops L) ∧
    ∀ j < R.g.f + 1, cut (R.ops L) (51 * j) 51 = seedBytes (R.lot L[j]!.1 L[j]!.2).op
/-- From Deals. -/
structure Keys : Prop where
  opens : ∀ l ∈ R.S, (R.planEchoed l).open R.O R.g (R.tags R.planDig l) = .ok (R.keyOpened l, pack (R.opening R.keyPlaces l))
  key : R.planned.open R.O R.g (R.all fun l => pack (R.opening R.keyPlaces l)) (R.seed 0 8) = .ok (R.key, R.ops R.keyPlaces)
  vouch : ∀ l ∈ R.S, (R.keyOpened l).vouch R.O R.g (R.id l) (R.ops R.keyPlaces) (R.rnd l 9) =
    if (R.vouchSign l).toBool = true then .ok (R.signer l, got (R.vouchSign l)) else .error .Identity
/-- From Vouches. -/
structure Cards : Prop where
  card : R.key.card R.O R.g (R.all fun l => got (R.vouchSign l)) = .ok R.card
  check : checkCard R.O R.g R.card = .ok (R.pk, R.τ) ∧ R.card.length < 2 ^ 61
/-- From Deals. -/
structure Answers : Prop where
  request : R.key.request R.O R.g R.v R.ctx R.M = .ok (R.attempt, R.request)
  echo : ∀ l ∈ R.S, echo R.O R.g R.request R.v R.ctx R.M (R.signer l) =
    (.ok ((R.links l).echo R.O R.requestDig), R.signing .Echoed l)
  opens : ∀ l ∈ R.S, «open» R.O R.g (le 4 R.v ++ R.tags R.requestDig l) (R.signing .Echoed l) =
    (.ok (pack (R.opening R.places l)), R.signing .Held l)
  asks : ∀ seed, R.key.open R.O R.g R.attempt (R.all fun l => pack (R.opening R.places l)) seed = (.ok (R.ops R.places), R.asked)
  answer : (R.v + 1) * 2402 ≤ R.g.row.budget.val → ∀ l ∈ R.S, (answer R.O R.g (le 4 R.v ++ 1 :: R.ops R.places) (R.signing .Held l)).1 = .ok (pack (R.response l))
  share : ∀ l, (R.signing .Held l).nonces[R.v]!.share = R.share R.places l
  response : Curve R.g.f 1280 R.response ∧ R.response 0 = List.ofFn (modq (R.y.1 + scale R.c.2 R.s.1))
/-- The signer x is in the session of l, and has the index unused and room for it. -/
def Near (l : ℕ) (x : Signer) : Prop := x.session = R.session l ∧ x.plan = R.planDig ∧ x.tr = take 64 (R.O.h R.pk) ∧
  x.share = vec5 (R.share R.keyPlaces l) ∧ x.layout = R.layout ∧ R.v < x.nonces.length ∧ x.nonces[R.v]! = (R.nonces l)[R.v]! ∧
  ∀ j, x.ledger j + 2402 * 2 ^ 32 * (x.unknown R.v + 1) ≤ R.g.row.budget.val * 2 ^ 32
/-- The signer x with the nonce v at a stage after its echo. -/
def staged (st : range_keys.signer.Stage) (l : ℕ) (x : Signer) : Signer := x.put R.v (R.signing st l).nonces[R.v]!
/-- From Deals: signing from any later state. -/
structure Again : Prop where
  echo : ∀ l ∈ R.S, ∀ x, R.Near l x → echo R.O R.g R.request R.v R.ctx R.M x =
    (.ok ((R.links l).echo R.O R.requestDig), R.staged .Echoed l x)
  opens : ∀ l ∈ R.S, ∀ x, R.Near l x → «open» R.O R.g (le 4 R.v ++ R.tags R.requestDig l) (R.staged .Echoed l x) =
    (.ok (pack (R.opening R.places l)), R.staged .Held l x)
  answer : ∀ l ∈ R.S, ∀ x, R.Near l x →
    (answer R.O R.g (le 4 R.v ++ 1 :: R.ops R.places) (R.staged .Held l x)).1 = .ok (pack (R.response l))
  share : ∀ l x, R.Near l x → (R.staged .Held l x).nonces[R.v]!.share = R.share R.places l
/-- From Fair. -/
structure Combines : Prop where
  combine : ∀ r seed, Curve R.g.f 1280 r → R.key.combine R.O R.g R.asked (R.all fun l => pack (r l)) seed =
    .ok ((R.key.assemble R.found (r 0)).elim .missed (.signed · []))
  first : ∀ T (r : ℕ → Vals) seed, R.g.Rising T → R.g.f + 1 ≤ T.length → (∀ l, (r l).length = 1280) →
    let z := R.key.assemble R.found (atZero (points T) (T.map r) (R.g.f + 1))
    let out := R.key.combine R.O R.g R.asked (fill R.g T fun l => pack (r l)) seed
    (∀ σ, z = some σ → out = .ok (.signed σ [])) ∧ (z = none → T.length = R.g.f + 1 → out = .error .tooFew)
  assemble : FullBall R.c.1 → ∀ z₀ : Vec 5 Fq, let A := R.g.a.2; let r : ℤ := R.g.row.radius.val; let W := ShortLived.dec R.w
    let z := z₀ + modq (Nilas.unit (ShortLived.pick r A W))
    let u := A.app z - scale R.c.2 (scaleUp (high (image A R.s))); let h := Nilas.hintsFor u (ShortLived.steered r A W)
    (R.key.assemble R.found (List.ofFn z₀)).isSome ↔
      (∀ i, useHint (h i) (u i) = ShortLived.steered r A W i) ∧ size (centred z) < 524288 - 196 ∧ weight h ≤ 55
  verifies : ∀ z σ, R.key.assemble R.found z = some σ →
    Fips204.verify Fips204.ml65 Fips204.real Refine.Mldsa.used R.pk R.M σ R.ctx = some (some true)
  quiet : R.Quiet → (R.key.assemble R.found (List.ofFn (modq (R.y.1 + scale R.c.2 R.s.1)))).isSome
end Run
/-- The run that the inputs of the translated calls give. -/
def runOf (O : Oracles) (g : Group) (u : Inputs) : Run := ⟨O, g, u.S, fun l => identityOf (u.id l), fun l => bytes (u.lasting l).val,
  fun l k => bytes (u.seed l k).val, fun l k => bytes (u.rnd l k).val, shapeOf u.sh, Refine.Nilas.terms u.τ, bytes u.salt.val,
  u.v.val, bytes u.ctx.val, bytes u.M.val⟩
/-- A run of the witnesses, in the specification. -/
def Staged (off : List String) (sh : Shape) (P : Run → Prop) : Prop := Wide → ∃ X O domain list grp g u,
  @range_keys.shape.Group.new X domain list = .ok (.Ok grp) ∧ Under X O grp g ∧ Standard O g ∧ Hashed off O ∧ Honest O g u ∧
  g.n = 4 ∧ u.S.length = 3 ∧ shapeOf u.sh = sh ∧ u.later = (fun _ x => x) ∧ (u.v.val + 1) * 2402 ≤ g.row.budget.val ∧
  (runOf O g u).Vouches ∧ (runOf O g u).Quiet ∧ P (runOf O g u)
def Drawn : Prop := Staged [] ⟨1, 0, 0⟩ fun _ => True
def Chosen : Prop := Staged ["range-keys/rho", "range-keys/draw"] ⟨1, 48, 15⟩ fun R =>
  (∃ sk, Fips204.keyGen Fips204.ml65 Fips204.real .least Fips204.Witness.key65.seed = some (R.pk, sk)) ∧
    R.key.assemble R.found (List.ofFn (modq R.y.1)) = none ∧ let T := R.S.take (R.g.f + 1)
    ∃ l ∈ T, R.key.assemble R.found (atZero (points T) (T.map (Function.update R.response l (R.share R.places l))) (R.g.f + 1)) = none
theorem fair_of {O g u} (hg : g.Ok) (hs : Standard O g) (h : Honest O g u) : (runOf O g u).Fair := by
  refine ⟨hg, hs, h.rising, h.quorum, h.shape, h.allows, by simp [runOf], h.index, by simpa [runOf] using h.ctx,
    fun l hl => ⟨(h.ids l hl).1, (h.ids l hl).2.1, fun m r σ e => ?_⟩⟩
  obtain ⟨a, b, c⟩ := h.ids l hl
  obtain ⟨d, e⟩ := c m r σ (a ▸ e)
  refine ⟨d.trans ?_, a ▸ b ▸ e⟩
  rw [a]
  rcases hg.2.2.2.1 with s | s <;> simp [runOf, Group.sigLen, Refine.Nilas.sigLen, s]

/-! ## Lists with one entry for each party -/
variable {g : Group} {T : List ℕ}
theorem mem_parties {l : ℕ} : l ∈ g.parties ↔ 1 ≤ l ∧ l ≤ g.n := by
  rw [Group.parties, List.mem_range'_1]; omega
theorem parties_length (g : Group) : g.parties.length = g.n := by simp [Group.parties]
theorem parties_at {α : Type} [Inhabited α] (f : ℕ → α) {l : ℕ} (h : l ∈ g.parties) : (g.parties.map f)[l - 1]! = f l := by
  obtain ⟨a, b⟩ := mem_parties.1 h
  rw [getElem!_pos _ (l - 1) (by simp [Group.parties]; omega)]
  simp only [Group.parties, List.getElem_map, List.getElem_range']
  congr 1; omega
theorem fill_length (x : ℕ → Bytes) : (fill g T x).length = g.n := by rw [fill, List.length_map, parties_length]
theorem fill_at (x : ℕ → Bytes) {l : ℕ} (h : l ∈ g.parties) : (fill g T x)[l - 1]! = if l ∈ T then x l else [] := parties_at _ h
theorem fill_congr {x y : ℕ → Bytes} (h : ∀ l ∈ T, x l = y l) : fill g T x = fill g T y :=
  List.map_congr_left fun l _ => by split; exacts [h l ‹_›, rfl]
theorem rising_mem (h : g.Rising T) {l : ℕ} (hl : l ∈ T) : l ∈ g.parties := mem_parties.2 (h.2 l hl)
theorem parties_rising (g : Group) : g.Rising g.parties :=
  ⟨List.pairwise_lt_range', fun _ h => mem_parties.1 h⟩
/-- A rising list is the list of the parties that it holds. -/
theorem filter_eq (h : g.Rising T) {p : ℕ → Bool} (hp : ∀ l ∈ g.parties, p l = true ↔ l ∈ T) : g.parties.filter p = T :=
  List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ a b => absurd a (Nat.lt_asymm b))
    ((parties_rising g).1.filter _) h.1 ((List.perm_ext_iff_of_nodup ((rising_nodup (parties_rising g)).filter _) (rising_nodup h)).2
      fun l => by rw [List.mem_filter]; exact ⟨fun c => (hp l c.1).1 c.2, fun c => ⟨rising_mem h c, (hp l (rising_mem h c)).2 c⟩⟩)
theorem rising_length (h : g.Rising T) : T.length ≤ g.n := by
  rw [← filter_eq h (p := fun l => decide (l ∈ T)) fun _ _ => decide_eq_true_iff, ← parties_length g]
  exact List.length_filter_le ..
/-- Piece j of a list of pieces of one length. -/
theorem cut_flatMap {α β : Type} [Inhabited α] {L : List α} {f : α → List β} {m : ℕ} (h : ∀ a ∈ L, (f a).length = m) {j : ℕ}
    (hj : j < L.length) : cut (L.flatMap f) (m * j) m = f L[j]! := by
  induction L generalizing j with
  | nil => cases hj
  | cons a L ih =>
    have ha := h a (List.mem_cons_self ..)
    rw [List.flatMap_cons, cut]
    cases j with
    | zero => simpa using List.take_left' ha
    | succ j =>
      rw [Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' ha, List.getElem!_cons_succ]
      exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) (by simpa using hj)
theorem length_flatMap {α β : Type} {L : List α} {f : α → List β} {m : ℕ} (h : ∀ a ∈ L, (f a).length = m) :
    (L.flatMap f).length = m * L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb),
      List.length_cons, Nat.mul_succ, Nat.add_comm]
theorem got_ok {r : Except Abort Bytes} (h : r.toBool = true) : r = .ok (got r) := by cases r <;> first | rfl | cases h
variable {R : Run}
theorem Run.Fair.sizes (h : R.Fair) : 2 * R.g.f + 1 ≤ R.S.length ∧ R.S.length ≤ R.g.n ∧ R.g.n ≤ 128 := by
  obtain ⟨-, b, -, d, -⟩ := group_sizes h.ok
  have := h.quorum; rw [Group.quorum] at this
  exact ⟨by omega, rising_length h.rising, b⟩
theorem Run.mem_rest {i l : ℕ} : l ∈ R.rest i ↔ l ∈ R.S ∧ l ≠ i := by simp [Run.rest]
theorem Run.Joins.once_ok (h : R.Joins) {l : ℕ} (hl : l ∈ R.S) : oneTime R.O (R.onceSeed l) = .ok (R.once l) := by
  have := h.once l hl
  unfold Run.once
  cases e : oneTime R.O (R.onceSeed l) <;> rw [e] at this <;> first | rfl | cases this

/-! ## Values on polynomials -/
variable {f : ℕ}
theorem Low.const (a : Fq) : Low f fun _ => a := ⟨.C a, by simp, fun _ => by simp⟩
theorem Low.add {φ ψ : ℕ → Fq} (a : Low f φ) (b : Low f ψ) : Low f fun l => φ l + ψ l :=
  let ⟨P, p, e⟩ := a; let ⟨Q, q, e'⟩ := b
  ⟨P + Q, (Polynomial.natDegree_add_le ..).trans (max_le p q), fun l => by simp only [e, e', Polynomial.eval_add]⟩
theorem Low.mul_left {φ : ℕ → Fq} (a : Low f φ) (k : Fq) : Low f fun l => k * φ l :=
  let ⟨P, p, e⟩ := a
  ⟨Polynomial.C k * P, (Polynomial.natDegree_C_mul_le k P).trans p, fun l => by simp only [e, Polynomial.eval_mul, Polynomial.eval_C]⟩
theorem Low.mul_right {φ : ℕ → Fq} (a : Low f φ) (k : Fq) : Low f fun l => φ l * k := by
  simpa only [mul_comm] using a.mul_left k
theorem Low.sum {ι : Type} (s : Finset ι) {φ : ι → ℕ → Fq} (h : ∀ i ∈ s, Low f (φ i)) : Low f fun l => ∑ i ∈ s, φ i l := by
  induction s using Finset.induction_on with
  | empty => simpa using Low.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem Low.listSum {ι : Type} (L : List ι) {φ : ι → ℕ → Fq} (h : ∀ i ∈ L, Low f (φ i)) : Low f fun l => (L.map (φ · l)).sum := by
  induction L with
  | nil => simpa using Low.const 0
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (List.mem_cons_self ..)).add (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
theorem Curve.of_lt {len : ℕ} {r : ℕ → Vals} (hl : ∀ l, (r l).length = len) (h : ∀ k < len, Low f fun l => (r l)[k]!) :
    Curve f len r := ⟨hl, fun k => by
  by_cases c : k < len
  · exact h k c
  · simpa only [fun l => getElem!_neg (r l) k (by rw [hl]; exact c)] using Low.const (default : Fq)⟩
theorem Curve.append {m n : ℕ} {r u : ℕ → Vals} (a : Curve f m r) (b : Curve f n u) : Curve f (m + n) fun l => r l ++ u l :=
  ⟨fun l => by rw [List.length_append, a.1, b.1], fun k => by
    simp only [append_get!, a.1]; split; exacts [a.2 k, b.2 _]⟩
theorem Curve.cut {m : ℕ} {r : ℕ → Vals} (a : Curve f m r) {p n : ℕ} (h : p + n ≤ m) : Curve f n fun l => cut (r l) p n :=
  .of_lt (fun l => by rw [cut_length, a.1]; omega) fun k hk => by simpa only [cut_get _ _ _ _ hk] using a.2 _
theorem Curve.flatMap {ι : Type} {L : List ι} {m : ℕ} {r : ι → ℕ → Vals} (h : ∀ i ∈ L, Curve f m (r i)) :
    Curve f (m * L.length) fun l => L.flatMap (r · l) := by
  induction L with
  | nil => exact .of_lt (fun _ => rfl) fun _ hk => absurd hk (Nat.not_lt_zero _)
  | cons a L ih =>
    simp only [List.flatMap_cons, List.length_cons, Nat.mul_succ, Nat.add_comm _ m]
    exact (h a (List.mem_cons_self ..)).append (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
theorem Curve.range {n : ℕ} {φ : ℕ → ℕ → Fq} (h : ∀ k < n, Low f (φ k)) : Curve f n fun l => (List.range n).map (φ · l) :=
  .of_lt (fun _ => by simp) fun k hk => by simpa only [range_map_get _ hk] using h k hk

end Refine.RangeKeys.Honest
