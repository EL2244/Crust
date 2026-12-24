import Gyre.Async.Proof.Fallback.Twin
namespace Gyre.Async.Both
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

structure Move₃ (K A P : Type) extends Move₂ K A P where (Γ : Sid P A → ℕ → ℕ → A × A)
namespace Move₃
variable (μ : Move₃ K A P)
def add (s : Sid P A) (j : ℕ) (a : K) (v : Share A) : Share A := v.mapIdx fun k y => y + a • μ.Γ s j k
def msg (q : P) : Msg P A → Msg P A
  | .give s j v => .give s j (μ.add s j (μ.lag s ((positionIn s.committee q).getD 0)) v)
  | y => μ.toMove₂.msg y
def fact (x : Proc P A) : Fact P A → Fact P A
  | .given q s v => .given q s (μ.add s ((positionIn s.hd.target x.party).getD 0) (μ.lag s ((positionIn s.committee q).getD 0)) v)
  | .decoded s v => .decoded s (μ.add s ((positionIn s.hd.target x.party).getD 0) 1 v)
  | y => μ.toMove₂.fact (Move.position x) y
def proc (x : Proc P A) : Proc P A := { x with mem := x.mem.map (μ.fact x) }
def res (x : Proc P A) (r : Res P A) : Res P A :=
  { r with facts := r.facts.map (μ.fact x), posts := r.posts.map fun y => (y.1, μ.msg x.party y.2) }
def state (σ : State P A) : State P A :=
  { σ with procs := σ.procs.map μ.proc, net := σ.net.map fun y => { y with x := (y.x.1, μ.msg y.p y.x.2) } }
end Move₃
def Same₃ (c c' : Ctx K A P) : Prop :=
  Same { c with circ := { c.circ with bits := c'.circ.bits, omega := c'.circ.omega, tee := c'.circ.tee } } c'

structure Agrees₃ (c c' : Ctx K A P) (μ : Move₃ K A P) (x : Proc P A) : Prop where
  same : Same₃ c c'
  lay : μ.lay = c.layout
  positions : ∀ y ∈ x.mem, ∀ s, (match y with
    | .pts s' .. | .made s' .. | .sent s' .. | .got s' .. => s' = s | _ => False) → (x.joinedAt s).isSome
  pos : ∀ s j sh, c.live x s = some (j, sh) → 1 ≤ j
  checks : ∀ s st j pf, (x.firstProof s st 1 j = some pf ∨ x.heldProof s st 1 j = some pf) → μ.hon s j → pf.hashes = []
  join : ∀ s j, positionIn s.committee x.party = some j → x.approvesTask s →
    c'.shareFor (.only .joinAnyShare) (μ.proc x) s j = (c.shareFor .none x s j).map (μ.share s j)
  pass : ∀ s j sh i H l key item, c.live x s = some (j, sh) → Tests x s i H →
    c'.pass s i H l key item = c.pass s i H l key item
  point : ∀ s j sh i H l key item, c.live x s = some (j, sh) → Tests x s i H → c.pass s i H l key item →
    ∀ v ∈ c.layout s H.prev, c'.ptFrom s i H l key item v = c.ptFrom s i H l key item v + μ.lag s l • μ.Δ s H.b i v
  agree : ∀ s j sh i H l k, c.live x s = some (j, sh) → Tests x s i H → l ∈ s.members → l ≠ i →
    c'.agree s i H l k = c.agree s i H l k
  keyed : ∀ s j sh i H l (key item : List A), c.live x s = some (j, sh) → Tests x s i H → l ∈ s.members → l ≠ i →
    c.agree s i H l (key.headD 0) → ∀ v ∈ c.layout s H.prev,
      c'.ptFrom s i H l key item v = c.ptFrom s i H l key item v + μ.lag s l • μ.Δ s H.b i v
  failed : ∀ s b i q, .failed s b i q ∈ x.mem → s.party i = some q → ∀ l key u, c'.strm s b i l key u = c.strm s b i l key u
  relayed : ∀ s j sh b i hs, c.live x s = some (j, sh) → memberSet s hs → hs.length = 2 * s.f + 1 →
    (∀ r ∈ hs, (Ctx.relayFrom x s b i r).isSome) → μ.Δ s b i = 0
  lag : ∀ s j sh hs, c.live x s = some (j, sh) → memberSet s hs → hs.length = s.f + 1 → ∀ a : A,
    c.I.interp hs (fun h => μ.lag s h • a) j = μ.lag s j • a
  pub : ∀ s st run, c'.pubFor .none (μ.proc x) s st run = c.pubFor .none x s st run
  outcome : ∀ s r, c'.outcome .none (μ.proc x) s r = c.outcome .none x s r
  len : ∀ s pub st pt pt', (c'.stepVals .none s pub st pt').length = (c.stepVals .none s pub st pt).length
  weight : ∀ s ds st j hs, c.weight s ds st j (μ.hashes s st j hs) = c.weight s ds st j hs
  sum : ∀ s k sh st pub j pf xs salt, c.live x s = some (k, sh) → c.mulOn .none x s st 2 = some pub →
    x.heldProof s st 2 j = some pf → pf.hashes[k - 1]? = some (xs, salt) →
    let w := c.weight s pub.deals st j pf.hashes; let xs' := μ.vec s st j k xs
    weighted w xs'.dropLast + xs'.getLastD 0 = weighted w xs.dropLast + xs.getLastD 0
  cor : ∀ s q, c.cor q → μ.lag s ((positionIn s.committee q).getD 0) = 0 ∨ q ∉ s.committee.ps ∨ ¬ x.approvesTask s
  target : ∀ s j, x.approvesTask s → s.hd.kind ≠ .sign → s.party' j = some x.party → positionIn s.hd.target x.party = some j
  gives : ∀ q s v, .given q s v ∈ x.mem → x.approvesTask s ∧ q ∈ s.committee.ps
  poly : ∀ s, x.approvesTask s → μ.lag s 0 = 1 ∧ (∀ a : A, IsPoly K s.f fun h => μ.lag s h • a) ∧ s.n ≤ c.I.N ∧ s.committee.ps.Nodup
  ack : ∀ s j v, positionIn s.hd.target x.party = some j → x.decodedAt s = some v →
    binaryOpenings (μ.add s j 1 v) = binaryOpenings v
  joined : ∀ s j sh, c.live x s = some (j, sh) → positionIn s.committee x.party = some j ∧ x.approvesTask s
  resealed : ∀ s j v, positionIn s.hd.target x.party = some j → x.decodedAt s = some v →
    x.has (.obj x.party (.ack s x.life (c.encryptShare x.party s j x.life v))) →
    c'.encryptShare x.party s j x.life (μ.add s j 1 v) = c.encryptShare x.party s j x.life v
structure Values₃ (c c' : Ctx K A P) (μ : Move₃ K A P) (x : Proc P A) (b : Local P A) : Prop where
  deal : ∀ s j sh n keys N prev, b = .deal (.deal s n keys N) → c.live x s = some (j, sh) → c.prevFor .none x s n = some prev →
    c'.mkHeader s j prev N keys (μ.share s j sh) = c.mkHeader s j prev N keys sh ∧
    (∀ l ∈ s.members, l ≠ j → c'.mkItem s j prev N keys (μ.share s j sh) l = c.mkItem s j prev N keys sh l) ∧
    ∀ v ∈ c.layout s prev, c'.dealPt s j prev N keys (μ.share s j sh) v j =
      c.dealPt s j prev N keys sh v j + μ.lag s j • μ.Δ s (prev.length + 1) j v
  vals : ∀ s j sh st pub, b = .arith (.toKings s st) ∨ b = .arith (.showPts s st) → c.live x s = some (j, sh) →
    c.gate .none x s st 1 = some pub → c.modeOn .none s pub st ≠ .mul → st ≠ .give →
    c'.stepVals .none s pub st (c'.myPt (μ.proc x) s) = c.stepVals .none s pub st (c.myPt x s)
  parts : ∀ s j sh st pub k, b = .arith (.part s st) → c.live x s = some (j, sh) → c.gate .none x s st 1 = some pub →
    c.modeOn .none s pub st = .mul → j ∈ groupOf s.f (Ctx.dealersOn .none s pub) k →
    k ∈ kings (Ctx.dealersOn .none s pub) (c.listLen .none x s pub st) → Ctx.hasKeys .none x s pub j k →
    let key i l := (Ctx.keyHere .none x s pub j (i, l)).getD 0
    c'.partVals .none s st (Ctx.dealersOn .none s pub) k j (c'.stepVals .none s pub st (c'.myPt (μ.proc x) s)) key =
      c.partVals .none s st (Ctx.dealersOn .none s pub) k j (c.stepVals .none s pub st (c.myPt x s)) key
  check : ∀ s j sh st pub dg, b = .arith (.check s st) → c.live x s = some (j, sh) → c.mulOn .none x s st 1 = some pub →
    x.heldDigest s st = some dg →
    c'.checkOn .none s pub st j dg (c'.myPt (μ.proc x) s) = c.checkOn .none s pub st j dg (c.myPt x s)
  ends : ∀ s j sh st run pub h pf, b = .arith (.endsShow s st run h) → c.live x s = some (j, sh) →
    c.mulOn .none x s st run = some pub → x.heldProof s st run h = some pf →
    c'.endsOn .none s pub st run h (μ.proof s st h pf) (c'.myPt (μ.proc x) s) = c.endsOn .none s pub st run h pf (c.myPt x s)
  mul : ∀ s j sh st pub salts, b = .arith (.mulSend s st salts) → c.live x s = some (j, sh) → c.gate .none x s st 2 = some pub →
    c'.proofOn .none s pub st j (c'.myPt (μ.proc x) s) (salts.mapIdx fun k v => if μ.hon s j && μ.hon s (k + 1) then 0 else v) =
      μ.proof s st j (c.proofOn .none s pub st j (c.myPt x s) salts)
  king : ∀ s k sh st pub js m zs, b = .arith (.mulKing s st js m) → c.live x s = some (k, sh) → c.mulOn .none x s st 2 = some pub →
    (js.mapM fun j => (c.takeVec .none x s st k pub.deals m j).map fun z => (j, z)) = some zs → ∀ g < m,
    c.I.interp js (fun h => ((zs.lookup h).map fun z => (μ.vec s st h k z.2).getD g 0).getD 0) 0 =
      c.I.interp js (fun h => ((zs.lookup h).map fun z => z.2.getD g 0).getD 0) 0
  give : ∀ s i sh j pub, b = .out (.give s j) → c.live x s = some (i, sh) → c.gate .none x s .give 1 = some pub →
    c'.giveVals .none s pub j (c'.myPt (μ.proc x) s) = μ.add s j (μ.lag s i) (c.giveVals .none s pub j (c.myPt x s))
  encrypted : ∀ s j v, b = .out (.ack s) → positionIn s.hd.target x.party = some j → x.decodedAt s = some v →
    c'.encryptShare x.party s j x.life (μ.add s j 1 v) = c.encryptShare x.party s j x.life v
end Gyre.Async.Both
