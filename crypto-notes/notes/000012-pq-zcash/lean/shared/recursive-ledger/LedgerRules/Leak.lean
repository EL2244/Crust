import LedgerRules.LeakFn
/-! L0: the leak functions on the games' ideal execution (List Ev, oldest first).
    Names of honest notes come from the request (key, value, note seed, plan), never from the design. -/
namespace LedgerRules.AllowedLeakage

structure Node where
  path : List Nat
  ep : Nat
  cls : Nat                               -- first block with the same anchor
  sig : Nat × Nat × List (List Nm)
  fs : List Form
  tag : Nat := 0                          -- tag epoch of an anchor here
  deriving Inhabited

structure PlanR where
  p : Nat
  q : Plan
  part : Plan
  src : Option Ev                         -- request and coin tape: equal ones give equal words
  no : Nat                                -- why the tally refuses it (0: it does not)
  closed : Bool := false
  signed : Nat := 0                       -- presses so far
  fee : Bool := true                      -- holds the fee note's opening
  got : List Plan := []                   -- the parts it joined
  mixed : Bool := false                   -- a part of the coalition among them
  opn : Nat := 0                          -- no, when it was opened
  deriving Inhabited

/-- What a design declares in public. (Caps and joint payments are bounded by the games.) -/
structure Decl where
  wait : Nat := 0     -- blocks above a note before it is credited (the design's wait)
  lag : Nat := 1      -- the design's lag, at least 1: an anchor has the epoch of the block lag - 1 below it
  lax : Nat := 0      -- reasons of refusal that the design declares lax (only 2, 16, 32, 64, 128, 256, 2048 count)

/-- The tally: the games' own record of plans, packs, blocks and credits, on the names of the requests. It gives each honest move a verdict and writes the events that L0 reads. -/
structure Tab where
  d : Decl := {}
  plans : List PlanR := []
  packs : List (Stamp × Nat) := []
  asks : List (List (List (Nat × Src))) := []
  nodes : List Node := [⟨[0], 0, 0, (0, 0, []), [], 0⟩]
  got : List (INote × Note) := []
  inbox : List (Acct × Note × Nat) := []
  credits : List (Acct × Nat × Nat) := []
  bad : List Nat := []
  wrote : List Nat := []                  -- seeds that were out when the coalition last wrote a block, pack or note
  hit : Bool := false                     -- a request outside the class
  nos : List (Nat × Bool) := []           -- the tally's reasons and the design's verdict (not read by the leak)
  out : List LEv := []

/-- reasons: 1 no such object or credit, 2 input not live, 4 balance or fee note, 8 fee over cap, 16 not provable,
    32 mined already, 64 lift, merge or cut rule, 128 anchor, 256 repeat in the window, 512 outside effects, 1024 parts missing,
    2048 an earlier note of the class, 4096 declared wait -/
def why (l : List (Bool × Nat)) (up : List Nat := []) : Nat := (l.map fun x => if x.1 then 0 else x.2).sum ||| up.foldl (· ||| ·) 0
def cp (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b
def mkNote (k : Option Acct) (v s g kind : Nat) (hk := 0) : Note :=
  ⟨2 * cp (cp s g) (cp v (match k with | some a => 2 * cp a.1 a.2 + 1 | none => 2 * hk)), k, v, s, g, kind, hk⟩
def atFee (p : Plan) (v : Nat) : Note := mkNote p.chg.key v p.chg.cls p.chg.grp 1 p.chg.hk
def tags (f : Form) : List Nm := .cm f.chg.id :: f.p.acts.flatMap fun a => (pair onCore a f.e).flatMap fun d => d.words.map (·.2)
def sameSet (a b : List Nm) : Bool := a.all b.contains && b.all a.contains
def samePlan (p q : Plan) : Bool := p.f = q.f && p.pub = q.pub && p.ext = q.ext && p.len = q.len && p.memo = q.memo &&
  sameSet (p.acts.map fun a => .plnW a.r a.i) (q.acts.map fun a => .plnW a.r a.i)
def sameForm (f g : Form) : Bool := samePlan f.p g.p && f.fee = g.fee && sameSet (tags f) (tags g)
def made (f : Form) : List Note := (f.p.acts.filter (!·.spend)).map (·.n) ++ if f.p.f % 2 = 0 then [f.chg] else []
/-- plan words only -/
def bare (f : Form) : Form := { f with e := 0, skip := f.p.f :: f.p.acts.map (·.r), sigs := [] }
def nodup [BEq α] (l : List α) : Bool := l.eraseDups.length = l.length
/-- o's anchor is n's or lies inside it: the stamps since the last tick begin alike -/
def under (o n : Node) : Bool := o.sig.1 = n.sig.1 && o.sig.2.1 = n.sig.2.1 && o.tag = n.tag && o.sig.2.2.length ≤ n.sig.2.2.length &&
  (o.sig.2.2.zip n.sig.2.2).all fun x => sameSet x.1 x.2
namespace Tab
variable (t : Tab)
def plan (r : Nat) : PlanR := (t.plans[r]?).getD { (default : PlanR) with no := 1 }
def pack (v : Nat) : Stamp × Nat := (t.packs[v]?).getD (default, 1)
def node (b : Nat) : Node := (t.nodes[b]?).getD default
/-- the ledger's state follows a step that is refused for lax reasons alone -/
def takes (no : Nat) : Bool := no &&& t.d.lax &&& 2546 = no
/-- the named note, and whether it exists -/
def ref : NRef → Note × Bool
  | .out r i => let x := t.plan r; let o := (x.part.acts.filter (!·.spend))[i]?; ((o.map (·.n)).getD default, t.takes x.no && o.isSome)
  | .chg r f => let x := t.plan r; (atFee x.q (x.q.cap - f), t.takes x.no && x.closed && x.fee)
  | .got k => (((t.got[k]?).map (·.2)).getD default, k < t.got.length)
def chain (b : Nat) : List Node := (t.node b).path.reverse.map t.node
def born (b : Nat) (n : Note) : List Nat := ((t.chain b).filter (·.fs.any fun f => (tags f).contains (.cm n.id))).map (·.ep)
def shown (k : Node) (n : Note) (e : Nat) : Bool := k.fs.any fun f => (tags f).contains (.nf n.key (nfc onCore n) 0 e)
/-- inclusion under block b, exclusion from birth to e - 1 -/
def since (b e : Nat) (n : Note) : Option Nat := (t.born b n).find? fun i => (t.chain b).all fun k => k.ep < i || k.ep ≥ e || !shown k n k.ep
def provable (b e : Nat) (n : Note) : Bool := (t.since b e n).isSome
def live (b : Nat) (n : Note) : Bool := let e := (t.node b).ep
  t.provable b e n && (t.chain b).all fun k => k.ep + 1 < e || !(shown k n e || shown k n (e + 1))
def credited (b : Nat) (a : Acct) (n : Note × Bool) : Bool :=
  n.2 && t.credits.any fun y => y.1 = a && y.2.1 = n.1.id && (t.node b).path.contains y.2.2
/-- the stamps ks that can be mined on the chain at block b -/
def minable (b e : Nat) (ks : List Stamp) : Nat :=
  let ch := t.chain b
  let fs := ks.flatMap (·.forms)
  let coins := ((ch.flatMap (·.fs) ++ fs).map (·.p.ext.coin)).filter (· > 0)
  let win := (ch.filter (·.ep + 1 ≥ e)).flatMap (·.fs.flatMap tags)
  why [(ks.all fun k => ch.any fun n => n.cls = (t.node k.anchor).cls && n.tag + 1 ≥ e, 128),
    (nodup (fs.flatMap tags) && (fs.flatMap tags).all (!win.contains ·) && nodup (fs.map fun f => fs.findIdx (samePlan f.p ·.p)), 256),
    (nodup coins && fs.all fun f => f.coin && (f.p.ext.till = 0 || ch.length - 1 ≤ f.p.ext.till) && (f.p.ext.coin > 0 || f.p.pub + f.fee ≥ 0), 512),
    (fs.all (·.skip.isEmpty), 1024)]
def owed (fs : List Form) : LEv := .notes ((fs.flatMap made).filter fun n => n.key.all (t.bad.contains ·.1))
def emit (x : LEv) : Tab := { t with out := x :: t.out }
/-- a refused object shows the refusal; in L0+ also the reasons and, if all are lax, what it would have been -/
def emit? (on : On) (x : LEv) (no : Nat) : Tab :=
  t.emit (if no = 0 || !on .verdict then x else if on .would then .both (if t.takes no then x else .no x.to) (.own (100 + no)) else .no x.to)
def told (f : LEv → Bool) : Bool := (t.out.flatMap flat).any fun x => x.to != [] && f x
def clsOut (n : Note) : Bool := t.told fun
  | .seed c => c = n.cls | x@(.notes _) | x@(.job ..) | x@(.plan ..) => (notesOf x).any (·.cls = n.cls) | _ => false
/-- a note of a hostile form or delivery: its earlier name (if its class word is out); else the class word by the class the design reports (if that is out), the blind its own -/
def old (n : INote) : Option NRef := n.ref.filter fun x => x != .got t.got.length && t.clsOut (t.ref x).1
def ext (n : INote) : Note := match t.old n with
  | some x => (t.ref x).1
  | none => let c := ((((n.clsRef.filter (· != .got t.got.length)).map (t.ref · |>.1)).filter t.clsOut).map (·.cls)).getD (4 * n.id + 3)
    { mkNote n.owner n.value c (4 * n.id + 3) 0 with id := 2 * n.id + 1 }
def mark (no : Nat) (core : Bool) : Tab := { t with nos := (no, core) :: t.nos }
/-- the coalition may hit a hidden request by words taken elsewhere: a note whose seed is out but that is neither shown nor mined; a shown seed that names no note; the txid of a job or empty plan whose memo another plan carries -/
def loose : Bool := let os := (t.plans.filter (t.takes ·.opn)).flatMap fun y => (y.part.acts.filter (!·.spend)).map (·.n)
  let twice (p : Plan) := p.len > 0 && t.plans.any fun y => y.q.me != p.me && y.q.len > 0 && y.q.memo = p.memo
  (t.plans.any fun y => y.q.acts.isEmpty && t.clsOut y.q.chg && twice y.q) || (os.any fun n => t.clsOut n && (t.told (fun | .seed c => c = n.cls | _ => false) || os.any fun m => m != n && m.cls = n.cls) &&
    !t.out.any (fun | .notes l | .both (.notes l) _ => l.contains n | _ => false) && !t.nodes.any (·.fs.any fun f => f.p.me % 2 = 0 && (made f).contains n)) ||
  t.told fun | .seed c => os.all (·.cls != c) | .job _ f _ => twice f.p | _ => false
def write : Tab := { t with hit := t.hit || t.loose, wrote := (t.out.flatMap flat).flatMap fun | .seed c => [c] | x => ((notesOf x).filter t.clsOut).map (·.cls) }
def depth (b : Nat) (n : Note) : Nat := (t.chain b).reverse.findIdx (·.fs.any fun f => (tags f).contains (.cm n.id))
/-- a stamp as shown; an offer is known by its number -/
def anc (on : On) (k : Stamp) : Stamp := if k.own.head?.any (· > 0) then { k with forms := [] } else if on .ancBlock then k else { k with anchor := (t.node k.anchor).cls }
end Tab

/-- One move. The design's ok is read only to follow the public ledger. -/
def lowerEv (on : On) (t : Tab) : Ev → Tab
  | .plan _ p tip ins outs pub cap chg memo len ext hk tape core =>
    let src := some (Ev.plan 0 p tip ins outs pub cap chg memo len ext hk (if tape = 0 then t.out.length + 2 else tape) true)
    let r := 2 * t.plans.findIdx (·.src = src)     -- honest plans have even names
    let is := ins.map fun x => (t.ref x.2).1
    let os := outs.zipIdx.map fun (o, i) => let c := if o.2.2 = 0 then 4 * cp r i + 1 else 4 * o.2.2; mkNote o.1 o.2.1 c c 0 (hk.getD i 0)
    let acts := (is.map (true, ·) ++ os.map (false, ·)).zipIdx.map fun (x, i) => (⟨r, i, x.1, x.2⟩ : Act)
    let q : Plan := ⟨acts, r, cap, pub, if len = 0 then 0 else memo, len, ext, mkNote chg cap (4 * r + 2) (4 * r + 2) 1 (hk.getD outs.length 0), r, []⟩
    let no := why [(ins.all fun x => t.credited tip x.1 (t.ref x.2), 1), (nodup is && is.all (t.live tip), 2)]
    let hit := t.hit || !nodup (os.map (·.cls)) || os.any fun n => t.wrote.contains n.cls && t.plans.all fun y => !t.takes y.opn || y.part.acts.all (·.n != n)  -- a copy or twin may have come first
    ({ t with plans := t.plans ++ [PlanR.mk p q q src no false 0 true [] false no], hit }.mark no core).emit .hid
  | .part r to => t.emit? on (.plan .part to (t.plan r).part) (t.plan r).no
  | .join r hon hos ord core =>
    let x := t.plan r
    let ps := hon.map fun i => (t.plan i).part
    let pos := (x.q :: ps).filter (·.cap > 0)
    let h := 2 * cp 0 ((ps.map (·.me)).foldl min x.q.me) + 1     -- names the coalition's fee note
    let f := pos.head?.getD (if hos = 0 then x.q else { x.q with f := h, cap := 1, chg := mkNote none 1 (4 * h + 2) (4 * h + 2) 1 })
    let q : Plan := { x.q with acts := x.q.acts ++ ps.flatMap (·.acts), f := f.f, cap := f.cap, chg := f.chg, ord }
    let no := why [(pos.length ≤ 1 && if hos > 0 then core   -- all parts were seen (joinOk)
      else q.net = q.pub && (pos.length = 1 || ps.isEmpty) && (!q.acts.isEmpty || q.pub = 0), 4)]
      ((r :: hon).map fun i => (t.plan i).no)
    let y : PlanR := { x with q, no, closed := true, fee := (on .wide && q.f != h) || q.f = q.me, got := ps, mixed := hos > 0 }
    ({ t with plans := t.plans.set r y }.mark no core).emit (if hos = 0 then .hid else .own (5 + core.toNat))
  | .press r to _ => let x := t.plan r
    { t with plans := t.plans.set r { x with signed := x.signed + x.closed.toNat } }.emit? on (.plan .press to x.q) (why [(x.closed, 1)] [x.no])
  | .pressX p => t.emit (.oracle p)
  | .prove v r fee tip a e help core =>
    let x := t.plan r
    let got (b : Nat) := (help.map t.pack).findSome? fun k => k.1.forms.head?.filter fun h =>
      (t.node k.1.anchor).cls = (t.node a).cls && samePlan h.p x.q && !h.skip.contains b && (x.fee || h.skip.contains x.q.f || h.fee = fee)
    let own := (x.q.acts.filter fun c => c.spend && c.r = x.q.me).map (·.n)
    let no := why [(x.signed > 0, 1), (fee ≤ x.q.cap || !x.fee, 8), (own.all (t.provable a e), 16), ((t.chain tip).all (·.fs.all (!samePlan x.q ·.p)), 32)]
      (x.no :: help.map fun v => (t.pack v).2)
    let bs := (if on .wide then (x.q.acts.filter (·.spend)).map (·.r) else x.q.f :: x.q.acts.map (·.r)).eraseDups.erase x.q.me
    let f : Form := ⟨x.q, e, fee, atFee x.q (x.q.cap - fee), bs.filter (got · |>.isNone),
      (x.q.me, cp r x.signed) :: bs.filterMap fun b => ((got b).bind (·.sigs.lookup b)).map (b, ·),
      x.q.ext.coin % 2 = 0 || x.q.ext.coin / 2 % 256 = x.p || help.any fun v => (t.pack v).1.forms.any fun h => samePlan h.p x.q && h.coin⟩
    let mix : List Int := if x.mixed then 0 :: help.flatMap fun u => (t.pack u).1.own else []
    let odd := help.any fun u => let k := (t.pack u).1   -- a helper of another plan or of the coalition
      (!x.mixed && !k.own.isEmpty) || k.forms.any (!samePlan ·.p x.q)
    ({ t with packs := t.packs ++ [(Stamp.mk a [f] v mix, no)], hit := t.hit || odd }.mark no core).emit .hid
  | .job r _ fee a to => let x := t.plan r
    t.emit? on (.job to ⟨x.q, 0, fee, x.q.chg, [], [], true⟩ (t.anc on ⟨a, [], 0, []⟩).anchor) (why [(x.closed, 1)] [x.no])
  | .send v to => let k := t.pack v; t.emit? on (.both (.send to (t.anc on k.1)) (t.owed k.1.forms)) k.2
  | .agg v _ tip op args core =>
    let ks := args.map fun v => (t.pack v).1
    let c (k : Stamp) := (t.node k.anchor).cls
    let (k, ok) : Stamp × Bool := match op, ks with
      | .lift d, [k] => let a := ((t.node tip).path[d]?).getD 0
        ({ k with anchor := a, rel := if (t.node a).cls = c k && k.own.isEmpty then k.rel else v }, d < (t.node tip).path.length && (t.node tip).ep ≤ (t.node a).ep + 1 &&
          (t.chain a).any fun n => under (t.node k.anchor) n && n.tag = (t.node a).tag)
      | .merge, k :: _ => (⟨((ks.find? (·.own.isEmpty)).getD k).anchor, ks.flatMap (·.forms), if ks.length = 1 then k.rel else v, ks.flatMap (·.own)⟩,
        ks.all (fun x => c x = c k && x.forms.all (·.skip.isEmpty)) && nodup (ks.flatMap (·.forms.flatMap tags)))
      | .cut, [k, x] => (⟨k.anchor, k.forms.take 1 ++ k.forms.tail.filter fun f => !x.forms.any (sameForm f), v, k.own ++ x.own.map (-·)⟩,
        c x = c k && x.forms.all fun f => k.forms.tail.any (sameForm f))
      | _, _ => default
    let no := if ks.all (·.own.isEmpty) then why [(ok, 64)] (args.map fun v => (t.pack v).2) else why [(core, 1)]  -- all seen (mixOk)
    ({ t with packs := t.packs ++ [(k, no)], hit := t.hit || ks.any (!·.own.isEmpty) }.mark no core).emit .hid
  | .ask s a tip n pl to core =>
    let m := (t.ref n).1
    let ok := t.credited tip a (t.ref n)
    let srcs := (if pl.real then [Src.nf m] else []) ++ (List.range pl.decoys).map fun i => if pl.det then .nf m (i + 1) else .decoy s i
    let old (i : Nat) := ((pl.extend.bind (t.asks[·]?)).bind (·[i]?)).getD []
    let ls := srcs.zipIdx.map fun (v, i) => (old i, (List.range' pl.lo (pl.hi - pl.lo)).map (·, v))
    let born := if pl.birth then (t.since tip (t.node tip).ep m).toList.map (·, Src.cm m) else []
    let x : LEv := if pl.mode = 0 then .both (.list to pl.sess pl.lo ls) (.read to pl.srv 0 false born)
      else .read to pl.srv pl.sess (pl.mode = 1) (born ++ ls.flatMap (·.2))
    ({ t with asks := t.asks ++ [if ok && pl.mode = 0 then ls.map fun (l : List (Nat × Src) × List (Nat × Src)) => l.1 ++ l.2 else []] }.mark
      (why [(ok, 1)]) core).emit? on x (why [(ok, 1)])
  | .absorb _ _ _ hon => if hon then { t with packs := t.packs ++ [(default, 1)] }.emit .hid else t.emit (.own 1)
  | .block b par e packs forms hon ok =>
    let ks := packs.map fun v => (t.pack v).1
    let pure := hon && ks.all (·.own.isEmpty)
    let forms := forms.map fun f => { f with tag := min e (max f.tag (e - 1)) }
    let fs : List Form := if pure then ks.flatMap (·.forms) else forms.zipIdx.map fun (f, i) => match f.plan with
      | some r => let q := (t.plan r).q; ⟨q, f.tag, f.fee, atFee q (q.cap - f.fee), [], [(q.me, cp r (t.plan r).signed)], true⟩
      | none => let r := 2 * cp b i + 1
        let c := (f.chg.head?.map t.ext).getD default
        let acts := (f.ins.map (true, ·) ++ f.outs.map (false, ·)).zipIdx.map fun (x, j) => (⟨r, j, x.1, t.ext x.2⟩ : Act)
        ⟨⟨acts, r, 0, f.pub, 0, 0, f.ext, c, r, []⟩, f.tag, f.fee, c, [], [], true⟩
    let hs := fs.filter (·.p.me % 2 = 0)
    let up := t.node par
    let tag := if t.d.lag ≤ 1 then e else (t.node (up.path.getD (t.d.lag - 2) 0)).ep
    let new : List (List Nm) := if pure then ks.map (·.forms.flatMap tags) else fs.map fun _ => [.fresh b]
    let used := if pure then [] else forms.flatMap fun f =>
      [f.ins, f.outs, f.chg].zipIdx.flatMap fun (l, k) => l.map fun n => (f.pos, f.tag, if k = 0 || (t.old n).isSome then k else k + 3, t.ext n)
    let sig : Nat × Nat × List (List Nm) := if e = up.ep && tag = up.tag then (up.sig.1, e, up.sig.2.2 ++ new) else (up.cls, e, new)
    let cls := ((t.nodes.find? fun n => n.sig.1 = sig.1 && n.sig.2.1 = e && n.tag = tag &&
      n.sig.2.2.length = sig.2.2.length && (n.sig.2.2.zip sig.2.2).all fun x => sameSet x.1 x.2).map (·.cls)).getD b
    let mail := (hs.flatMap made).filterMap fun (n : Note) => n.key.map (·, n, b)
    let u : Tab := if !ok then t else { t with nodes := t.nodes ++ [Node.mk (b :: up.path) e cls sig fs tag], inbox := t.inbox ++ mail }
    let more : LEv := .both (.both (.held (if pure then [] else hs.map bare)) (t.owed hs))
      (.used used (if pure then [] else forms.filterMap fun f => f.plan.map fun r => (f.pos, (t.plan r).q.f)))
    let no := if pure then why [] (t.minable par e ks :: packs.map fun v => (t.pack v).2) else why [(ok, 1)]  -- all seen (mixOk)
    let u := { u with hit := u.hit || (!pure && t.loose) || (ks.any (·.own.contains 0) && ks.any fun k => !t.told fun | .send _ s => s.rel = k.rel | _ => false) }
    if hon then (u.mark no ok).emit? on (.both (.block 0 par e (ks.map (t.anc on))) more) no
    else { u.write with hit := t.write.hit }.emit (.both (.own 2) more)
  | .offer v holds =>
    let fs : List Form := (holds.mergeSort fun a b => a.1 < b.1 || a.1 = b.1 && a.2.1 ≤ b.2.1).map fun (r, fee, _) => let q := (t.plan r).q   -- plan words only
      ⟨q, 0, fee, atFee q (q.cap - fee), q.f :: q.acts.map (·.r), [], true⟩
    { t.write with packs := t.packs ++ [(Stamp.mk 0 fs v [t.out.length + 1], 0)] }.emit (.both (.send [.chain] ⟨0, [], v, []⟩) (.held fs))
  | .deliver a n tip =>
    let m := t.ext n
    { t.write with got := t.got ++ [(n, m)], inbox := t.inbox ++ [(a, m, tip)] }.emit (.both (.notes [m]) (.used [(0, 0, 3, m)] []))
  | .credit a n tip core =>
    let (m, ex) := t.ref n
    let box := ((t.inbox.filter fun x => x.1.1 = a.1 && (t.node tip).path.contains x.2.2).map fun x => (x.1, x.2.1))
    let no := why [(ex && box.contains (a, m) && m.key = some a && t.born tip m != [], 1), (t.live tip m, 2), (t.depth tip m ≥ t.d.wait, 4096),
      ((box.takeWhile (· != (a, m))).all fun y => y.2.key != m.key || y.2.cls != m.cls, 2048)]
    ((if t.takes no then { t with credits := (a, m.id, tip) :: t.credits } else t).mark no core).emit
      (match n with | .got _ => if t.credited tip a (m, ex) then .hid else .credit (t.takes no) | _ => .hid)
  | .reveal x => match x with
    | .pk a => t.emit (.pk a) | .pak a | .host a => t.emit (.pak a)
    | .seed p =>
      let sent : List LEv := (t.plans.filter fun y => on .sent && y.p = p && t.takes y.no).map fun y => .plan .plan [.chain] y.q
      let box : List Note := (t.inbox.filter (·.1.1 = p)).map (·.2.1)
      { t with bad := p :: t.bad }.emit (sent.foldl .both (.both (.party p) (.notes box.eraseDups)))
    | .note i => t.emit? on (.notes [(t.ref i).1]) (why [((t.ref i).2, 1)] (match i with | .out r _ | .chg r _ => [(t.plan r).no] | _ => []))
    | .nseed k => t.emit (.seed (4 * (k + 1)))
    | .plan r =>
      let y := t.plan r
      let ps : List LEv := if on .wide then [] else y.got.map (.plan .part [.chain] ·)
      t.emit? on (ps.foldl .both (.plan .plan [.chain] y.q (y.signed > 0))) (why [(y.closed, 1)] [y.no])
    | .disk .. => t.emit (.own 4)      -- outside both classes below
  | .nop => t.emit .hid

/-- the kind of move, shown with every seen event -/
def kind : Ev → Nat
  | .plan .. => 0 | .part .. => 1 | .join .. => 2 | .press .. => 3 | .pressX .. => 4 | .prove .. => 5 | .job .. => 6 | .send .. => 7
  | .agg .. => 8 | .ask .. => 9 | .absorb .. => 10 | .block .. => 11 | .offer .. => 12 | .deliver .. => 13 | .credit .. => 14 | .nop => 15
  | .reveal x => match x with
    | .pk _ => 16 | .pak _ => 17 | .host _ => 18 | .seed _ => 19 | .note _ => 20 | .disk .. => 21 | .plan _ => 22 | .nseed _ => 23
def lower (on : On) (X : List Ev) (d : Decl := {}) : List LEv :=
  ((X.foldl (lowerEv on) { d }).out.reverse.zip X).map fun (x, e) => .both x (.own (kind e))
def leakNm (on : On) (C : List Role) (X : List Ev) (d : Decl := {}) : Doc Nm := leakN on (.chain :: C) (lower on X d)
end AllowedLeakage

/-- The leak with a chosen set of items. The chain is public. -/
def leakOf (on : AllowedLeakage.On) (d : AllowedLeakage.Decl := {}) : Leak := fun C X => AllowedLeakage.number (AllowedLeakage.leakNm on C X d)
/-- L0, the target leakage. ord lists a plan's actions in the order of the shuffle box; for a uniform order it adds nothing. -/
def leakBaseD (d : AllowedLeakage.Decl) : Leak := leakOf (fun i => AllowedLeakage.onCore i || i = .ord) d
def leakBase : Leak := leakBaseD {}
/-- L0+: clear reads, refused objects, sent plans under the seed. It refines L0. -/
def leakBasePlus (d : AllowedLeakage.Decl := {}) : Leak := leakOf (fun i => (AllowedLeakage.onExtra i && i != .wide) || i = .ord) d
/-- L0+ for a design that shows joint plans whole. -/
def leakBaseWide (d : AllowedLeakage.Decl := {}) : Leak := leakOf (fun i => AllowedLeakage.onExtra i || i = .ord) d
/-- L0 and one more item. -/
def leakBaseAnd (i : AllowedLeakage.Item) (d : AllowedLeakage.Decl := {}) : Leak := leakOf (fun j => AllowedLeakage.onCore j || j = .ord || j = i) d
/-- Executions covered by L0+. Left out, by request and names alone: a seized disk (the sum of the other reveals); a job sent to the chain; an honest lift, merge
    or cut of an offer (the coalition can offer the result); a plan that names one seed twice (never mined in the tally); a shown seed put on a new key or value after a hostile write; a hostile write, or an offer mined, while
    a request is loose; joint flows only: a helper of another plan or of the coalition, a pack with a hostile part mined before all packs were sent. -/
def admPlus (X : List Ev) : Bool := !(X.foldl (AllowedLeakage.lowerEv AllowedLeakage.onCore) {}).hit && X.all fun
  | .reveal (.disk ..) => false | .job _ _ _ _ to => !to.contains .chain | _ => true
/-- Executions covered by L0: no clear read; proofs are extended where they were made; no step refused for lax reasons alone. -/
def admBase (d : AllowedLeakage.Decl) (X : List Ev) : Bool := admPlus X &&
  (X.foldl (AllowedLeakage.lowerEv AllowedLeakage.onCore) { d }).nos.all (fun n => n.1 = 0 || n.1 &&& d.lax &&& 2546 != n.1) && X.all fun
  | .ask i _ _ _ pl to _ => pl.mode != 1 && pl.extend.all fun j => j < i && X.any fun | .ask s _ _ _ _ to' _ => s = j && to' = to | _ => false
  | _ => true
/-- The tally takes every honest step (the setting of the four notions) -/
def taken (d : AllowedLeakage.Decl) (X : List Ev) : Bool := admBase d X && ((X.foldl (AllowedLeakage.lowerEv AllowedLeakage.onCore) { d }).out.flatMap AllowedLeakage.flat).all (fun | .no _ => false | _ => true) &&
  (X.foldl (AllowedLeakage.lowerEv AllowedLeakage.onCore) { d }).nos.all (·.1 = 0)
end LedgerRules
