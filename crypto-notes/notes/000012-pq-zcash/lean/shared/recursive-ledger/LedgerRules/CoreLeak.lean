import LedgerRules.Leak
/-! The design's leak: what the recursive design shows. L0's rows (leakN) over the design's own ledger: anchors are blocks,
    notes are named by their maker, and the excess items stand beside each event. The design's ok is read only where
    L0 reads it (public ledger, objects mixed with the coalition's). -/
namespace LedgerRules.CoreLeakView
open LedgerRules.AllowedLeakage

/-- excess items -/
inductive X | x | each | u | acct | m | cap | x1 | kind | seed | gnd
  deriving DecidableEq, Repr
/-- Public dials of the recursive design. leaf: a job holds S too. ord: actions in the shuffle box's order. -/
structure Dial where
  (E C K room len MAX maxN : Nat)      -- K pooled reads a cell; len: most blocks
  (lag L win : Nat := 0)
  (two own pend leaf : Bool := false)
  (one ord : Bool := true)
  has : X → Bool := fun _ => true
structure Aux where
  (cap xp : Nat)
  slot : List (Option Nat)             -- requested action -> action (none: folded into the fee note)
  ins : Nat
  pub : Bool                           -- a public expiry: no hidden last index
  deriving Inhabited
inductive Ex
  | nil | host (p : Nat) | ask (birth : Bool) (lo hi b cnt : Nat)
  | why (k : Nat)                      -- refused: 1 job unprovable, 2 press, send, ask, 3 job on no plan, 4 mine, reveal
  | opened (k : Item) (r : Nat)
  deriving Inhabited
structure S where
  t : Tab := {}
  aux : List Aux := []
  anc : List (List Nat) := []          -- the anchor of each form of a pack
  seeds : List (Note × Nat) := []
  ex : List Ex := []
  ok : List (Option Bool) := []        -- the verdict of each event that has one

variable (g : Dial) (s : S)
def on : On := fun i => onCore i || i = .ancBlock || (i = .ord && g.ord)
def Dial.x (n : Nat) : Nat := (n - 1 - g.lag) / g.E
def Dial.exp (x : Nat) : Nat := (x + 2) * g.E - 1 - if g.two then g.L else 0
def Dial.reads (b x : Nat) : Nat := ((List.range (x - g.two.toNat)).filter fun w => b ≤ w ∧ (!g.two ∨ w % 2 = 1 ∨ w + 2 = x)).length
def ht (b : Nat) : Nat := (s.t.node b).path.length - 1
def cls (b : Nat) : Nat := (s.t.node b).cls
def chgAt (q : Plan) (f : Nat) : Note := atFee q (q.cap - f)
def ref : NRef → Note × Bool
  | .out r i => let x := s.t.plan r; let a := s.aux.getD r default
    let o := ((a.slot[a.ins + i]?).join).bind (x.part.acts[·]?); ((o.map (·.n)).getD default, x.no = 0 && o.isSome)
  | .chg r f => let x := s.t.plan r; (chgAt x.q f, x.no = 0 && x.closed)
  | .got k => s.t.ref (.got k)
def ext (n : INote) : Note := match n.ref, n.src with
  | some x, some _ => (ref s x).1
  | _, _ => let own (c : Nat) : Note := { mkNote n.owner n.value c c 0 with id := 2 * n.id + 1 }   -- a note's class is fixed by (rcm, psi)
    match s.t.got.find? (·.1.id = n.id), (n.clsRef.map (ref s)).filter (·.2) with
    | some y, _ => y.2
    | none, some (m, _) => if m.cls % 4 = 3 then own m.cls else mkNote m.key n.value m.cls m.grp m.kind m.hk
    | none, none => own (4 * n.id + 3)
def spent (b : Nat) (n : Note) : Bool := (s.t.chain b).any (·.fs.any (·.p.acts.any fun a => a.spend && a.n.key = n.key && a.n.cls = n.cls))
def chunks (C : Nat) : Nat → List α → List (List α) | 0, _ => [] | k + 1, l => l.take C :: chunks C k (l.drop C)
/-- prove and job: 8 fee, 16 not under the anchor, over capacity or past x1, 2 spent at the tip -/
def provable (r fee tip a : Nat) : Nat :=
  let q := (s.t.plan r).q; let y := s.aux.getD r default; let e := g.x (ht s a)
  let l := q.ord.filterMap (q.acts[·]?); let sp := (l.filter (·.spend)).map (·.n)
  why [(fee ≤ y.cap, 8), (sp.all (!spent s tip ·), 2), (sp.all (s.t.born a · != []) && (g.win = 0 || y.pub || e ≤ y.xp + g.win) &&
    (chunks g.C l.length l).all fun c => (c.map fun z => if z.spend then g.reads ((s.t.born a z.n).headD 0) e else 0).sum ≤ g.K, 16)]
def same (f h : Form) : Bool := sameForm f h && f.e = h.e
def ents (v : Nat) : List (Form × Nat) := (s.t.pack v).1.forms.zip (s.anc.getD v [])
def samePack (a b : List (Form × Nat)) : Bool := a.length = b.length && a.all fun y =>
  a.countP (fun z => same y.1 z.1 && y.2 = z.2) = b.countP fun z => same y.1 z.1 && y.2 = z.2
def oneAnc (l : List (Form × Nat)) : Bool := l.all fun y => l.head?.all (·.2 = y.2)
def words (f : Form) : List (Nat × Nm × Nm) := f.p.acts.map fun a =>
  let w := (pair onCore a f.e).flatMap fun d => d.words.map (·.2); (f.e, w.headD default, w.getLastD default)
def files (T : Nat) (y : Nat × Nm × Nm) : List (Nat × Nm) := [(y.1, y.2.1), (y.1 + 1, y.2.2)].filter fun z => g.two || z.1 = T
/-- Apply and the deposited coin, on names -/
def minable (par : Nat) (ks : List (List (Form × Nat))) : Nat :=
  let n := ht s par; let ch := s.t.chain par; let fs := ks.flatten.map (·.1)
  let old := ch.flatMap fun k => (k.fs.flatMap words).flatMap (files g k.ep)
  let win := ((fs.flatMap words).foldl (fun (a : List (Nat × Nm) × Bool) y =>
    (files g (n / g.E) y ++ a.1, a.2 && !a.1.contains (y.1, y.2.1) && !a.1.contains (y.1 + 1, y.2.2))) (old, true)).2
  let coins := ((ch.flatMap (·.fs) ++ fs).map (·.p.ext.coin)).filter (· > 0)
  why [(n + 1 < g.len && (fs.map (·.p.acts.length + 1)).sum ≤ g.room, 4), (!g.one || ks.all oneAnc, 64), (win, 256),
    (ks.flatten.all fun y => n ≤ g.exp y.1.e && ch.any (·.cls = y.2), 128),
    (nodup coins && fs.all fun f => (f.p.ext.till = 0 || n ≤ f.p.ext.till) && (f.p.ext.coin > 0 || f.p.pub + f.fee ≥ 0), 512)]
def put (x : LEv) (e : Ex := .nil) (ok : Option Bool := none) : S := { s with t := s.t.emit x, ex := e :: s.ex, ok := ok :: s.ok }
def put? (k : Nat) (x : LEv) (no : Nat) (e : Ex := .nil) (ok : Option Bool := none) : S :=
  if no = 0 then put s x e ok else put s (.no x.to) (.why k) ok
def addPack (l : List (Form × Nat)) (rel : Nat) (own : List Int) (no : Nat) : S :=
  { s with t.packs := s.t.packs ++ [(⟨(l.map (·.2)).headD 0, l.map (·.1), rel, own⟩, no)], anc := s.anc ++ [l.map (·.2)] }
def formOf (r e fee : Nat) : Form := let x := s.t.plan r; ⟨x.q, e, fee, chgAt x.q fee, [], [(x.q.me, 0)], true⟩
/-- as shown: the index and the anchor of a form stand beside its expiry -/
def tagF (y : Form × Nat) : Form :=
  { y.1 with p.ext.till := cp y.1.p.ext.till (cp (if g.has .x then y.1.e else 0) (if g.has .each then y.2 else 0)) }
def shownPack (v : Nat) : Stamp := { (s.t.pack v).1 with forms := (ents s v).map (tagF g) }
def owed (fs : List Form) : LEv := s.t.owed fs

def lowerEv : Ev → S
  | .plan _ p tip ins outs pub cap chg memo len ext hk tape _ =>
    let is := ins.map fun x => (ref s x.2).1
    let memo := if len = 0 then 0 else memo; let xp := (ht s tip - 1) / g.E
    let src := some (Ev.plan 0 p xp (is.map fun n => ((0, 0), .got n.id)) outs pub cap chg memo len ext hk (if tape = 0 then s.t.out.length + 2 else tape) true)
    let r := 2 * s.t.plans.findIdx fun y => y.src = src && y.no = 0
    let tot : Int := (is.map (·.v)).sum - pub
    let toChg (i : Nat) : Bool := (outs[i]?).any (·.1 = chg) && hk.getD i 0 = hk.getD outs.length 0
    let fold (i : Nat) : Bool := g.own && tot ≤ g.MAX && toChg i && !(ins.isEmpty && (List.range outs.length).all toChg)
    let os := (outs.zipIdx.filter (!fold ·.2)).map fun (o, i) => (mkNote o.1 o.2.1 (4 * cp r i + 1) (4 * cp r i + 1) 0 (hk.getD i 0), o.2.2)
    let w := tot - (os.map (·.1.v)).sum
    let acts := (is.map (true, ·) ++ os.map (false, ·.1)).zipIdx.map fun (x, i) => (⟨r, i, x.1, x.2⟩ : Act)
    let q : Plan := ⟨acts, r, w.toNat, pub, memo, len, ext, mkNote chg w.toNat (4 * r + 2) (4 * r + 2) 1 (hk.getD outs.length 0), r, []⟩
    let no := why [(ins.all fun x => s.t.credited tip x.1 (ref s x.2), 1), (nodup is && is.all (!spent s tip ·), 2),
      (cap + (outs.map (·.2.1)).sum = tot && w ≤ g.MAX && pub.natAbs ≤ g.MAX && os.all (·.1.v ≤ g.MAX) && !acts.isEmpty &&
        ins.length + outs.length ≤ g.maxN && (ext.coin > 0 || !ins.isEmpty), 4)]
    let slot := (List.range ins.length).map some ++ (List.range outs.length).map fun i =>
      if fold i then none else some (ins.length + ((List.range i).filter (!fold ·)).length)
    put { s with t.plans := s.t.plans ++ [{ p, q, part := q, src, no }], aux := s.aux ++ [⟨cap, xp, slot, ins.length, ext.till != 0⟩],
                 seeds := s.seeds ++ os.filter fun y => no = 0 && y.2 > 0 } .hid .nil (some (no == 0))
  | .join r _ _ ord _ => let x := s.t.plan r
    let q := { x.q with ord := ord.filterMap fun i => (((s.aux.getD r default).slot)[i]?).join }
    put { s with t.plans := s.t.plans.set r { x with q, closed := true } } .hid .nil (some (x.no == 0))
  | .press r to _ => let x := s.t.plan r; let no := why [(x.closed, 1)] [x.no]
    put? { s with t.plans := s.t.plans.set r { x with signed := x.closed.toNat } } 2 (.plan .press to x.q) no (.opened .press r) (some (no == 0))
  | .pressX p => put s (.oracle p) (.host p)
  | .prove v r fee tip a e help _ => let x := s.t.plan r
    let no := why [(x.signed > 0, 1)] (x.no :: provable g s r fee tip a :: help.map fun v => (s.t.pack v).2)
    put (addPack s [(formOf s r e fee, cls s a)] v [] no) .hid .nil (some (no == 0))
  | .job r tip fee a to => let x := s.t.plan r
    if x.closed && x.no = 0 && provable g s r fee tip a != 0 then put s (.no to) (.why 1) else
    put? s 3 (.job to ⟨x.q, 0, fee, x.q.chg, [], [], true⟩ (cls s a)) (why [(x.closed, 1)] [x.no]) (.opened .job r)
  | .send v to => let k := s.t.pack v; put? s 2 (.both (.send to (shownPack g s v)) (owed s k.1.forms)) k.2
  | .agg v _ tip op args core =>
    let ks := args.map (ents s); let os := args.map fun v => (s.t.pack v).1.own
    let (l, own, ok) : List (Form × Nat) × List Int × Bool := match op, ks with
      | .lift d, [k] => let a := (s.t.node tip).path.getD d 0
        let mv := k.filter (·.2 != cls s a)      -- off a pruned node's reach (dead anchors, an old index) the public verdict is read
        (k.map (·.1, cls s a), os.flatten, d ≤ ht s tip && mv.all (fun y => (s.t.chain a).any (·.cls = y.2) && g.x (ht s a) ≤ g.x (ht s y.2) + 1) &&
          (core || mv.all fun y => ht s tip ≤ g.exp (g.x (ht s y.2)) && g.x (ht s a) = g.x (ht s tip)))
      | .merge, _ :: _ => (ks.flatten, os.flatten, g.pend || oneAnc ks.flatten)
      | .cut, k :: r => (k.filter fun y => !r.flatten.any (same y.1 ·.1), os.headD [] ++ os.tail.flatten.map (-·), true)
      | _, _ => default
    let pure := os.all (·.isEmpty)
    let no := if pure then why [(ok, 64)] (args.map fun v => (s.t.pack v).2) else why [(core, 1)]
    let rel := ((args.find? fun u => (pure || args.length = 1 && op = .merge) && samePack (ents s u) l).map fun u => (s.t.pack u).1.rel).getD v
    put (addPack s l rel own no) .hid .nil (some (no == 0))
  | .ask i a tip n pl to _ =>
    let m := (ref s n).1; let ok := s.t.credited tip a (ref s n)
    let srcs := (if pl.real then [Src.nf m] else []) ++ (List.range pl.decoys).map fun j => if pl.det then .nf m (j + 1) else .decoy i j
    let born := if pl.birth then ((s.t.born tip m).take 1).map (·, Src.cm m) else []
    put? s 2 (.read to pl.srv pl.sess false (born ++ srcs.flatMap fun v => (List.range' pl.lo (pl.hi - pl.lo)).map (·, v)))
      (why [(ok, 1)]) (.ask pl.birth pl.lo pl.hi ((born.map (·.1)).headD 0) (if pl.lo < pl.hi then srcs.length else 0)) ok
  | .absorb _ _ _ hon => if hon then put (addPack s [] 0 [] 1) .hid else put s (.own 1)
  | .block b par e packs forms hon ok =>
    let ks := packs.map fun v => (s.t.pack v).1
    let pure := hon && ks.all (·.own.isEmpty)
    let fs : List Form := if pure then ks.flatMap (·.forms) else forms.zipIdx.map fun (f, i) => match f.plan with
      | some r => formOf s r f.tag f.fee
      | none => let r := 2 * cp b i + 1
        let c := (f.chg.head?.map (ext s)).getD default
        let acts := (f.ins.map (true, ·) ++ f.outs.map (false, ·)).zipIdx.map fun (x, j) => (⟨r, j, x.1, ext s x.2⟩ : Act)
        ⟨⟨acts, r, 0, f.pub, 0, 0, {}, c, r, []⟩, f.tag, f.fee, c, [], [], true⟩
    let hs := fs.filter (·.p.me % 2 = 0); let up := s.t.node par
    let nm (f : Form) : List Nm := .fresh f.e :: tags f
    let sig : Nat × Nat × List (List Nm) := (up.cls, e, if pure then (ks.map (·.forms.flatMap nm)).filter (· != []) else fs.map nm)
    let c := ((s.t.nodes.tail.find? fun n => n.sig.1 = sig.1 && n.sig.2.2.length = sig.2.2.length &&
      (n.sig.2.2.zip sig.2.2).all fun x => sameSet x.1 x.2).map (·.cls)).getD b
    let mail := (hs.flatMap made).filterMap fun (n : Note) => n.key.map (·, n, b)
    let u : S := if !ok then s else { s with t.nodes := s.t.nodes ++ [Node.mk (b :: up.path) e c sig fs 0], t.inbox := s.t.inbox ++ mail }
    let more : LEv := .both (.held (if pure then [] else hs)) (owed s hs)
    let no := if pure then why [] (minable g s par (packs.map (ents s)) :: packs.map fun v => (s.t.pack v).2) else why [(ok, 1)]
    if hon then put? u 4 (.both (.block 0 par e (packs.map (shownPack g s))) more) no .nil (some (no == 0)) else put u (.both (.own 2) more)
  | .offer v holds =>
    let fs : List Form := holds.map fun (r, fee, ver) => (ver.bind fun u => (s.t.pack u).1.forms.head?).getD
      (let f := formOf s r 0 fee; { f with skip := [f.p.me] })
    put (addPack s [] v [v + 1] 0) (.both (.send [.chain] ⟨0, [], v, [v + 1]⟩) (.held fs))
  | .deliver a n tip => let m := ext s n
    put { s with t.got := s.t.got ++ [(n, m)], t.inbox := s.t.inbox ++ [(a, m, tip)] } (.notes [m])
  | .credit a n tip _ =>
    let (m, ex) := ref s n
    let ok := ex && s.t.inbox.any (fun x => x.1 = a && x.2.1.id = m.id && (s.t.node tip).path.contains x.2.2) &&
      m.key = some a && s.t.born tip m != [] && !spent s tip m
    put (if ok then { s with t.credits := (a, m.id, tip) :: s.t.credits } else s)
      (match n with | .got _ => if s.t.credited tip a (m, ex) then .hid else .credit ok | _ => .hid) .nil ok
  | .reveal x => match x with
    | .pk a => put s (.pk a) | .pak a => put s (.pak a) | .host a => put s (.pak a) (.host a.1)
    | .seed p => put { s with t.bad := p :: s.t.bad } (.both (.party p) (.notes ((s.t.inbox.filter (·.1.1 = p)).map (·.2.1)).eraseDups))
    | .note i => put? s 4 (.notes [(ref s i).1]) (why [((ref s i).2, 1)])
    | .nseed k => put s (.seed (4 * (k + 1)))
    | .plan r => let y := s.t.plan r; put? s 4 (.plan .plan [.chain] y.q (y.signed > 0)) (why [(y.closed, 1)] [y.no]) (.opened .plan r)
    | .disk .. => put s (.own 4)
  | .part _ to => put s (.no to)
  | .nop => put s .hid
def run (X : List Ev) : S := X.foldl (lowerEv g) {}

/-- The resolved events; a last one opens the notes whose named seed, key and pad are known. -/
def lower (C : List Role) : List LEv :=
  let ts := s.t.out.reverse; let v := (leakN (on g) C ts).words
  ts ++ [.notes ((s.seeds.filter fun y => v.contains (.rcm (4 * y.2)) && v.contains (.pad y.1.id) &&
    y.1.key.all fun a => v.contains (.key a.1 a.2) || v.contains (.party a.1)).map (·.1)).eraseDups]
def spends (r : Nat) : Bool := (s.t.plan r).q.acts.any (·.spend)
/-- The items beside each event that C sees; v: the names in L0's rows. -/
def extras (C : List Role) (v : List Nm) : Doc Nm :=
  let l := (s.t.out.zip s.ex).reverse.map fun y => if seen C y.1 then y.2 else .nil
  let aus := l.filterMap fun
    | .host p => some p | .opened k r => if spends s r && (k = .plan || k = .job && g.leaf) then some (s.t.plan r).p else none | _ => none
  let n (i : X) (k : Nat) : Doc Nm := .n (if g.has i then k else 0)
  let who (b : Bool) (p : Nat) : Doc Nm := if g.has .acct && b then .w (.party p) else .nil
  .cons (.bag ((s.seeds.filter fun y => g.has .seed && v.contains (.rcm (4 * y.2)) && v.contains (.clW y.1.cls)).eraseDups.map fun y => .ws [.clW y.1.cls, .rcm (4 * y.2)])) <|
  .list <| l.map fun
    | .nil => .nil | .why k => .n k | .host p => .cons (.n 1) (who true p)
    | .ask b lo hi e c => .list ([b.toNat, lo, hi, e, c].map (n .kind))
    | .opened k r => let x := s.t.plan r; let a := s.aux.getD r default; let ws := (List.range x.q.len).map (Nm.memo x.q.memo)
      .list [.n (if k = .press then 0 else if k = .plan then 1 else 2), n .cap a.cap, n .x1 (if g.win = 0 ∨ a.pub then 0 else a.xp + 1), n .u x.q.ext.coin,
        who (spends s r && (k != .job || g.leaf) && (aus.contains x.p || v.contains (.party x.p))) x.p,
        if g.has .gnd && x.q.ext.coin = 0 then .w (.plnW x.q.me 0) else .nil,
        if g.has .m && g.leaf && k = .job && ws.all v.contains then .cons (.n x.q.ext.till) (.ws ws) else .nil]
def leakNm (C : List Role) (X : List Ev) : Doc Nm :=
  let s := run g X; let C := .chain :: C; let d := leakN (on g) C (lower g s C)
  .cons d (extras g s C d.words)
/-- The setting (with admBase, win = 0, kind off): wallets work at the newest block with anchor depth D,
    strangers lift to it before a merge, seeds are used once, no job, press, host key or plan is shown. -/
def setting (D : Nat) (C : List Role) (X : List Ev) : Bool :=
  let s := run g X
  nodup (X.flatMap fun | .plan _ _ _ _ o .. => (o.map (·.2.2)).filter (· > 0) | _ => []) &&
  (X.foldl (fun (a : Nat × Bool) => fun
    | .block b _ _ _ _ _ true => (b, a.2) | .plan _ _ t .. => (a.1, a.2 && t = a.1)
    | .prove _ _ _ t an .. => (a.1, a.2 && t = a.1 && ht s an + D = ht s t)
    | .agg _ _ _ .merge vs _ => (a.1, a.2 && oneAnc (vs.flatMap (ents s)))
    | .job _ _ _ _ to | .press _ to _ => (a.1, a.2 && !to.any C.contains)
    | .pressX _ | .reveal (.host _) | .reveal (.plan _) => (a.1, false) | _ => a) (0, true)).2
/-- As a test: the recursive design's ok is the ledger's verdict at every step. -/
def agrees (X : List Ev) : Bool := (X.zip (run g X).ok.reverse).all fun
  | (.plan _ _ _ _ _ _ _ _ _ _ _ _ _ c, k) | (.join _ _ _ _ c, k) | (.press _ _ c, k) | (.prove _ _ _ _ _ _ _ c, k) | (.agg _ _ _ _ _ c, k)
  | (.ask _ _ _ _ _ _ c, k) | (.block _ _ _ _ _ true c, k) | (.credit _ _ _ c, k) => k = some c
  | _ => true
end CoreLeakView
def leakK (g : CoreLeakView.Dial) : Leak := fun C X => AllowedLeakage.number (CoreLeakView.leakNm g C X)
end LedgerRules
