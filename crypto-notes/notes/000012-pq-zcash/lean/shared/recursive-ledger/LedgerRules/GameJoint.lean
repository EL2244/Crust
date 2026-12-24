import LedgerRules.GameWin
import LedgerRules.JointAuthorityPlain
/-! The joint clause of authority, faithful and pay. Cores with joint = false keep the solo games. -/
namespace LedgerRules
variable {W : Type} [DecidableEq W] {c : Core W} (mde : Mode)
/-- What a display declares that it pays (targets: output seals, fee note, withdrawal). -/
abbrev Reading (c : Core W) := Display c.Note W → List (JointAuthority.Tgt W × Nat)
variable (rd : Reading c) (E : Env W) (w : World c)
abbrev Nm (c : Core W) := c.Note ⊕ W
def sealed (l : List (W × Nat)) : List (Nm c × Nat) := l.map fun o => (.inr o.1, o.2)
def plainTx (x : Exec c) : JointAuthority.Tx (Nm c) :=
  { ins := x.mv.ins.map fun m => (.inl m, c.value m, (honestAcct E w m).map (·.1)), outs := sealed x.mv.outs, chg := sealed x.mv.chg,
    fee := x.head.fee, pub := x.head.pub, coin := if x.head.ext.coin % 2 == 0 then none else some (coinOwner x.head.ext.coin),
    coinHonest := !w.bad.contains (coinOwner x.head.ext.coin) }
def plainDisp (fee : Nat) (y : Nat × Display c.Note W) : JointAuthority.Disp (Nm c) :=
  let D := y.2
  { party := y.1, ins := D.ins.map fun m => (.inl m, c.value m), outs := sealed (D.outs.map sv), conds := sealed (D.conds.map sv), rest := D.rest,
    net := D.net, pub := D.pub, cap := D.cap, chg := D.chg.map fun k => (.inr (c.nid (c.atFee k fee)), c.value k),
    pays := (rd D).map fun (t, v) => (match t with | .out s => .out (.inr s) | .fee => .fee | .withdraw => .withdraw, v) }
def approvedJ (x : Exec c) : Bool := if !c.joint then approved E w x else
  (subs (w.presses.filter fun y => agrees x y.2)).any fun Ds =>
    JointAuthority.setJoint (plainTx E w x) (Ds.map (plainDisp rd x.head.fee))

/-- a co-payer's display keeps to its request: as in the solo game, but a part without cap may see any fee note;
    what it declares for its own outputs and cap is all it can pay -/
def keeps (r : PlanRec c) (D : Display c.Note W) : Bool :=
  let q := r.req
  let a := split q.chg ((q.chg, q.cap) :: q.outs.map fun x => (x.1, x.2.1))
  let b := split q.chg ((D.chg.toList ++ D.outs).map fun m => (c.owner m, c.value m))
  let P := plainDisp rd 0 (r.p, D)
  let asked := (q.outs.map (·.2.1)).sum + q.cap
  let own : List (JointAuthority.Tgt (Nm c)) := (if q.cap > 0 || r.outs.any (·.isNone) then [.fee] else []) ++ (r.outs.filterMap id).map fun m => .out (.inr (c.nid m))
  same D.ins (q.ins.map (·.2)) && D.pub == q.pub && D.memo == q.memo && D.ext == q.ext && (take? b.1 a.1).isSome && a.2 ≤ b.2 &&
  (q.cap == 0 || D.chg.any (c.owner · == q.chg) && D.cap == q.cap) && (take? (D.outs.map sv) (pos ((r.outs.filterMap id).map sv))).isSome &&
  (!P.declared || min (JointAuthority.tot P.ins) asked ≤ (own.eraseDups.map (JointAuthority.amt P.pays)).sum)
def unfaithfulJ (t : Nat) (n : Node c) : Bool :=
  winAt E { w with plans := w.plans.map (·.map fun r => { r with closed := r.closed && r.alone }) } t n .faithful ||
  t == 0 && w.planL.any fun (r, _) => r.closed && !r.alone && (c.sign (E.seed r.p) (c.sreq r.plan r.p)).any fun y => !keeps rd r y.1

def perms : List α → List (List α) := List.foldr (fun a l => l.flatMap fun p => (List.range (p.length + 1)).map (p.insertIdx · a)) [[]]
/-- requests that together are one balanced, minable payment above t: one head, one cap, no empty part -/
def fundable (t : Nat) (n : Node c) (ps : List Nat) (qs : List (Req c.Note W)) : Bool := qs.head?.any fun q =>
  let ins := qs.flatMap (·.ins)
  let outs := qs.flatMap (·.outs)
  let cap := (qs.map (·.cap)).sum
  qs.length ≥ 2 && (qs.all fun x => x.pub == q.pub && x.memo == q.memo && x.ext == q.ext && !(x.ins.isEmpty && x.outs.isEmpty)) &&
  (qs.filter (·.cap > 0)).length == 1 && ins.length + outs.length ≤ max c.maxActs 64 && (q.ext.coin != 0 || q.pub ≥ 0) &&
  (q.ext.coin % 2 == 0 || ps.contains (coinOwner q.ext.coin)) && (q.ext.till == 0 || n.chain.length ≤ q.ext.till) &&
  (outs.map (·.2.2)).eraseDups.length == outs.length && ins.eraseDups.length == ins.length &&
  (n.exec.all fun x => (q.ext.coin == 0 || x.head.ext.coin != q.ext.coin) && (plansOf w x.head.txid).all fun r => r.1.req.outs.all fun y => outs.all (·.2.2 != y.2.2)) &&
  total (ins.map (·.2)) == (outs.map fun x => (x.2.1 : Int)).sum + q.pub + cap && ins.all fun x => (held w n).any (·.2.1 == x.2) && sweep E w x.1 x.2 t 0
/-- open honest parts g are joined under one shuffle, pressed, proved in some order (each helped by the earlier packs) and mined at fee f -/
def closes (t : Nat) (g : List Nat) (f : Nat) : Bool :=
  let blk (i : Nat) := List.range' (acts w (g.takeWhile (· != i))) (acts w [i])
  let sg (i : Nat) := (i :: g.erase i).flatMap blk
  let v := w.packs.length
  [fun _ => [], sg, fun i => (List.range (sg i).length).map (sg i).idxOf].any fun (ord : Nat → List Nat) => (perms g).any fun l =>
    (run E w (g.map (fun i => .join i (g.erase i) [] (ord i)) ++ g.map (.press · []) ++ l.zipIdx.map fun (i, k) => .prove i 0 t f 0 (List.range' v k))).any fun w' =>
      (tryMine E w' t [v + g.length - 1]).any fun b => (fresh b).any fun x => x.head.fee == f && g.all fun i => (w'.plan? i).any (·.txid == some x.head.txid)
/-- a fundable set of parts is refused, or cannot be mined at some fee up to the cap -/
def unpaidJ (t : Nat) (n : Node c) : Bool :=
  let op := w.planL.filter fun (r, _) => !r.closed && r.tip == t && !w.bad.contains r.p
  let no := if w.ev.any (fun | .join _ _ _ _ false => true | _ => false) then [] else w.refused.filter (·.1 == t)
  (subs op).any fun g => let qs := g.map (·.1.req); let ps := g.map (·.1.p)
    ((subs no).any fun h => !h.isEmpty && fundable E w t n ps (qs ++ h.map (·.2))) ||
    fundable E w t n ps qs &&
      (List.range ((qs.map (·.cap)).sum + 1)).any fun f => !closes E w t (g.map (·.2)) f

def winAtJ (t : Nat) (n : Node c) : Game → Bool
  | .authority => (fresh n).any fun x => !approvedJ rd E w x
  | .faithful => if c.joint then unfaithfulJ rd E w t n else winAt E w t n .faithful
  | .pay => winAt E w t n .pay || c.joint && unpaidJ E w t n
  | g => winAt E w t n g
def winJ (g : Game) : Bool := (g.classI || g == .key || if g.ever then fair0 mde w else fair mde w) && w.nodes.zipIdx.any fun (n, t) => winAtJ rd E w t n g

theorem winJ_solo (h : c.joint = false) (g : Game) : winJ mde rd E w g = win mde E w g := by
  have : ∀ t n, winAtJ rd E w t n g = winAt E w t n g := by
    intro t n; cases g <;> simp [winAtJ, approvedJ, h] <;> rfl
  simp [winJ, win, this]
end LedgerRules
