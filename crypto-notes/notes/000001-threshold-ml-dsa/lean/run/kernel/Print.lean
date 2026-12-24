import Lean
import Aggregate.Kernel.Proof.Checks
import Aggregate.Kernel.Proof.Pieces
open Aggregate.Iop.Fidelity.BoolHalf Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Transcript
open Lean Meta Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Kernel

/-! Printers of values for Cut.lean. They are no part of the proof. -/
namespace Cut
structure Key where
  h : UInt64 := 7
  vs : Array Nat := #[]
instance : Inhabited Key := ⟨{}⟩
def Key.tok (k : Key) (n : Nat) : Key := { k with h := mixHash k.h (hash n) }

class Pr (α : Type) where
  ty : Expr
  dflt : Expr
  toE : α → MetaM Expr
  enc : α → Key → Key

def tN := mkConst ``Nat
def tQ := mkConst ``Q
def tProd (a b : Expr) := mkApp2 (mkConst ``Prod [0, 0]) a b
def tList (a : Expr) := mkApp (mkConst ``List [0]) a
def tL := tList (tProd tN tQ)
def nil (a : Expr) := mkApp (mkConst ``List.nil [0]) a
def cons (a x r : Expr) := mkApp3 (mkConst ``List.cons [0]) a x r
def pair (a b x y : Expr) := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y
def num (n : Nat) := mkRawNatLit n
def qE (q : Q) : Expr :=
  if q = q1 then mkConst ``q1 else if q = qy then mkConst ``qy else if q = qy2 then mkConst ``qy2
  else if q = qy3 then mkConst ``qy3 else if q = q0 then mkConst ``q0
  else mkApp4 (mkConst ``q4) (num q.a.toNat) (num q.b.toNat) (num q.c.toNat) (num q.d.toNat)
def qK (q : Q) (k : Key) : Key := (((k.tok q.a.toNat).tok q.b.toNat).tok q.c.toNat).tok q.d.toNat

instance : Pr Nat := ⟨tN, num 0, fun n => pure (num n), fun n k => k.tok n⟩
instance : Pr Bool := ⟨mkConst ``Bool, mkConst ``false, fun b => pure (toExpr b), fun b k => k.tok b.toNat⟩
instance : Pr Unit := ⟨mkConst ``Unit, mkConst ``Unit.unit, fun _ => pure (mkConst ``Unit.unit), fun _ k => k⟩
instance : Pr Q := ⟨tQ, mkConst ``q0, fun q => pure (qE q), qK⟩
instance {α β} [Pr α] [Pr β] : Pr (α × β) where
  ty := tProd (Pr.ty α) (Pr.ty β)
  dflt := pair (Pr.ty α) (Pr.ty β) (Pr.dflt α) (Pr.dflt β)
  toE a := return pair (Pr.ty α) (Pr.ty β) (← Pr.toE a.1) (← Pr.toE a.2)
  enc a k := Pr.enc a.2 (Pr.enc a.1 k)
instance {α} [Pr α] : Pr (Option α) where
  ty := mkApp (mkConst ``Option [0]) (Pr.ty α)
  dflt := mkApp (mkConst ``Option.none [0]) (Pr.ty α)
  toE | none => pure (mkApp (mkConst ``Option.none [0]) (Pr.ty α))
      | some x => return mkApp2 (mkConst ``Option.some [0]) (Pr.ty α) (← Pr.toE x)
  enc | none, k => k.tok 0 | some x, k => Pr.enc x (k.tok 1)

class ShC (α : Type) where
  sh : (Nat → Nat) → α → α
instance : ShC Nat := ⟨fun _ a => a⟩
instance : ShC Bool := ⟨fun _ a => a⟩
instance : ShC Unit := ⟨fun _ a => a⟩
instance : ShC Q := ⟨fun _ a => a⟩
instance {α : Type} [ShC α] : ShC (List α) := ⟨fun g => List.map (ShC.sh g)⟩
instance {α : Type} [ShC α] : ShC (Option α) := ⟨fun g => Option.map (ShC.sh g)⟩
instance {α β : Type} [ShC α] [ShC β] : ShC (α × β) := ⟨fun g a => (ShC.sh g a.1, ShC.sh g a.2)⟩

def shLcC (g : Nat → Nat) : List (Nat × Q) → List (Nat × Q)
  | [] => []
  | (v, c) :: l => (g v, c) :: shLcC g l

instance (priority := high) : ShC (List (Nat × Q)) := ⟨shLcC⟩
instance : ShC (Nat → List (Nat × Q)) := ⟨fun g a i => cond (Nat.beq i 1000) (a i) (shLcC g (a i))⟩
instance : ShC (Top.Weights Q) := ⟨fun g => fun | .eq a => .eq (ShC.sh g a) | .table a => .table (ShC.sh g a)⟩
instance : ShC (Hx Q) := ⟨fun g => fun | .lin a => .lin (shLcC g a) | .prod a b => .prod (shLcC g a) (shLcC g b)⟩

def mvC (up : Bool) (w u a s v : Nat) : Nat :=
  let d := cond (Nat.ble 2305843009213693952 v) (cond (Nat.ble 3458764513820540928 v) s a)
    (cond (Nat.ble 1152921504606846976 v) u w)
  cond up (Nat.add v d) (Nat.sub v d)

def repFromC {α : Type} [ShC α] (base rest : List α) (up : Bool) (w u a s : Nat) : Nat → Nat → List α
  | 0, _ => rest
  | m + 1, k => List.append (List.map (ShC.sh (mvC up (Nat.mul k w) (Nat.mul k u) (Nat.mul k a) (Nat.mul k s))) base)
      (force (Nat.succ k) (repFromC base rest up w u a s m))

def repC {α : Type} [ShC α] (base : List α) (m : Nat) (up : Bool) (w u a s : Nat) (rest : List α) : List α :=
  repFromC base rest up w u a s m 0

instance : ShC (Tr Q) := ⟨fun g a => ⟨ShC.sh g a.cap, ShC.sh g a.msg, ShC.sh g a.icap, ShC.sh g a.src, ShC.sh g a.id, ShC.sh g a.slots, ShC.sh g a.sq, ShC.sh g a.j, ShC.sh g a.called, ShC.sh g a.drawn, a.log⟩⟩
instance {β : Type} [ShC β] : ShC (Paths.Path Q β) := ⟨fun g a => ⟨ShC.sh g a.row, ShC.sh g a.bits, ShC.sh g a.sels, ShC.sh g a.cur, ShC.sh g a.out, a.kids⟩⟩
instance : ShC (Qv Q) := ⟨fun g a => ⟨ShC.sh g a.bits, ShC.sh g a.sels, ShC.sh g a.cur, ShC.sh g a.parts, a.rows, a.kids⟩⟩
instance : ShC (Opn Q) := ⟨fun g a => ⟨ShC.sh g a.tree, a.bits, ShC.sh g a.row, a.kids⟩⟩
instance : ShC (Opened Q) := ⟨fun g a => ⟨ShC.sh g a.wd, ShC.sh g a.cap, ShC.sh g a.col0, ShC.sh g a.weights⟩⟩
instance : ShC (QuerySet Q) := ⟨fun g a => ⟨ShC.sh g a.tag, ShC.sh g a.dl, ShC.sh g a.dn, ShC.sh g a.n, ShC.sh g a.depth, ShC.sh g a.capb, ShC.sh g a.steps, ShC.sh g a.fam, ShC.sh g a.words, ShC.sh g a.trees⟩⟩
instance {β : Type} : ShC (Left Q β) := ⟨fun g a => ⟨ShC.sh g a.claims, ShC.sh g a.slot, ShC.sh g a.row, ShC.sh g a.value, a.rest⟩⟩
instance {β : Type} : ShC (InnerRows Q β) := ⟨fun g a => ⟨a.hashed, ShC.sh g a.digits, ShC.sh g a.bits, ShC.sh g a.digest, a.kids, ShC.sh g a.root, ShC.sh g a.left⟩⟩
instance : ShC (Top.PcsClaim Q) := ⟨fun g a => ⟨ShC.sh g a.wCol, ShC.sh g a.wBit, ShC.sh g a.pRow, ShC.sh g a.value⟩⟩
instance : ShC (Top.Chal Q) := ⟨fun g a => ⟨ShC.sh g a.eta, ShC.sh g a.chi, ShC.sh g a.chip, ShC.sh g a.etap, ShC.sh g a.zeta, ShC.sh g a.xi⟩⟩
instance : ShC (Top.B2 Q) := ⟨fun g a => ⟨ShC.sh g a.pt, ShC.sh g a.lt, ShC.sh g a.ll, ShC.sh g a.nl, ShC.sh g a.rt, ShC.sh g a.rk⟩⟩
instance : ShC (Top.Wire Q) := ⟨fun g a => ⟨ShC.sh g a.row, ShC.sh g a.col, ShC.sh g a.value⟩⟩
instance : ShC (Top.C3Claim Q) := ⟨fun g a => ⟨ShC.sh g a.wcol, ShC.sh g a.wbit, ShC.sh g a.prow, ShC.sh g a.value⟩⟩
instance : ShC (Top.GClaims Q) := ⟨fun g a => ⟨ShC.sh g a.g, ShC.sh g a.gk⟩⟩
instance : ShC (Top.RowsOut Q) := ⟨fun g a => ⟨ShC.sh g a.c3, ShC.sh g a.wires⟩⟩
instance : ShC (Top.BitClaim Q) := ⟨fun g a => ⟨ShC.sh g a.row, ShC.sh g a.word, ShC.sh g a.bit, ShC.sh g a.value⟩⟩
instance : ShC (Top.LinkOut Q) := ⟨fun g a => ⟨ShC.sh g a.l, ShC.sh g a.kKey, ShC.sh g a.kU, ShC.sh g a.kPi, ShC.sh g a.kValue, ShC.sh g a.gPt, ShC.sh g a.gValue, ShC.sh g a.gkPt, ShC.sh g a.gkValue, ShC.sh g a.kHalf, ShC.sh g a.omega⟩⟩
instance : ShC (Top.Link Q) := ⟨fun g a => ⟨ShC.sh g a.tau, ShC.sh g a.base, ShC.sh g a.logLen, ShC.sh g a.value⟩⟩
instance : ShC (Top.Binding Q) := ⟨fun g a => ⟨ShC.sh g a.tau, ShC.sh g a.pJ, ShC.sh g a.value⟩⟩
instance : ShC (Top.Session Q) := ⟨fun g a => ⟨ShC.sh g a.root, ShC.sh g a.bind, ShC.sh g a.pub⟩⟩
instance : ShC (Top.TableClaim Q) := ⟨fun g a => ⟨ShC.sh g a.row, ShC.sh g a.col, ShC.sh g a.lambda, ShC.sh g a.value⟩⟩
instance : ShC (Top.MessageClaim Q) := ⟨fun g a => ⟨ShC.sh g a.slot, ShC.sh g a.row, ShC.sh g a.value⟩⟩
instance : ShC (Top.Closed Q) := ⟨fun g a => ⟨ShC.sh g a.main, ShC.sh g a.table, ShC.sh g a.message⟩⟩
instance {β : Type} : ShC (Top.Leaves Q β) := ⟨fun g a => ⟨ShC.sh g a.table, ShC.sh g a.wires, ShC.sh g a.message, a.com, a.clear, a.spare, a.cap1, a.cap2, a.cap3, a.opened, a.rest⟩⟩
instance : ShC (Red Q) := ⟨fun g a => ⟨ShC.sh g a.h, ShC.sh g a.rho, ShC.sh g a.ch, ShC.sh g a.col⟩⟩
instance : ShC (Rung Q) := ⟨fun g a => ⟨ShC.sh g a.s, ShC.sh g a.x0, ShC.sh g a.x1⟩⟩
instance : ShC (Drawn Q) := ⟨fun g a => ⟨ShC.sh g a.words, ShC.sh g a.gamma, ShC.sh g a.ms⟩⟩
instance : ShC (Commit Q) := ⟨fun g a => ⟨ShC.sh g a.cap, ShC.sh g a.z, ShC.sh g a.v, ShC.sh g a.d⟩⟩
instance : ShC (Tape Q) := ⟨fun g a => ⟨ShC.sh g a.b0, ShC.sh g a.b1, ShC.sh g a.zj, ShC.sh g a.fin, ShC.sh g a.b2⟩⟩
instance : ShC (Fixed Q) := ⟨fun g a => ⟨ShC.sh g a.r0, ShC.sh g a.r1, ShC.sh g a.r2, ShC.sh g a.col0, ShC.sh g a.col1⟩⟩
instance : ShC (Scales Q) := ⟨fun g a => ⟨ShC.sh g a.los, ShC.sh g a.q, ShC.sh g a.gv, ShC.sh g a.igv, ShC.sh g a.x, ShC.sh g a.d, ShC.sh g a.id⟩⟩
instance : ShC (Opening.Out Q) := ⟨fun _ a => ⟨a.capA, a.capB, a.set0, a.setA, a.set1, a.setB⟩⟩
instance : ShC (Rows.Cells Q) := ⟨fun g a => ⟨ShC.sh g a.v, ShC.sh g a.va, ShC.sh g a.xp, ShC.sh g a.pa, ShC.sh g a.lp, ShC.sh g a.d⟩⟩
instance : ShC (Link.Tail Q) := ⟨fun g a => ⟨ShC.sh g a.row, ShC.sh g a.bit, ShC.sh g a.word, ShC.sh g a.vL, ShC.sh g a.vK, ShC.sh g a.gPt, ShC.sh g a.half, ShC.sh g a.gVal, ShC.sh g a.gkVal⟩⟩
instance : ShC (Link.Point Q) := ⟨fun g a => ⟨ShC.sh g a.pl, ShC.sh g a.cw, ShC.sh g a.lo, ShC.sh g a.blk⟩⟩
instance : ShC (Tree.BotOut Q) := ⟨fun g a => ⟨ShC.sh g a.row, ShC.sh g a.word, ShC.sh g a.bit, ShC.sh g a.value, ShC.sh g a.rb, ShC.sh g a.tp, ShC.sh g a.rt, ShC.sh g a.dv⟩⟩
instance : ShC (Rows Q) := ⟨fun g a => ⟨ShC.sh g a.lag, ShC.sh g a.al, ShC.sh g a.rt, ShC.sh g a.zt, ShC.sh g a.zy, ShC.sh g a.wb1⟩⟩
instance : ShC (Link Q) := ⟨fun g a => ⟨ShC.sh g a.tau, ShC.sh g a.base, ShC.sh g a.logLen, ShC.sh g a.value⟩⟩
instance : ShC (Zerocheck Q) := ⟨fun g a => ⟨ShC.sh g a.what, ShC.sh g a.rt, ShC.sh g a.zo, ShC.sh g a.zt, ShC.sh g a.zy, ShC.sh g a.f, ShC.sh g a.moved, ShC.sh g a.cb⟩⟩
instance : ShC (Closed Q) := ⟨fun g a => ⟨ShC.sh g a.zo, ShC.sh g a.pt, ShC.sh g a.zc, ShC.sh g a.v, ShC.sh g a.lam, ShC.sh g a.value, ShC.sh g a.mv⟩⟩
instance : ShC (Start Q) := ⟨fun g a => ⟨ShC.sh g a.tk, ShC.sh g a.sel, ShC.sh g a.e0, ShC.sh g a.se, ShC.sh g a.claim⟩⟩

def kind (v : Nat) : Nat := min 3 (v / 2 ^ 60)
def steps (ks : Array Key) (i p : Nat) : Option (Array Int) := Id.run do
  let mut d : Array (Option Int) := #[none, none, none, none]
  for j in [i:i + p] do
    let a := ks[j]!; let b := ks[j + p]!
    if a.h != b.h || a.vs.size != b.vs.size then return none
    for x in [0:a.vs.size] do
      let u := a.vs[x]!; let v := b.vs[x]!
      if kind u != kind v then return none
      let e : Int := (v : Int) - u
      match d[kind u]! with
      | none => d := d.set! (kind u) (some e)
      | some e' => if e != e' then return none
  let r := d.map (·.getD 0)
  if r.all (0 ≤ ·) || r.all (· ≤ 0) then some r else none
def fits (a b : Key) (d : Array Int) : Bool :=
  a.h == b.h && a.vs.size == b.vs.size && (List.range a.vs.size).all fun x =>
    kind a.vs[x]! == kind b.vs[x]! && (b.vs[x]! : Int) == a.vs[x]! + d[kind a.vs[x]!]!

partial def listE {α} [Pr α] (xs : Array α) (ks : Array Key) (lo hi : Nat) (rest : Expr) : MetaM Expr := do
  let mut segs : Array (Nat × Nat × Nat × Array Int) := #[]
  let mut i := lo
  while i < hi do
    let mut best := (1, 1, (#[] : Array Int))
    for p in [1:min 300 ((hi - i) / 2) + 1] do
      if ks[i]!.h == ks[i + p]!.h then
        if let some d := steps ks i p then
          let mut j := i + 2 * p
          while j < hi && fits ks[j - p]! ks[j]! d do j := j + 1
          let m := (j - i) / p
          if (m - 1) * p > (best.2.1 - 1) * best.1 && m * p ≥ 3 then best := (p, m, d)
          if j == hi then break
    segs := segs.push (i, best.1, best.2.1, best.2.2)
    i := i + best.1 * best.2.1
  let ty := Pr.ty α
  let mut r := rest
  for (i0, p, m, d) in segs.reverse do
    if m == 1 then
      if h : i0 < xs.size then r := cons ty (← Pr.toE xs[i0]) r
    else
      let base ← listE xs ks i0 (i0 + p) (nil ty)
      let inst ← synthInstance (mkApp (mkConst ``ShC) ty)
      let up := d.all (0 ≤ ·)
      r := mkAppN (mkConst ``repC) (#[ty, inst, base, num m, toExpr up] ++ d.map (fun e => num e.natAbs) ++ #[r])
  return r

instance {α} [Pr α] : Pr (List α) where
  ty := tList (Pr.ty α)
  dflt := nil (Pr.ty α)
  toE l := let xs := l.toArray; listE xs (xs.map fun x => Pr.enc x {}) 0 xs.size (nil (Pr.ty α))
  enc l k := l.foldl (fun k x => Pr.enc x k) (k.tok l.length)

def term1 (v : Nat) (a : Q) (r : Expr) : Expr :=
  if a = q1 then mkApp2 (mkConst ``Vc) (num v) r else cons (tProd tN tQ) (pair tN tQ (num v) (qE a)) r
partial def lcE (l : List (Nat × Q)) : Expr :=
  match l with
  | [(v, c)] => if c = q1 then mkApp (mkConst ``V) (num v) else lcE.go l
  | [(v, a), (w, b), (x, c), (y, d)] =>
    if a = q1 && b = qy && c = qy2 && d = qy3 && w = v + 1 && x = v + 2 && y = v + 3 then mkApp (mkConst ``J) (num v) else lcE.go l
  | _ => lcE.go l
where go : List (Nat × Q) → Expr
  | [] => nil (tProd tN tQ)
  | [(v, a)] => if a = q1 && v = 3 * 2 ^ 60 then mkConst ``S0 else if a = q1 then mkApp (mkConst ``V) (num v)
      else cons (tProd tN tQ) (pair tN tQ (num v) (qE a)) (nil (tProd tN tQ))
  | (v, a) :: (w, b) :: (x, c) :: (y, d) :: r =>
    if a = q1 && b = qy && c = qy2 && d = qy3 && w = v + 1 && x = v + 2 && y = v + 3 then
      (if 2 ^ 60 ≤ v then mkApp2 (mkConst ``Kc) (num (v - 2 ^ 60)) (lcE.go r) else mkApp2 (mkConst ``Jc) (num v) (lcE.go r))
    else term1 v a (lcE.go ((w, b) :: (x, c) :: (y, d) :: r))
  | (v, a) :: r => term1 v a (lcE.go r)
def lcK (l : List (Nat × Q)) (k : Key) : Key :=
  l.foldl (fun k t => let k := qK t.2 k; { k with vs := k.vs.push t.1 }) (k.tok l.length)
instance (priority := high) : Pr (List (Nat × Q)) := ⟨tL, nil (tProd tN tQ), fun l => if l.any (fun t => 2 ^ 62 ≤ t.1) then throwError "a value reads a point past its bound" else pure (lcE l), lcK⟩
def poisoned (l : List (Nat × Q)) : Bool := l.any fun t => 2 ^ 62 ≤ t.1
def ptList (a : Nat → List (Nat × Q)) : List (List (Nat × Q)) := ((List.range 64).map a).takeWhile (!poisoned ·)
instance : Pr (Nat → List (Nat × Q)) where
  ty := mkForall `i .default tN tL
  dflt := mkApp2 (mkConst ``ofL) (num 0) (nil tL)
  toE a := return mkApp2 (mkConst ``ofL) (num (ptList a).length) (← Pr.toE (ptList a))
  enc a k := Pr.enc (ptList a) k
instance : Pr (Top.Weights Q) where
  ty := mkApp (mkConst ``Top.Weights) tQ
  dflt := mkApp2 (mkConst ``Top.Weights.eq) tQ (nil tL)
  toE | .eq a => return mkApp2 (mkConst ``Top.Weights.eq) tQ (← Pr.toE a)
      | .table a => return mkApp2 (mkConst ``Top.Weights.table) tQ (← Pr.toE a)
  enc | .eq a, k => Pr.enc a (k.tok 0) | .table a, k => Pr.enc a (k.tok 1)
instance : Pr (Hx Q) where
  ty := mkApp (mkConst ``Hx) tQ
  dflt := mkApp2 (mkConst ``Hx.lin) tQ (nil (tProd tN tQ))
  toE | .lin a => pure (mkApp2 (mkConst ``Hx.lin) tQ (lcE a))
      | .prod a b => pure (mkApp3 (mkConst ``Hx.prod) tQ (lcE a) (lcE b))
  enc | .lin a, k => lcK a (k.tok 0) | .prod a b, k => lcK b (lcK a (k.tok 1))

def z1 (l : List (Lc Q)) : List (Lc Q) := l.map fun _ => []
def z2 (l : List (List (Lc Q))) := l.map z1
def z3 (l : List (List (List (Lc Q)))) := l.map z2
class Zs (α : Type) where
  zs : α → α

instance : Pr (Tr Q) where
  ty := mkAppN (mkConst ``Tr) #[tQ]
  dflt := mkAppN (mkConst ``Tr.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt (Nat), Pr.dflt (Nat), Pr.dflt (List (Option (Lc Q))), Pr.dflt (Nat), Pr.dflt (Nat), Pr.dflt (Bool), Pr.dflt (Bool), Pr.dflt (List (List (List (Lc Q))))])
  toE a := return mkAppN (mkConst ``Tr.mk) (#[tQ] ++ #[← Pr.toE a.cap, ← Pr.toE a.msg, ← Pr.toE a.icap, ← Pr.toE a.src, ← Pr.toE a.id, ← Pr.toE a.slots, ← Pr.toE a.sq, ← Pr.toE a.j, ← Pr.toE a.called, ← Pr.toE a.drawn, ← Pr.toE (z3 a.log)])
  enc a k := Pr.enc (z3 a.log) <| Pr.enc a.drawn (Pr.enc a.called (Pr.enc a.j (Pr.enc a.sq (Pr.enc a.slots (Pr.enc a.id (Pr.enc a.src (Pr.enc a.icap (Pr.enc a.msg (Pr.enc a.cap (k))))))))))

instance {β : Type} [Pr β] : Pr (Paths.Path Q β) where
  ty := mkAppN (mkConst ``Paths.Path) #[tQ, Pr.ty β]
  dflt := mkAppN (mkConst ``Paths.Path.mk) (#[tQ, Pr.ty β] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt (List (List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt (β), Pr.dflt (List (List (Lc Q)))])
  toE a := return mkAppN (mkConst ``Paths.Path.mk) (#[tQ, Pr.ty β] ++ #[← Pr.toE a.row, ← Pr.toE a.bits, ← Pr.toE a.sels, ← Pr.toE a.cur, ← Pr.toE a.out, ← Pr.toE (z2 a.kids)])
  enc a k := Pr.enc (z2 a.kids) <| Pr.enc a.out (Pr.enc a.cur (Pr.enc a.sels (Pr.enc a.bits (Pr.enc a.row (k)))))

instance : Pr (Qv Q) where
  ty := mkAppN (mkConst ``Qv) #[tQ]
  dflt := mkAppN (mkConst ``Qv.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt (Option (List (List (Lc Q)))), Pr.dflt (List (List (Lc Q))), Pr.dflt (List (Nat × (Lc Q))), Pr.dflt (List (List (Lc Q))), Pr.dflt (List (List (List (Lc Q))))])
  toE a := return mkAppN (mkConst ``Qv.mk) (#[tQ] ++ #[← Pr.toE a.bits, ← Pr.toE a.sels, ← Pr.toE a.cur, ← Pr.toE a.parts, ← Pr.toE (z2 a.rows), ← Pr.toE (z3 a.kids)])
  enc a k := Pr.enc (z2 a.rows) <| Pr.enc (z3 a.kids) <| Pr.enc a.parts (Pr.enc a.cur (Pr.enc a.sels (Pr.enc a.bits (k))))

instance : Pr (Opn Q) where
  ty := mkAppN (mkConst ``Opn) #[tQ]
  dflt := mkAppN (mkConst ``Opn.mk) (#[tQ] ++ #[Pr.dflt (Nat), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt (List (List (Lc Q)))])
  toE a := return mkAppN (mkConst ``Opn.mk) (#[tQ] ++ #[← Pr.toE a.tree, Pr.dflt ((List (Lc Q))), ← Pr.toE a.row, ← Pr.toE (z2 a.kids)])
  enc a k := Pr.enc (z2 a.kids) <| Pr.enc a.row (Pr.enc a.tree (k))

instance : Pr (Opened Q) where
  ty := mkAppN (mkConst ``Opened) #[tQ]
  dflt := mkAppN (mkConst ``Opened.mk) (#[tQ] ++ #[Pr.dflt (Nat), Pr.dflt (List (List (Lc Q))), Pr.dflt (Nat), Pr.dflt (Option (List (Lc Q)))])
  toE a := return mkAppN (mkConst ``Opened.mk) (#[tQ] ++ #[← Pr.toE a.wd, ← Pr.toE a.cap, ← Pr.toE a.col0, ← Pr.toE a.weights])
  enc a k := Pr.enc a.weights (Pr.enc a.col0 (Pr.enc a.cap (Pr.enc a.wd (k))))

instance : Pr (QuerySet Q) where
  ty := mkAppN (mkConst ``QuerySet) #[tQ]
  dflt := mkAppN (mkConst ``QuerySet.mk) (#[tQ] ++ #[Pr.dflt ((Lc Q)), Pr.dflt (Nat), Pr.dflt (Nat), Pr.dflt (Nat), Pr.dflt (Nat), Pr.dflt (Nat), Pr.dflt (List Nat), Pr.dflt (List Nat), Pr.dflt (Bool), Pr.dflt (List (Opened Q))])
  toE a := return mkAppN (mkConst ``QuerySet.mk) (#[tQ] ++ #[← Pr.toE a.tag, ← Pr.toE a.dl, ← Pr.toE a.dn, ← Pr.toE a.n, ← Pr.toE a.depth, ← Pr.toE a.capb, ← Pr.toE a.steps, ← Pr.toE a.fam, ← Pr.toE a.words, ← Pr.toE a.trees])
  enc a k := Pr.enc a.trees (Pr.enc a.words (Pr.enc a.fam (Pr.enc a.steps (Pr.enc a.capb (Pr.enc a.depth (Pr.enc a.n (Pr.enc a.dn (Pr.enc a.dl (Pr.enc a.tag (k))))))))))

instance {β : Type} [Pr β] [Zs β] : Pr (Left Q β) where
  ty := mkAppN (mkConst ``Left) #[tQ, Pr.ty β]
  dflt := mkAppN (mkConst ``Left.mk) (#[tQ, Pr.ty β] ++ #[Pr.dflt (List ((List (Lc Q)) × (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((Lc Q)), Pr.dflt (β)])
  toE a := return mkAppN (mkConst ``Left.mk) (#[tQ, Pr.ty β] ++ #[← Pr.toE a.claims, ← Pr.toE a.slot, ← Pr.toE a.row, ← Pr.toE a.value, ← Pr.toE (Zs.zs a.rest)])
  enc a k := Pr.enc (Zs.zs a.rest) <| Pr.enc a.value (Pr.enc a.row (Pr.enc a.slot (Pr.enc a.claims (k))))

instance {β : Type} [Pr β] [Zs β] : Pr (InnerRows Q β) where
  ty := mkAppN (mkConst ``InnerRows) #[tQ, Pr.ty β]
  dflt := mkAppN (mkConst ``InnerRows.mk) (#[tQ, Pr.ty β] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt (List (List (Lc Q))), Pr.dflt ((Nat → List (Nat × Q))), Pr.dflt (Left Q β)])
  toE a := return mkAppN (mkConst ``InnerRows.mk) (#[tQ, Pr.ty β] ++ #[← Pr.toE (z1 a.hashed), ← Pr.toE a.digits, ← Pr.toE a.bits, ← Pr.toE a.digest, ← Pr.toE (z2 a.kids), ← Pr.toE a.root, ← Pr.toE a.left])
  enc a k := Pr.enc (z1 a.hashed) <| Pr.enc (z2 a.kids) <| Pr.enc a.left (Pr.enc a.root (Pr.enc a.digest (Pr.enc a.bits (Pr.enc a.digits (k)))))

instance : Pr (Top.PcsClaim Q) where
  ty := mkAppN (mkConst ``Top.PcsClaim) #[tQ]
  dflt := mkAppN (mkConst ``Top.PcsClaim.mk) (#[tQ] ++ #[Pr.dflt (Top.Weights Q), Pr.dflt (Top.Weights Q), Pr.dflt ((List (Lc Q))), Pr.dflt ((Lc Q))])
  toE a := return mkAppN (mkConst ``Top.PcsClaim.mk) (#[tQ] ++ #[← Pr.toE a.wCol, ← Pr.toE a.wBit, ← Pr.toE a.pRow, ← Pr.toE a.value])
  enc a k := Pr.enc a.value (Pr.enc a.pRow (Pr.enc a.wBit (Pr.enc a.wCol (k))))

instance : Pr (Top.Chal Q) where
  ty := mkAppN (mkConst ``Top.Chal) #[tQ]
  dflt := mkAppN (mkConst ``Top.Chal.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q)), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q)))])
  toE a := return mkAppN (mkConst ``Top.Chal.mk) (#[tQ] ++ #[← Pr.toE a.eta, ← Pr.toE a.chi, ← Pr.toE a.chip, ← Pr.toE a.etap, ← Pr.toE a.zeta, ← Pr.toE a.xi])
  enc a k := Pr.enc a.xi (Pr.enc a.zeta (Pr.enc a.etap (Pr.enc a.chip (Pr.enc a.chi (Pr.enc a.eta (k))))))

instance : Pr (Top.B2 Q) where
  ty := mkAppN (mkConst ``Top.B2) #[tQ]
  dflt := mkAppN (mkConst ``Top.B2.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q))])
  toE a := return mkAppN (mkConst ``Top.B2.mk) (#[tQ] ++ #[← Pr.toE a.pt, ← Pr.toE a.lt, ← Pr.toE a.ll, ← Pr.toE a.nl, ← Pr.toE a.rt, ← Pr.toE a.rk])
  enc a k := Pr.enc a.rk (Pr.enc a.rt (Pr.enc a.nl (Pr.enc a.ll (Pr.enc a.lt (Pr.enc a.pt (k))))))

instance : Pr (Top.Wire Q) where
  ty := mkAppN (mkConst ``Top.Wire) #[tQ]
  dflt := mkAppN (mkConst ``Top.Wire.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((Lc Q))])
  toE a := return mkAppN (mkConst ``Top.Wire.mk) (#[tQ] ++ #[← Pr.toE a.row, ← Pr.toE a.col, ← Pr.toE a.value])
  enc a k := Pr.enc a.value (Pr.enc a.col (Pr.enc a.row (k)))

instance : Pr (Top.C3Claim Q) where
  ty := mkAppN (mkConst ``Top.C3Claim) #[tQ]
  dflt := mkAppN (mkConst ``Top.C3Claim.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((Lc Q))])
  toE a := return mkAppN (mkConst ``Top.C3Claim.mk) (#[tQ] ++ #[← Pr.toE a.wcol, ← Pr.toE a.wbit, ← Pr.toE a.prow, ← Pr.toE a.value])
  enc a k := Pr.enc a.value (Pr.enc a.prow (Pr.enc a.wbit (Pr.enc a.wcol (k))))

instance : Pr (Top.GClaims Q) where
  ty := mkAppN (mkConst ``Top.GClaims) #[tQ]
  dflt := mkAppN (mkConst ``Top.GClaims.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q)) × (Lc Q)), Pr.dflt ((List (Lc Q)) × (Lc Q))])
  toE a := return mkAppN (mkConst ``Top.GClaims.mk) (#[tQ] ++ #[← Pr.toE a.g, ← Pr.toE a.gk])
  enc a k := Pr.enc a.gk (Pr.enc a.g (k))

instance : Pr (Top.RowsOut Q) where
  ty := mkAppN (mkConst ``Top.RowsOut) #[tQ]
  dflt := mkAppN (mkConst ``Top.RowsOut.mk) (#[tQ] ++ #[Pr.dflt (List (Top.C3Claim Q)), Pr.dflt (List (Top.Wire Q))])
  toE a := return mkAppN (mkConst ``Top.RowsOut.mk) (#[tQ] ++ #[← Pr.toE a.c3, ← Pr.toE a.wires])
  enc a k := Pr.enc a.wires (Pr.enc a.c3 (k))

instance : Pr (Top.BitClaim Q) where
  ty := mkAppN (mkConst ``Top.BitClaim) #[tQ]
  dflt := mkAppN (mkConst ``Top.BitClaim.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((Lc Q))])
  toE a := return mkAppN (mkConst ``Top.BitClaim.mk) (#[tQ] ++ #[← Pr.toE a.row, ← Pr.toE a.word, ← Pr.toE a.bit, ← Pr.toE a.value])
  enc a k := Pr.enc a.value (Pr.enc a.bit (Pr.enc a.word (Pr.enc a.row (k))))

instance : Pr (Top.LinkOut Q) where
  ty := mkAppN (mkConst ``Top.LinkOut) #[tQ]
  dflt := mkAppN (mkConst ``Top.LinkOut.mk) (#[tQ] ++ #[Pr.dflt (Top.BitClaim Q), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((Lc Q)), Pr.dflt ((List (Lc Q))), Pr.dflt ((Lc Q)), Pr.dflt ((List (Lc Q))), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q)), Pr.dflt (Top.Wire Q)])
  toE a := return mkAppN (mkConst ``Top.LinkOut.mk) (#[tQ] ++ #[← Pr.toE a.l, ← Pr.toE a.kKey, ← Pr.toE a.kU, ← Pr.toE a.kPi, ← Pr.toE a.kValue, ← Pr.toE a.gPt, ← Pr.toE a.gValue, ← Pr.toE a.gkPt, ← Pr.toE a.gkValue, ← Pr.toE a.kHalf, ← Pr.toE a.omega])
  enc a k := Pr.enc a.omega (Pr.enc a.kHalf (Pr.enc a.gkValue (Pr.enc a.gkPt (Pr.enc a.gValue (Pr.enc a.gPt (Pr.enc a.kValue (Pr.enc a.kPi (Pr.enc a.kU (Pr.enc a.kKey (Pr.enc a.l (k)))))))))))

instance : Pr (Top.Link Q) where
  ty := mkAppN (mkConst ``Top.Link) #[tQ]
  dflt := mkAppN (mkConst ``Top.Link.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt (Nat), Pr.dflt (Nat), Pr.dflt ((Lc Q))])
  toE a := return mkAppN (mkConst ``Top.Link.mk) (#[tQ] ++ #[← Pr.toE a.tau, ← Pr.toE a.base, ← Pr.toE a.logLen, ← Pr.toE a.value])
  enc a k := Pr.enc a.value (Pr.enc a.logLen (Pr.enc a.base (Pr.enc a.tau (k))))

instance : Pr (Top.Binding Q) where
  ty := mkAppN (mkConst ``Top.Binding) #[tQ]
  dflt := mkAppN (mkConst ``Top.Binding.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((Lc Q))])
  toE a := return mkAppN (mkConst ``Top.Binding.mk) (#[tQ] ++ #[← Pr.toE a.tau, ← Pr.toE a.pJ, ← Pr.toE a.value])
  enc a k := Pr.enc a.value (Pr.enc a.pJ (Pr.enc a.tau (k)))

instance : Pr (Top.Session Q) where
  ty := mkAppN (mkConst ``Top.Session) #[tQ]
  dflt := mkAppN (mkConst ``Top.Session.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt (Top.Binding Q), Pr.dflt ((List (Lc Q)))])
  toE a := return mkAppN (mkConst ``Top.Session.mk) (#[tQ] ++ #[← Pr.toE a.root, ← Pr.toE a.bind, ← Pr.toE a.pub])
  enc a k := Pr.enc a.pub (Pr.enc a.bind (Pr.enc a.root (k)))

instance : Pr (Top.TableClaim Q) where
  ty := mkAppN (mkConst ``Top.TableClaim) #[tQ]
  dflt := mkAppN (mkConst ``Top.TableClaim.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q))])
  toE a := return mkAppN (mkConst ``Top.TableClaim.mk) (#[tQ] ++ #[← Pr.toE a.row, ← Pr.toE a.col, ← Pr.toE a.lambda, ← Pr.toE a.value])
  enc a k := Pr.enc a.value (Pr.enc a.lambda (Pr.enc a.col (Pr.enc a.row (k))))

instance : Pr (Top.MessageClaim Q) where
  ty := mkAppN (mkConst ``Top.MessageClaim) #[tQ]
  dflt := mkAppN (mkConst ``Top.MessageClaim.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((Lc Q))])
  toE a := return mkAppN (mkConst ``Top.MessageClaim.mk) (#[tQ] ++ #[← Pr.toE a.slot, ← Pr.toE a.row, ← Pr.toE a.value])
  enc a k := Pr.enc a.value (Pr.enc a.row (Pr.enc a.slot (k)))

instance : Pr (Top.Closed Q) where
  ty := mkAppN (mkConst ``Top.Closed) #[tQ]
  dflt := mkAppN (mkConst ``Top.Closed.mk) (#[tQ] ++ #[Pr.dflt (Top.PcsClaim Q), Pr.dflt (Top.TableClaim Q), Pr.dflt (Option (Top.MessageClaim Q))])
  toE a := return mkAppN (mkConst ``Top.Closed.mk) (#[tQ] ++ #[← Pr.toE a.main, ← Pr.toE a.table, ← Pr.toE a.message])
  enc a k := Pr.enc a.message (Pr.enc a.table (Pr.enc a.main (k)))

def zOpn (o : Opn Q) : Opn Q := ⟨0, [], z1 o.row, z2 o.kids⟩
def zQv (v : Qv Q) : Qv Q := { rows := z2 v.rows, kids := z3 v.kids }
def zOut (a : Opening.Out Q) : Opening.Out Q := ⟨[], [], a.set0.map zQv, a.setA.map zQv, a.set1.map zQv, a.setB.map zQv⟩
instance : Zs (Opening.Out Q) := ⟨zOut⟩
instance : Zs (Top.Leaves Q (Opening.Out Q) × List (Nat × Q) × List (List (Nat × Q)) × Tr Q) :=
  ⟨fun a => ({ a.1 with table := ⟨[], [], [], []⟩, wires := [], message := none }, [], [],
    { cap := [], msg := [], icap := [], drawn := a.2.2.2.drawn, log := a.2.2.2.log })⟩

/-- The circuit near category 3 reads the digest words after the inner verifier, so its run keeps them. -/
initialize keepClear : IO.Ref Bool ← IO.mkRef false
instance {β : Type} [Pr β] [Zs β] : Pr (Top.Leaves Q β) where
  ty := mkAppN (mkConst ``Top.Leaves) #[tQ, Pr.ty β]
  dflt := mkAppN (mkConst ``Top.Leaves.mk) (#[tQ, Pr.ty β] ++ #[Pr.dflt (Top.TableClaim Q), Pr.dflt (List (Top.Wire Q)), Pr.dflt (Option (Top.MessageClaim Q)), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt (List (Opn Q)), Pr.dflt (β)])
  toE a := return mkAppN (mkConst ``Top.Leaves.mk) (#[tQ, Pr.ty β] ++ #[← Pr.toE a.table, ← Pr.toE a.wires, ← Pr.toE a.message, Pr.dflt ((List (Lc Q))), ← Pr.toE (if ← keepClear.get then a.clear else []), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), ← Pr.toE (a.opened.map zOpn), ← Pr.toE (Zs.zs a.rest)])
  enc a k := Pr.enc (a.opened.map zOpn) <| Pr.enc (Zs.zs a.rest) <| Pr.enc a.message (Pr.enc a.wires (Pr.enc a.table (k)))

instance : Pr (Red Q) where
  ty := mkAppN (mkConst ``Red) #[tQ]
  dflt := mkAppN (mkConst ``Red.mk) (#[tQ] ++ #[Pr.dflt ((Lc Q)), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q)))])
  toE a := return mkAppN (mkConst ``Red.mk) (#[tQ] ++ #[← Pr.toE a.h, ← Pr.toE a.rho, ← Pr.toE a.ch, ← Pr.toE a.col])
  enc a k := Pr.enc a.col (Pr.enc a.ch (Pr.enc a.rho (Pr.enc a.h (k))))

instance : Pr (Rung Q) where
  ty := mkAppN (mkConst ``Rung) #[tQ]
  dflt := mkAppN (mkConst ``Rung.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt (List (Hx Q)), Pr.dflt (List (Hx Q))])
  toE a := return mkAppN (mkConst ``Rung.mk) (#[tQ] ++ #[← Pr.toE a.s, ← Pr.toE a.x0, ← Pr.toE a.x1])
  enc a k := Pr.enc a.x1 (Pr.enc a.x0 (Pr.enc a.s (k)))

instance : Pr (Drawn Q) where
  ty := mkAppN (mkConst ``Drawn) #[tQ]
  dflt := mkAppN (mkConst ``Drawn.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((Lc Q)), Pr.dflt (List ((Lc Q) × (Lc Q) × (Lc Q)))])
  toE a := return mkAppN (mkConst ``Drawn.mk) (#[tQ] ++ #[← Pr.toE a.words, ← Pr.toE a.gamma, ← Pr.toE a.ms])
  enc a k := Pr.enc a.ms (Pr.enc a.gamma (Pr.enc a.words (k)))

instance : Pr (Commit Q) where
  ty := mkAppN (mkConst ``Commit) #[tQ]
  dflt := mkAppN (mkConst ``Commit.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q)), Pr.dflt (Drawn Q)])
  toE a := return mkAppN (mkConst ``Commit.mk) (#[tQ] ++ #[← Pr.toE a.cap, ← Pr.toE a.z, ← Pr.toE a.v, ← Pr.toE a.d])
  enc a k := Pr.enc a.d (Pr.enc a.v (Pr.enc a.z (Pr.enc a.cap (k))))

instance : Pr (Tape Q) where
  ty := mkAppN (mkConst ``Tape) #[tQ]
  dflt := mkAppN (mkConst ``Tape.mk) (#[tQ] ++ #[Pr.dflt (Commit Q), Pr.dflt (Commit Q), Pr.dflt ((Lc Q)), Pr.dflt ((List (Lc Q))), Pr.dflt (Drawn Q)])
  toE a := return mkAppN (mkConst ``Tape.mk) (#[tQ] ++ #[← Pr.toE a.b0, ← Pr.toE a.b1, ← Pr.toE a.zj, ← Pr.toE a.fin, ← Pr.toE a.b2])
  enc a k := Pr.enc a.b2 (Pr.enc a.fin (Pr.enc a.zj (Pr.enc a.b1 (Pr.enc a.b0 (k)))))

instance : Pr (Fixed Q) where
  ty := mkAppN (mkConst ``Fixed) #[tQ]
  dflt := mkAppN (mkConst ``Fixed.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q)))])
  toE a := return mkAppN (mkConst ``Fixed.mk) (#[tQ] ++ #[← Pr.toE a.r0, ← Pr.toE a.r1, ← Pr.toE a.r2, ← Pr.toE a.col0, ← Pr.toE a.col1])
  enc a k := Pr.enc a.col1 (Pr.enc a.col0 (Pr.enc a.r2 (Pr.enc a.r1 (Pr.enc a.r0 (k)))))

instance : Pr (Scales Q) where
  ty := mkAppN (mkConst ``Scales) #[tQ]
  dflt := mkAppN (mkConst ``Scales.mk) (#[tQ] ++ #[Pr.dflt (List (List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q))])
  toE a := return mkAppN (mkConst ``Scales.mk) (#[tQ] ++ #[← Pr.toE a.los, ← Pr.toE a.q, ← Pr.toE a.gv, ← Pr.toE a.igv, ← Pr.toE a.x, ← Pr.toE a.d, ← Pr.toE a.id])
  enc a k := Pr.enc a.id (Pr.enc a.d (Pr.enc a.x (Pr.enc a.igv (Pr.enc a.gv (Pr.enc a.q (Pr.enc a.los (k)))))))

instance : Pr (Opening.Out Q) where
  ty := mkAppN (mkConst ``Opening.Out) #[tQ]
  dflt := mkAppN (mkConst ``Opening.Out.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt (List (Qv Q)), Pr.dflt (List (Qv Q)), Pr.dflt (List (Qv Q)), Pr.dflt (List (Qv Q))])
  toE a := return mkAppN (mkConst ``Opening.Out.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), ← Pr.toE (a.set0.map zQv), ← Pr.toE (a.setA.map zQv), ← Pr.toE (a.set1.map zQv), ← Pr.toE (a.setB.map zQv)])
  enc a k := Pr.enc (a.set0.map zQv) <| Pr.enc (a.setA.map zQv) <| Pr.enc (a.set1.map zQv) <| Pr.enc (a.setB.map zQv) k

instance : Pr (Rows.Cells Q) where
  ty := mkAppN (mkConst ``Rows.Cells) #[tQ]
  dflt := mkAppN (mkConst ``Rows.Cells.mk) (#[tQ] ++ #[Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q)), Pr.dflt ((Nat → List (Nat × Q))), Pr.dflt ((Nat → List (Nat × Q))), Pr.dflt ((Nat → List (Nat × Q))), Pr.dflt ((List (Lc Q)))])
  toE a := return mkAppN (mkConst ``Rows.Cells.mk) (#[tQ] ++ #[← Pr.toE a.v, ← Pr.toE a.va, ← Pr.toE a.xp, ← Pr.toE a.pa, ← Pr.toE a.lp, ← Pr.toE a.d])
  enc a k := Pr.enc a.d (Pr.enc a.lp (Pr.enc a.pa (Pr.enc a.xp (Pr.enc a.va (Pr.enc a.v (k))))))

instance : Pr (Link.Tail Q) where
  ty := mkAppN (mkConst ``Link.Tail) #[tQ]
  dflt := mkAppN (mkConst ``Link.Tail.mk) (#[tQ] ++ #[Pr.dflt ((Nat → List (Nat × Q))), Pr.dflt ((Nat → List (Nat × Q))), Pr.dflt ((Nat → List (Nat × Q))), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q)), Pr.dflt ((Nat → List (Nat × Q))), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q))])
  toE a := return mkAppN (mkConst ``Link.Tail.mk) (#[tQ] ++ #[← Pr.toE a.row, ← Pr.toE a.bit, ← Pr.toE a.word, ← Pr.toE a.vL, ← Pr.toE a.vK, ← Pr.toE a.gPt, ← Pr.toE a.half, ← Pr.toE a.gVal, ← Pr.toE a.gkVal])
  enc a k := Pr.enc a.gkVal (Pr.enc a.gVal (Pr.enc a.half (Pr.enc a.gPt (Pr.enc a.vK (Pr.enc a.vL (Pr.enc a.word (Pr.enc a.bit (Pr.enc a.row (k)))))))))

instance : Pr (Link.Point Q) where
  ty := mkAppN (mkConst ``Link.Point) #[tQ]
  dflt := mkAppN (mkConst ``Link.Point.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q)))])
  toE a := return mkAppN (mkConst ``Link.Point.mk) (#[tQ] ++ #[← Pr.toE a.pl, ← Pr.toE a.cw, ← Pr.toE a.lo, ← Pr.toE a.blk])
  enc a k := Pr.enc a.blk (Pr.enc a.lo (Pr.enc a.cw (Pr.enc a.pl (k))))

instance : Pr (Tree.BotOut Q) where
  ty := mkAppN (mkConst ``Tree.BotOut) #[tQ]
  dflt := mkAppN (mkConst ``Tree.BotOut.mk) (#[tQ] ++ #[Pr.dflt ((Nat → List (Nat × Q))), Pr.dflt ((Nat → List (Nat × Q))), Pr.dflt ((Nat → List (Nat × Q))), Pr.dflt ((Lc Q)), Pr.dflt ((Nat → List (Nat × Q))), Pr.dflt ((Nat → List (Nat × Q))), Pr.dflt ((Nat → List (Nat × Q))), Pr.dflt ((Lc Q))])
  toE a := return mkAppN (mkConst ``Tree.BotOut.mk) (#[tQ] ++ #[← Pr.toE a.row, ← Pr.toE a.word, ← Pr.toE a.bit, ← Pr.toE a.value, ← Pr.toE a.rb, ← Pr.toE a.tp, ← Pr.toE a.rt, ← Pr.toE a.dv])
  enc a k := Pr.enc a.dv (Pr.enc a.rt (Pr.enc a.tp (Pr.enc a.rb (Pr.enc a.value (Pr.enc a.bit (Pr.enc a.word (Pr.enc a.row (k))))))))

instance : Pr (Rows Q) where
  ty := mkAppN (mkConst ``Rows) #[tQ]
  dflt := mkAppN (mkConst ``Rows.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q)))])
  toE a := return mkAppN (mkConst ``Rows.mk) (#[tQ] ++ #[← Pr.toE a.lag, ← Pr.toE a.al, ← Pr.toE a.rt, ← Pr.toE a.zt, ← Pr.toE a.zy, ← Pr.toE a.wb1])
  enc a k := Pr.enc a.wb1 (Pr.enc a.zy (Pr.enc a.zt (Pr.enc a.rt (Pr.enc a.al (Pr.enc a.lag (k))))))

instance : Pr (Link Q) where
  ty := mkAppN (mkConst ``Link) #[tQ]
  dflt := mkAppN (mkConst ``Link.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt (Nat), Pr.dflt (Nat), Pr.dflt ((Lc Q))])
  toE a := return mkAppN (mkConst ``Link.mk) (#[tQ] ++ #[← Pr.toE a.tau, ← Pr.toE a.base, ← Pr.toE a.logLen, ← Pr.toE a.value])
  enc a k := Pr.enc a.value (Pr.enc a.logLen (Pr.enc a.base (Pr.enc a.tau (k))))

instance : Pr (Zerocheck Q) where
  ty := mkAppN (mkConst ``Zerocheck) #[tQ]
  dflt := mkAppN (mkConst ``Zerocheck.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((Lc Q))])
  toE a := return mkAppN (mkConst ``Zerocheck.mk) (#[tQ] ++ #[← Pr.toE a.what, ← Pr.toE a.rt, ← Pr.toE a.zo, ← Pr.toE a.zt, ← Pr.toE a.zy, ← Pr.toE a.f, ← Pr.toE a.moved, ← Pr.toE a.cb])
  enc a k := Pr.enc a.cb (Pr.enc a.moved (Pr.enc a.f (Pr.enc a.zy (Pr.enc a.zt (Pr.enc a.zo (Pr.enc a.rt (Pr.enc a.what (k))))))))

instance : Pr (Closed Q) where
  ty := mkAppN (mkConst ``Closed) #[tQ]
  dflt := mkAppN (mkConst ``Closed.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((List (Lc Q))), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q)), Pr.dflt (Option (Lc Q))])
  toE a := return mkAppN (mkConst ``Closed.mk) (#[tQ] ++ #[← Pr.toE a.zo, ← Pr.toE a.pt, ← Pr.toE a.zc, ← Pr.toE a.v, ← Pr.toE a.lam, ← Pr.toE a.value, ← Pr.toE a.mv])
  enc a k := Pr.enc a.mv (Pr.enc a.value (Pr.enc a.lam (Pr.enc a.v (Pr.enc a.zc (Pr.enc a.pt (Pr.enc a.zo (k)))))))

instance : Pr (Start Q) where
  ty := mkAppN (mkConst ``Start) #[tQ]
  dflt := mkAppN (mkConst ``Start.mk) (#[tQ] ++ #[Pr.dflt ((List (Lc Q)) × (List (Lc Q))), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q)), Pr.dflt ((Lc Q))])
  toE a := return mkAppN (mkConst ``Start.mk) (#[tQ] ++ #[← Pr.toE a.tk, ← Pr.toE a.sel, ← Pr.toE a.e0, ← Pr.toE a.se, ← Pr.toE a.claim])
  enc a k := Pr.enc a.claim (Pr.enc a.se (Pr.enc a.e0 (Pr.enc a.sel (Pr.enc a.tk (k)))))

initialize entRef : IO.Ref Nat ← IO.mkRef 0
@[noinline, never_extract] unsafe def bumpU (n : Nat) : Bool := unsafeBaseIO do entRef.modify (· + n); pure true
@[implemented_by bumpU] def bump (_ : Nat) : Bool := true
def counting : Chk where
  plain _ a b c := !poisoned (a ++ b ++ c) && bump (a.length + b.length + c.length + 2)
  grp _ l c := !(l.any fun p => poisoned (p.1 ++ p.2)) && !poisoned c && bump ((l.map fun p => p.1.length + p.2.length).sum + c.length + 8)
  lin _ a := !poisoned a && bump (a.length + 1)
  unit _ := bump 1
  and _ := bump 1

def iK : Ck Q := counting.ck

structure Out where
  (val tr st : Expr)
  (start n ent hb : Nat)
  big : Bool
deriving Inhabited

def stE (s : Sh Q) : MetaM Expr := do
  if s.bad then throwError "the run set bad"
  return mkAppN (mkConst ``stt) #[← Pr.toE s.pend, num s.nP, num s.nG, num s.nL, num s.words, num s.units, num s.nand]

@[noinline] def timed {α} (f : Unit → α) : IO (α × Nat × Nat) := do
  let e ← entRef.get; let h ← IO.getNumHeartbeats
  let r ← IO.lazyPure f
  return (r, (← entRef.get) - e, (← IO.getNumHeartbeats) - h)

def over (B : Nat × Nat) (e h : Nat) : Bool := e * B.2 + h * B.1 > B.1 * B.2

def runV {α : Type} [Pr α] (thr : Nat) (f : Unit → α) : MetaM Out := do
  let (a, _, h) ← timed f
  return { (default : Out) with val := ← (if h < thr then pure default else Pr.toE a), hb := h, big := thr ≤ h }
def runM {α : Type} (pr : α → MetaM Expr) (B : Nat × Nat) (f : Unit → α × Sh Q) : MetaM Out := do
  let (r, e, h) ← timed f
  if over B e h then return { (default : Out) with ent := e, hb := h, big := true }
  return { (default : Out) with val := ← pr r.1, st := ← stE r.2, ent := e, hb := h }
def runT {α : Type} (pr : α → MetaM Expr) (B : Nat × Nat) (f : Unit → (α × Tr Q) × Sh Q) : MetaM Out := do
  let (r, e, h) ← timed f
  if over B e h then return { (default : Out) with ent := e, hb := h, big := true }
  return { (default : Out) with val := ← pr r.1.1, tr := ← Pr.toE r.1.2, st := ← stE r.2, ent := e, hb := h }
def prOf (α : Type) [Pr α] : α → MetaM Expr := Pr.toE
def prNo (α : Type) : α → MetaM Expr := fun _ => pure default

def segs {ι A : Type} (B : Nat × Nat) (l : List ι) (a0 : A) (c0 : Sh Q) (step : A → ι → Sh Q → A × Sh Q)
    (reset : A → A) (pr : A → MetaM (Expr × Expr)) (prI : ι → MetaM Expr) : MetaM (Array Out) := do
  let mut out := #[]
  let mut a := a0; let mut c := c0; let mut i := 0; let mut s := 0; let mut e := 0; let mut h := 0
  for x in l do
    let (r, e1, h1) ← timed fun _ => step a x c
    let big := over B e1 h1
    let mut r := r
    if (big || over B (e + e1) (h + h1)) && s < i then
      let (v, t) ← pr a
      out := out.push { val := v, tr := t, st := ← stE c, start := s, n := i - s, ent := e, hb := h, big := false }
      r := step (reset a) x c
      s := i; e := 0; h := 0
    if big then
      out := out.push { (default : Out) with val := ← prI x, start := i, n := 1, ent := e1, hb := h1, big := true }
      a := reset r.1; c := r.2; s := i + 1
    else
      a := r.1; c := r.2; e := e + e1; h := h + h1
    i := i + 1
  let (v, t) ← pr a
  return out.push { val := v, tr := t, st := ← stE c, start := s, n := i - s, ent := e, hb := h, big := false }

def segSeq {ι α : Type} (pr : List α → MetaM Expr) (prI : ι → MetaM Expr) (B) (f : ι → M Q α) (l : List ι) (c : Sh Q) :=
  segs B l ([] : List α) c (fun a x c => let r := f x c; (r.1 :: a, r.2)) (fun _ => [])
    (fun a => return (← pr a.reverse, default)) prI
def segSeqT {ι α : Type} (pr : List α → MetaM Expr) (prI : ι → MetaM Expr) (B) (f : ι → T Q α) (l : List ι) (t : Tr Q) (c : Sh Q) :=
  segs B l (([] : List α), t) c (fun a x c => let r := f x a.2 c; ((r.1.1 :: a.1, r.1.2), r.2)) (fun a => ([], a.2))
    (fun a => return (← pr a.1.reverse, ← Pr.toE a.2)) prI
def segTurns {ι α : Type} (pr : α → MetaM Expr) (prI : ι → MetaM Expr) (B) (f : α → ι → M Q α) (l : List ι) (z : α) (c : Sh Q) :=
  segs B l z c f id (fun a => return (← pr a, default)) prI
def segTurnsT {ι α : Type} (pr : α → MetaM Expr) (prI : ι → MetaM Expr) (B) (f : α → ι → T Q α) (l : List ι) (z : α) (t : Tr Q) (c : Sh Q) :=
  segs B l (z, t) c (fun a x c => f a.1 x a.2 c) id (fun a => return (← pr a.1, ← Pr.toE a.2)) prI

def elems {ι : Type} (prI : ι → MetaM Expr) (l : List ι) : MetaM (Array Out) := do
  let mut o := #[]
  for x in l do o := o.push { (default : Out) with val := ← prI x, start := o.size, n := 1, big := true }
  return o.push { (default : Out) with start := o.size, big := true }

end Cut
