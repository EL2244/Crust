import Small.LowFace
import Small.Big
import Small.Mem
import Lang.HeapCall
/-! The relations between states of the language and of the intermediate form. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

/-- The entries of A lie at address a, with width w. -/
def Holds (s : Ir.St) (a : Nat) (w : W) (A : Array Nat) : Prop :=
  inside (s.read ++ s.write) a (A.size * nb w) = true ∧ ∀ i < A.size, load s.mem (a + i <<< sh w) (nb w) = rd A i
def Ir.Opd.below (n : Nat) : Opd → Prop | .var y => y < n | .lit _ => True
/-- The access path c leads to address a and length len, through variables below n. -/
structure Leads (c : Acc) (n fp : Nat) (s : Ir.St) (a len : Nat) : Prop where
  at_ : c.base.elim fp s.var + c.disp = a
  len : c.len.val s = len
  low : (∀ y ∈ c.base, y < n) ∧ c.len.below n
/-- The table T lies where C says. -/
def TabAt (C : Cfg) (base : Nat) (s : Ir.St) (T : Table) : Prop :=
  ∀ off, C.tab.lookup (key T.name) = some off → Holds s (base + off) T.w T.data
/-- All variables that e reads are live. -/
def _root_.Threshold.Lang.Expr.only (live : Nat → Prop) : Expr → Prop
  | .var y => live y
  | .get _ e | .tab _ e | .low _ e | .fit _ e => e.only live
  | .bin _ _ a b => a.only live ∧ b.only live
  | .sel c a b => c.only live ∧ a.only live ∧ b.only live
  | _ => True
/-- What expressions read: s holds the live variables and the arrays of the view v. -/
structure View (x : Ctx) (n : Nat) (d : Dyn) (live : Nat → Prop) (v : Lang.St) (s : Ir.St) : Prop where
  vars : ∀ y, live y → y < x.h.vars.length → s.var (x.vb + y) = v.var y ∧ v.var y < (x.h.var y).w.lim
  low : x.vb + x.h.vars.length ≤ n
  arr : ∀ a c, x.acc a = some c → Leads c n d.fp s (d.ad.getD a 0) (v.arr a).size ∧ Holds s (d.ad.getD a 0) (x.h.arr a).w (v.arr a)
  ends : ∀ r ∈ s.read ++ s.write, r.1 + r.2 + 2 ^ 33 ≤ 2 ^ 64
/-- Only variables from n on have changed. -/
structure Same (n : Nat) (s s' : Ir.St) : Prop where
  mem : s'.mem = s.mem
  read : s'.read = s.read
  write : s'.write = s.write
  done : s'.done = s.done
  var : ∀ y < n, s'.var y = s.var y

/-- The code of a callee in C.vec: it reads its arrays, writes only its own frame, and gives the result. -/
def VecOk (C : Cfg) (p : Proc) (q : Fn) (g : Dyn → K Unit) : Prop :=
  let pa := paramAcc p.head.params (1 + p.head.vars.length)
  p.head.locals = [] ∧ q.ps = List.range (1 + p.head.nargs) ++ pa.2.1 ∧ q.gap ≤ q.frame ∧
  ∀ (E : Env) enter (d : Dyn) (ρ : Places) (m : Lang.St) (s : Ir.St) k t r, d.base = E.base →
    View ⟨p.head, 1, pa.1, q.gap, q.frame, false⟩ pa.2.2 d (fun _ => True) (ρ.view m) s → m.vars.size = p.head.vars.length →
    (∀ T ∈ p.tables, TabAt C d.base s T) → d.fp + q.frame ≤ s.mem.size → s.mem.size + 2 ^ 33 ≤ 2 ^ 64 →
    (∀ r ∈ s.read ++ s.write, apart r (d.fp + q.gap, q.frame - q.gap)) → Big E.O E.durable p.body ρ m k t r →
    ∃ m', r = some (m', k) ∧ m'.arrs = m.arrs ∧ ∀ v, p.res.eval (ρ.view m') = some v → v < (p.res.width p.head).lim ∧
      ∃ u s', exec E enter d.fp q.frame q.body s = some (u, false, s') ∧ q.res.val s' = v ∧ s'.done = s.done ∧
        s'.mem.size = s.mem.size ∧ (∀ a, ¬(d.fp + q.gap ≤ a ∧ a < d.fp + q.frame) → rd s'.mem a = rd s.mem a) ∧
        noLeak u = noLeak t ∧ ∀ κ, Turns (g d κ) (t ++ [.leak (p.res.leak (ρ.view m'))]) u (κ ())

/-- What stays fixed in a call of an entry: R, the ranges that are only read, with the content m0; the workspace from lo to top. -/
structure Globe where
  C : Cfg
  E : Env
  tbl : Nat → Option Info
  L : List Proc
  R : List (Nat × Nat)
  m0 : Array Nat
  (lo top : Nat)
/-- A block of the heap: address, width, number of entries, and whether it may be written. -/
structure Blk where
  (a : Nat) (w : W) (size : Nat) (wr : Bool)
def Blk.range (b : Blk) : Nat × Nat := (b.a, b.size * nb b.w)

/-- The statement itself calls the calling program. -/
def _root_.Threshold.Lang.Stmt.speaks : Stmt → Bool
  | .seq a b | .ite _ a b => a.speaks || b.speaks
  | .for _ _ _ b => b.speaks
  | .reveal .. | .reveals .. | .commit .. | .reply .. => true
  | _ => false

variable (G : Globe)
def Globe.tab (T : Table) : Prop := TabAt G.C G.E.base ⟨fun _ => 0, G.m0, G.R, [], 0⟩ T
/-- The callees, tables and hash functions of c are known. -/
structure Known (c : Stmt) : Prop where
  calls : ∀ q ∈ c.direct, q ∈ G.L ∧ (inline q.head q.body = false →
    ∃ f i, fnOf G.C q = some f ∧ G.E.P (key q.head.name) = some (.proc f) ∧ G.tbl (key q.head.name) = some i ∧ ranked G.tbl i f = true)
  hooks : ∀ x ∈ c.hashes, G.E.P (key (hasher x.1 x.2).head.name) = some (.hook x.1 x.2)
  tabs : ∀ e ∈ c.exprs, ∀ T ∈ e.tables, G.tab T
  outs : c.speaks = true → ∀ k ∈ [1, 2, 3], G.E.P k = some (.out k)
/-- The memory of s holds the blocks bl of the heap of m; the workspace from lim on is free. -/
structure Mem (bl : List Blk) (m : Lang.St) (s : Ir.St) (lim : Nat) : Prop where
  size : s.mem.size = G.m0.size
  read : s.read = G.R
  span : G.lo ≤ lim ∧ lim ≤ G.top
  safe : ∀ r ∈ s.write, (∀ q ∈ G.R, apart r q) ∧ apart r (lim, G.top - lim) ∧ r.1 + r.2 ≤ G.m0.size
  fixed : ∀ a, inside G.R a 1 = true → rd s.mem a % 256 = rd G.m0 a % 256
  len : bl.length = m.arrs.size
  blk : ∀ (j : Nat) (b : Blk), bl[j]? = some b → (m.arr j).size = b.size ∧ Holds s b.a b.w (m.arr j) ∧ (b.wr → inside s.write b.a (b.size * nb b.w) = true)
  apart : ∀ (i j : Nat) (b b' : Blk), bl[i]? = some b → bl[j]? = some b' → i ≠ j → b.wr = true → apart b.range b'.range
/-- The region r of the heap lies at address a, in a block of width w that may be written if wr. -/
def Lies (bl : List Blk) (r : Region) (w : W) (wr : Bool) (a : Nat) : Prop :=
  ∃ b, bl[r.a]? = some b ∧ b.w = w ∧ a = b.a + r.off <<< sh w ∧ r.off + r.len ≤ b.size ∧ (wr → b.wr)
/-- Variables that the code of a statement leaves alone: below n, and none of the procedure. -/
def Ctx.other (x : Ctx) (n y : Nat) : Prop := y < n ∧ (y < x.vb ∨ x.vb + x.h.vars.length ≤ y)
structure Rel (x : Ctx) (n : Nat) (d : Dyn) (bl : List Blk) (ρ : Places) (m : Lang.St) (s : Ir.St) : Prop where
  dyn : d.base = G.E.base ∧ d.io = G.E.io ∧ d.durable = G.E.durable
  mem : Mem G bl m s (d.fp + x.frame)
  io : s.var 0 = G.E.io ∧ 0 < x.vb
  nv : m.vars.size = x.h.vars.length ∧ x.vb + x.h.vars.length ≤ n
  vars : ∀ y < x.h.vars.length, s.var (x.vb + y) = m.var y ∧ m.var y < (x.h.var y).w.lim
  arr : ∀ a c, x.acc a = some c → Leads c n d.fp s (d.ad.getD a 0) (ρ.at a).len ∧ a < ρ.length ∧
    Lies bl (ρ.at a) (x.h.arr a).w (x.h.writable a) (d.ad.getD a 0) ∧ (∀ y ∈ c.base, x.other n y) ∧ ∀ y, c.len = .var y → x.other n y
  alias : Apart (x.h.writable · = true) ρ m
  lens : x.top → ∀ a < x.h.params.length, d.lens.getD a 0 = (ρ.at a).len
/-- The 16 bytes for revealed scalars may be written and hold no block. -/
def Scratch (x : Ctx) (d : Dyn) (bl : List Blk) (s : Ir.St) : Prop :=
  inside s.write (d.fp + x.scr) 16 = true ∧ x.scr + 16 ≤ x.frame ∧ ∀ b ∈ bl, apart b.range (d.fp + x.scr, 16)
/-- Memory has changed only in blocks that may be written, and in the workspace from fp on. -/
def Framed (bl : List Blk) (fp : Nat) (s s' : Ir.St) : Prop :=
  ∀ a, (∀ b ∈ bl, b.wr = true → ¬(b.a ≤ a ∧ a < b.a + b.size * nb b.w)) → ¬(fp ≤ a ∧ a < G.top) → rd s'.mem a = rd s.mem a
structure Keeps (x : Ctx) (n fp : Nat) (bl : List Blk) (s s' : Ir.St) : Prop where
  mem : Framed G bl fp s s'
  write : s'.write = s.write
  var : ∀ y, x.other n y → s'.var y = s.var y
/-- The callees of the code have room and depth. -/
def Fit (dep lim : Nat) (code : Code) : Prop :=
  ∀ g ∈ code.calls, ∃ i, G.tbl g = some i ∧ lim + i.room ≤ G.top ∧ i.deep < dep

/-- The code, run from s, follows a run with the events t and the end r. -/
def Follows (x : Ctx) (n dep : Nat) (d : Dyn) (bl : List Blk) (ρ : Places) (code : Code) (f : Nat → K Nat) (s : Ir.St)
    (t : Events) (r : End) : Prop :=
  ∃ u b s', exec G.E (run G.E dep) d.fp x.frame code s = some (u, b, s') ∧ noLeak u = noLeak t ∧
    match r with
    | some (m', k') => b = false ∧ s'.done = k' ∧ Rel G x n d bl ρ m' s' ∧ Keeps G x n d.fp bl s s' ∧ ∀ κ, Turns (f s.done κ) t u (κ k')
    | none => b = true ∧ x.top = true ∧ ∀ κ, Turns (f s.done κ) t u .done
def Claim (c : Stmt) : Prop :=
  ∀ x n code f, lowC G.C c x n = some (code, f) → Known G c → ∀ dep d bl ρ m s t r, Fit G dep (d.fp + x.frame) code →
    Rel G x n d bl ρ m s → (scalars c = true → Scratch x d bl s) → Big G.E.O G.E.durable c ρ m s.done t r →
    Follows G x n dep d bl ρ code (f d) s t r

/-- The arguments of a callee with head g: scalars vs, and regions rs of the heap at the addresses ad. -/
structure Args (g : Head) (bl : List Blk) (vs : List Nat) (rs : List Region) (ad : List Nat) (m : Lang.St) : Prop where
  len : vs.length = g.nargs ∧ g.nargs ≤ g.vars.length ∧ rs.length = g.params.length ∧ ad.length = rs.length
  vals : ∀ j < vs.length, vs.getD j 0 < (g.var j).w.lim
  lies : ∀ (j : Nat) (r : Region), rs[j]? = some r → Lies bl r (g.arr j).w (g.arr j).out (ad.getD j 0)
  fits : g.fits vs.length (rs.map (·.len)) = true
  alias : Apart (g.writable · = true) (inner g rs m) (entered g vs m)
/-- A callee p with the code q and the leakage T, on the frame at d.fp with its arrays at d.ad. -/
def FnOk (p : Proc) (q : Fn) (T : Dyn → Nat → K Nat) : Prop :=
  ∀ dep (d : Dyn) bl vs rs m (s : Ir.St) t r, Fit G dep (d.fp + q.frame) q.body → d.fp + q.frame ≤ G.top →
    d.base = G.E.base ∧ d.io = G.E.io ∧ d.durable = G.E.durable → Mem G bl m s d.fp → Args p.head bl vs rs d.ad m →
    s.var = Ir.bind q.ps (G.E.io :: vs ++ passed (d.ad.zip (rs.map (·.len))) p.head.params) →
    Big G.E.O G.E.durable p.body (inner p.head rs m) (entered p.head vs m) s.done t r →
    q.ps.length = (G.E.io :: vs ++ passed (d.ad.zip (rs.map (·.len))) p.head.params).length ∧
    ∃ m' k', r = some (m', k') ∧ ∀ v, p.res.eval ((inner p.head rs m).view m') = some v → v < (p.res.width p.head).lim ∧
      ∃ u s', run G.E (dep + 1) q d.fp s = some (u, false, s') ∧ q.res.val s' = v ∧ s'.done = k' ∧
        Mem G bl (left m m') { s' with write := s.write } d.fp ∧ Framed G bl d.fp s s' ∧ noLeak u = noLeak t ∧
        ∀ κ, Turns (T d s.done κ) (t ++ [.leak (p.res.leak ((inner p.head rs m).view m'))]) u (κ k')
/-- The code of a callee in C.vec that writes its arrays. -/
def MapOk (p : Proc) (q : Fn) (g : Dyn → K Unit) : Prop :=
  ∀ G : Globe, (G.m0.size + 2 ^ 33 ≤ 2 ^ 64 ∧ G.top ≤ G.m0.size ∧ G.E.io < 2 ^ 64) →
    (∀ q ∈ G.R, q.1 + q.2 ≤ G.m0.size ∧ apart q (G.lo, G.top - G.lo)) → FnOk G p q fun d k => do g d; pure k
def Cfg.Sound (C : Cfg) : Prop := ∀ p q g, C.vec p = some (q, g) → VecOk C p q g ∨ MapOk p q g
structure Globe.Ok : Prop where
  vec : G.C.Sound
  procs : ∀ p ∈ G.L, Known G p.body ∧ ∀ T ∈ p.res.tables, G.tab T
  size : G.m0.size + 2 ^ 33 ≤ 2 ^ 64 ∧ G.top ≤ G.m0.size ∧ G.E.io < 2 ^ 64
  read : ∀ q ∈ G.R, q.1 + q.2 ≤ G.m0.size ∧ apart q (G.lo, G.top - G.lo)
/-- The leakage of a callee, as in lowC. -/
def fnFlow (C : Cfg) (p : Proc) (d : Dyn) (k : Nat) : K Nat :=
  match C.vec p, frameOf C false p.head p.body with
  | some v, _ => do v.2 d; pure k
  | none, some (y, m, _) => match lowC C p.body y m, lowE C y false p.res m with
    | some b, some r => do let k ← b.2 (d.enter d.fp y d.ad) k; r.2.2.2.run (d.enter d.fp y d.ad); pure k
    | _, _ => pure k
  | _, _ => pure k

end Small
