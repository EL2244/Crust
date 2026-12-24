import RecursiveNode.RecursiveNode
/-! The steps lk, lj, sgx (null), rl, ra, rj (jn) beside V, mg, mv of the recursive step. Each check or wire of these steps has a number n; P.off (slot (143 + n)) deletes it.
    Tags: ok 1030, sn 1031, ls 1034, ra 1051, bw 1052, tu 1053, lf 1054, wk 1055, tv 1057, clr 203. -/
namespace LedgerRules.RecursiveRows.WideDebts
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows.RecursiveSoundness
/-- what the rows outside the hash glue say: a hash row on (key, message), the link relation L on (ak, kd), R on (f, kd) -/
structure Box (W : Type) where
  (sg lrel rr : W → W → Bool)
  tf : W → Bool
  fr : Bool      -- plain children are NOT opened (used for supply only)
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (d : Nat) (alg : U) (X : Box W)
def ck (n : Nat) (b : Bool) : Bool := P.off (.slot (143 + n)) || b
def sw {α : Type} (n : Nat) (x y : α) : α := if P.off (.slot (143 + n)) then y else x
def bw (x e : W) : W := o.H 1052 [x, e]
def wk (x y : W) : W := o.H 1055 [x, y]
def it (t a : W) : W := o.H DomainTagNumber.it [t, a]
/-- an opening of bw, if b -/
structure Ob (W : Type) where
  b : Bool
  (x d : W)
def Ob.ok (q : Ob W) (l : W) : Bool := ck P 1 (!q.b || l == bw o q.x q.d)
def Ob.val (q : Ob W) (l : W) : W := if q.b then q.x else l
def rebw (b : Bool) (x e : W) : W := if b then bw o x e else x
/-- a child read without lift, or none -/
structure Kd (W : Type) where
  has : Bool
  (u x : W)
  (s0 s1 : Slot W)
def Kd.ok (q : Kd W) (k : W) : Bool := ck P 8 (!q.has || k == it o q.u q.x) && ck P 9 (q.has || q.u == zero o && q.x == zero o) && q.s0.ok o true 5 q.u && q.s1.ok o true 5 q.u
def Kd.calls (q : Kd W) : Cs W := (DomainTagNumber.it, [q.u, q.x]) :: (ups o q.s0.v q.s0.p).2 ++ (ups o q.s1.v q.s1.p).2
/-- a machine: state, checks, calls -/
def run {σ β : Type} (f : σ → β → σ × Bool × Cs W) : List β → σ → σ × Bool × Cs W
  | [], s => (s, true, [])
  | y :: l, s => let a := f s y; let b := run f l a.1; (b.1, a.2.1 && b.2.1, a.2.2 ++ b.2.2)
/-! lj -/
structure Ln (W : Type) where
  on : Bool
  (ak kd pk w2 salt tx fr : W)      -- w2: the word hashed beside ak; fr: the word on a cut wire
  p : Path W Bool
def Ln.sndC (x : Ln W) : Call W := (203, [sw P 3 x.ak x.fr, x.w2])
def Ln.row (x : Ln W) : Rb W := ⟨[x.pk, hc o (x.sndC P)], [], [], x.p⟩
def Ln.tu (m : W) (x : Ln W) : Call W := (1053, [x.salt, sw P 4 m x.fr])
def Ln.tv (m : W) (x : Ln W) : Call W := (1057, [hc o (x.tu P m), x.tx])      -- tx is a free word
def Ln.dr (m : W) (x : Ln W) : Call W := (1051, [hc o (x.tv o P m), x.kd])
def owe (m : W) (s : Bool × W) (x : Ln W) : (Bool × W) × Bool × Cs W := let u := sw P 5 (hc o (x.dr o P m)) x.fr; let a := sw P 6 x.on false
  ((s.1 || a, if a then (if sw P 7 s.1 false then sn o s.2 u else u) else s.2), true, [(tsn, [s.2, u]), x.sndC P, x.tu P m, x.tv o P m, x.dr o P m])
structure Lj (W : Type) where
  k : Kd W
  b : Ob W
  g : Gw W
  l : List (Ln W)
  j : Bool
def lfC (q : List (W × W)) : Call W := (1054, q.flatMap fun x => [x.1, x.2])
def Lj.gw (w : Lj W) : Gw W := { w.g with x := w.b.val w.k.s0.v, rs := w.l.map fun x => (x.on, x.row o P, w.g.msg) }
def Lj.lf (w : Lj W) : Call W := lfC (w.l.map fun x => (x.ak, x.kd))
def Lj.ow (w : Lj W) := run (owe o P w.g.msg) w.l (w.b.b, w.b.d)
def Lj.ok' (w : Lj W) (y : U × U) : Call W := okC o y.1 y.2 w.g.msg w.g.au
def Lj.y (w : Lj W) (y : U × U) : W := rebw o (w.ow o P).1.1 (hc o (w.ok' o y)) (w.ow o P).1.2
def Lj.t (w : Lj W) (y : U × U) : W := if w.j then sn o (w.y o P y) w.k.s1.v else w.y o P y
def Lj.ok (w : Lj W) (k0 k1 : W) (y : U × U) : Bool := w.k.ok o P k0 && ck P 2 (k1 == hc o w.lf) && w.b.ok o P w.k.s0.v && core o (fun _ _ => true) d alg (w.gw o P) == some y
def Lj.calls (w : Lj W) (y : U × U) : Cs W := (DomainTagNumber.it, [w.t o P y, w.k.x]) :: w.lf :: (1052, [w.b.x, w.b.d]) :: w.ok' o y :: (1052, [hc o (w.ok' o y), (w.ow o P).1.2]) :: (tsn, [w.y o P y, w.k.s1.v]) ::
  w.k.calls o ++ coreC o d alg (w.gw o P) ++ (w.ow o P).2.2
/-! sgx, null -/
def gY (w : Gw W) (b : Ob W) (y : U × U) : W := rebw o (sw P 10 b.b false) (hc o (w.out o y)) b.d
def gW (w : Gw W) (b : Ob W) : Gw W := { w with x := b.val w.x, rs := w.rs.map fun z => (z.1, z.2.1, w.msg) }
def gA (w : Gw W) : W := if w.keep && !w.nul then w.ca else zero o
/-! rl. A leaf: word u, its opening v under d1 (bit m), or slot 0's value z (put); S joins (e) or replaces (rep) -/
structure Lf (W : Type) where
  (u v : W)
  (e rep m put : Bool)
  y : SPub W U
  w : SWit W U Bool
def Lf.val (z : W) (x : Lf W) : W := if x.put then z else if x.m then x.v else x.u
def Lf.out (z : W) (x : Lf W) : W := if x.e then (if x.rep then itemS (ChainCircuits.val o) x.y else sn o (x.val z) (itemS (ChainCircuits.val o) x.y)) else x.val z
structure Rl (W : Type) where
  w : RecursiveRows.Wit W
  (t x fr : W)
  (s0 s1 : Slot W)
  (b0 b1 : Ob W)
  g : Gw W
  z : Bool × Rb W × W      -- the hash row
  lv : List (Lf W)
  j : List Bool
  (ou eq lt st ow : Bool)      -- wrap, equal debts, slot 0 joins on the left, st, d1 is owed
def Rl.gw (w : Rl W) : Gw W := { w.g with x := w.b0.val w.s0.v, rs := [w.z] }
def Rl.inn (w : Rl W) := tree o false false w.lv.length (w.lv.map (·.u)) w.j
def Rl.out (w : Rl W) := tree o false false w.lv.length (w.lv.map (·.out o (w.b0.val w.s0.v))) w.j
def Rl.t1 (w : Rl W) : W := if w.lt then sn o (w.b0.val w.s0.v) (w.out o).1 else (w.out o).1
def Rl.dd (w : Rl W) : W := if sw P 11 w.b0.b false then (if sw P 12 w.ow false then (if w.eq then w.b0.d else sn o w.b0.d w.b1.d) else w.b0.d) else w.b1.d
def Rl.t2 (w : Rl W) : W := rebw o w.ou (w.t1 o) (w.dd o P)
def Rl.root (w : Rl W) : W := if w.st then sw P 20 w.z.2.2 w.fr else it o (w.t2 o P) w.x
def Rl.tail (w : Rl W) : Bool := ck P 13 (!w.eq || w.b0.d == w.b1.d) && ck P 14 (!w.b0.b || w.ou) && ck P 15 (!w.ow || w.ou) && ck P 16 (!w.b1.b || w.ow) && ck P 19 (!w.st || X.tf (w.z.2.1.key (val o)))
def Rl.ok (w : Rl W) (kid : W) (y : U × U) : Bool := w.w.ok o P k1 [kid] && (Step.n k1 [kid] w.w).root o == it o w.t w.x && w.s0.ok o true 5 w.t && w.s1.ok o true 5 w.t && w.b0.ok o P w.s0.v && w.b1.ok o P w.s1.v &&
  core o X.sg d alg w.gw == some y && (w.inn o).1 == w.b1.val w.s1.v && w.tail o P X && w.lv.all fun x => (R o P Hs box (.s x.y) (.s x.w)).isSome &&
    (!x.e || y.1 == 0 && w.g.au == x.w.au && w.g.msg == x.w.msg (val o) P x.y) && ck P 17 (!x.m || w.ow) && ck P 18 (!x.m || x.u == bw o x.v w.b1.d)
def Rl.calls (w : Rl W) : Cs W := (DomainTagNumber.it, [w.t, w.x]) :: (DomainTagNumber.it, [w.t2 o P, w.x]) :: (1052, [w.b0.x, w.b0.d]) :: (1052, [w.b1.x, w.b1.d]) :: (1052, [w.t1 o, w.dd o P]) :: (tsn, [w.b0.val w.s0.v, (w.out o).1]) :: (tsn, [w.b0.d, w.b1.d]) ::
  (ups o w.s0.v w.s0.p).2 ++ (ups o w.s1.v w.s1.p).2 ++ coreC o d alg w.gw ++ (w.inn o).2 ++ (w.out o).2 ++ w.lv.flatMap fun x => [(tsn, [x.val (w.b0.val w.s0.v), itemS (val o) x.y]), (1052, [x.v, w.b1.d])]
/-! rj, jn. Machine: bits split, paid, swap, hold is empty, see, next. Walk: pop, pay, emit, emit the row word, see, next. -/
structure Ms (W : Type) where
  (b0 b1 b2 b3 b4 b5 : Bool)
  (a0 a1 r0 r1 q0 q1 : W)
def Ms.see (y : Ms W) (r : W) : Bool := ck P 22 (!y.b4 || r == ls o y.r0 y.r1) && ck P 23 (!y.b5 || y.b4) && ck P 24 (!y.b1 || y.b4)
/-- state (cur, hold, R) -/
def mach (s : W × W × W) (y : Ms W) : (W × W × W) × Bool × Cs W := let v := if y.b0 then y.a1 else s.1; let u := if y.b1 then zero o else v
  let h := sw P 27 (if y.b1 then s.2.1 else if y.b3 then u else sn o s.2.1 u) y.q0
  ((if y.b0 then y.a0 else if y.b2 then s.2.1 else u, if y.b0 then h else if y.b2 then u else s.2.1, if y.b5 then y.r0 else s.2.2),
    ck P 21 (!y.b0 || s.1 == sn o y.a0 y.a1) && y.see o P s.2.2 && ck P 25 (!y.b1 || v == y.r1) && ck P 26 (!y.b3 || s.2.1 == zero o), [(tsn, [y.a0, y.a1]), (tls, [y.r0, y.r1]), (tsn, [s.2.1, u])])
/-- state (A, output left, R) -/
def pace (s : W × W × W) (y : Ms W) : (W × W × W) × Bool × Cs W := let v := if y.b3 then y.r1 else if y.b1 then y.q0 else y.a1
  ((if y.b0 then y.a0 else s.1, if y.b2 then y.q1 else s.2.1, if y.b5 then y.r0 else s.2.2),
    ck P 31 (!y.b0 || s.1 == ls o y.a0 y.a1) && y.see o P s.2.2 && ck P 32 (!y.b1 || y.a1 == bw o y.q0 y.r1) && ck P 33 (!y.b3 || y.b4) && ck P 34 (!y.b2 || y.b0 || y.b3) && ck P 35 (!y.b2 || s.2.1 == ls o y.q1 v),
    [(tls, [y.a0, y.a1]), (tls, [y.r0, y.r1]), (1052, [y.q0, y.r1]), (tls, [y.q1, v])])
structure Pw (W : Type) where
  k : Kd W
  s2 : Slot W      -- jn: R
  b : Ob W
  (m q : List (Ms W))
  (out c : W)
  (e0 e1 e2 e3 e4 e5 e6 : Bool)      -- hold is empty, all paid, spill in, rest of A, rest of R, spill out, join
  jn : Bool      -- row words may leave; a spill keeps the rest of R
variable (w : Pw W) (r : W)
def Pw.M := run (mach o P) w.m (w.b.d, zero o, r)
def Pw.dd : W := if w.e0 then (w.M o P r).1.1 else sn o (w.M o P r).1.2.1 (w.M o P r).1.1
def Pw.N := run (pace o P) w.q (rebw o (w.b.b && !w.e1) (w.b.val w.k.s0.v) (w.dd o P r), if w.e2 then w.c else w.out, (w.M o P r).1.2.2)
def Pw.uv : W × W := if w.e5 then (if w.jn then sn o (w.N o P r).1.1 (w.N o P r).1.2.2 else (w.N o P r).1.1, wk o (w.N o P r).1.2.1 w.out) else (w.out, w.k.s1.v)
def Pw.t : W := if w.e5 || w.e6 then sn o (w.uv o P r).1 (w.uv o P r).2 else (w.uv o P r).1
def Pw.ok (k0 : W) : Bool := w.k.ok o P k0 && w.b.ok o P w.k.s0.v && (w.M o P r).2.1 && ck P 28 (!w.e0 || (w.M o P r).1.2.1 == zero o) && ck P 29 (!w.e1 || w.dd o P r == zero o) &&
  ck P 30 (!w.e2 || w.k.s1.v == wk o w.c w.out) && (w.N o P r).2.1 && ck P 36 (w.e5 || (w.N o P r).1.2.1 == if w.e4 then (w.N o P r).1.2.2 else if w.e3 then (w.N o P r).1.1 else zero o)
def Pw.calls : Cs W := (DomainTagNumber.it, [w.t o P r, w.k.x]) :: (1052, [w.b.x, w.b.d]) :: (tsn, [(w.M o P r).1.2.1, (w.M o P r).1.1]) :: (1052, [w.b.val w.k.s0.v, w.dd o P r]) :: (1055, [w.c, w.out]) ::
  (1055, [(w.N o P r).1.2.1, w.out]) :: (tsn, [(w.uv o P r).1, (w.uv o P r).2]) :: (tsn, [(w.N o P r).1.1, (w.N o P r).1.2.2]) :: w.k.calls o ++ (w.M o P r).2.2 ++ (w.N o P r).2.2
/-- V, mg, mv (no S leaf); null, sgx; lk; lj; rl; ra; rj (k1 = some root of ra) or jn; wq (the lists of ra leaves as one list) -/
inductive St (W : Type)
  | baseStep (s : Step W) | g (w : Gw W) (b : Ob W) (y : U × U) | l (q : List (W × W)) | j (k0 k1 : W) (w : Lj W) (y : U × U) | r (kid : W) (w : Rl W) (y : U × U)
  | a (q : List ((W × W) × Bool)) | p (k0 : W) (k1 : Option W) (w : Pw W) | q (u : List (List (W × Bool)))
def St.kind : St W → Nat | l _ => 1 | a _ => 2 | _ => 0
def St.base : St W → List (Step W)
  | baseStep s => [s] | .r kid w _ => .n k1 [kid] w.w :: (w.lv.filter (·.e)).map fun x => .s x.y x.w | _ => []
def St.root : St W → W
  | baseStep s => s.root o | g w b y => if w.nul && !w.keep then zero o else it o (gY o P w b y) (gA o w) | l u => hc o (lfC u) | j _ _ w y => it o (w.t o P y) w.k.x | .r _ w _ => w.root o P
  | a u => (raL o u).1 | p _ k w => it o (w.t o P (k.getD w.s2.v)) w.k.x | q u => it o (chain o (zero o) u.flatten).1 (zero o)
def St.own : St W → Cs W
  | baseStep _ => [] | g w b y => (DomainTagNumber.it, [gY o P w b y, gA o w]) :: (DomainTagNumber.it, [w.x, w.ca]) :: (1052, [b.x, b.d]) :: w.out o y :: (1052, [hc o (w.out o y), b.d]) :: coreC o d alg (gW w b)
  | l u => [lfC u] | j _ _ w y => w.calls o P d alg y | .r _ w _ => w.calls o P d alg | a u => (raL o u).2 ++ u.map fun x => (1051, [x.1.1, x.1.2])
  | p _ k w => w.calls o P (k.getD w.s2.v) ++ if k.isSome then [] else (ups o w.s2.v w.s2.p).2
  | q u => (DomainTagNumber.it, [(chain o (zero o) u.flatten).1, zero o]) :: (chain o (zero o) u.flatten).2 ++ u.flatMap fun x => (chain o (zero o) x).2
def St.calls (s : St W) : Cs W := s.own o P d alg ++ s.base.flatMap (·.calls o)
/-- K i: the roots of earlier steps of kind i (children are typed by id) -/
def St.ok (K : Nat → List W) : St W → Bool
  | baseStep (.s ..) => false | baseStep s => s.ok o P Hs box (K 0)
  | g w b y => (if w.nul then w.x == zero o && !b.b else (K 0).contains w.kid && (!(w.on || w.keep) || w.kid == it o w.x w.ca)) && b.ok o P w.x && core o (fun _ _ => true) d alg (gW w b) == some y &&
      w.rs.all fun z => X.sg (z.2.1.key (val o)) z.2.2 && (!z.1 || z.2.2 == w.msg)
  | l u => u.all fun x => ck P 39 (X.lrel x.1 x.2)
  | j k0 k1 w y => (K 0).contains k0 && (X.fr || (K 1).contains k1) && w.ok o P d alg k0 k1 y
  | .r kid w y => (K 0).contains kid && w.ok o P Hs d alg X kid y
  | a u => u.all fun x => ck P 38 (X.rr x.1.1 x.1.2)
  | p k0 k w => (K 0).contains k0 && (match k with | some z => ck P 37 (X.fr || (K 2).contains z) | none => w.s2.ok o true 5 w.k.u) && w.ok o P (k.getD w.s2.v) k0 && (w.jn == k.isNone && ck P 44 (w.jn || !w.e4 && w.q.all (!·.b3)))
  | q u => u.all fun x => ck P 43 ((zero o :: K 2).contains (chain o (zero o) x).1)
def roots (l : List (St W)) (i : Nat) : List W := (l.filter (·.kind == i)).map (·.root o P)
def valid : List (St W) → Bool
  | [] => true
  | s :: l => s.ok o P Hs d alg X (roots o P l) && valid l
/-- the roots made at b = 1, with key and message of the row -/
def stps (l : List (St W)) : List (W × W × W) := l.flatMap fun | .r _ w _ => if w.st then [(w.root o P, w.z.2.1.key (val o), w.z.2.2)] else [] | _ => []
/-! The statement: a bundle shows its word core, or bw(core, kw) beside a row (f, kd); Check computes f = H_tv(tau, txid) -/
def wordC (u : W × Cs W) : Option (W × W) → W × Cs W
  | none => u | some x => (bw o u.1 (o.H 1051 [x.1, x.2]), (1052, [u.1, o.H 1051 [x.1, x.2]]) :: (1051, [x.1, x.2]) :: u.2)
structure Ev (W : Type) where
  ls : List (List W)
  a : W
  row : Body W → Option (W × W)
  l : List (St W)
def Ev.els (e : Ev W) (p : Pack W) : List (W × Cs W) := p.map fun y => wordC o (unit o (y.1.facts o P y.2.2)) (e.row y.1)
def Ev.own (e : Ev W) (c : Nat) (p : Pack W) : Cs W := (DomainTagNumber.it, [(parts o c e.ls).1, e.a]) :: (parts o c e.ls).2 ++ (e.els o P p).flatMap (·.2)
/-- Check passed and the object has the derivation e.l; vr: Ver on the rows shown (False for a block) -/
def Ev.Ok (vr : W → W → Prop) (e : Ev W) (c : Nat) (p : Pack W) : Prop := valid o P Hs d alg X e.l ∧ (∀ y ∈ p, y.2.2 = e.a) ∧ it o (parts o c e.ls).1 e.a ∈ roots o P e.l 0 ∧
  (e.els o P p).map (·.1) ⊆ e.ls.flatten ∧ ∀ y ∈ p, ∀ x, e.row y.1 = some x → vr x.1 x.2
end LedgerRules.RecursiveRows.WideDebts
