import Aggregate.Circuit.Statement.Fidelity.Lists
import Aggregate.Kernel.Proof.ProductDefs
/-! # Tests on rows that read packed data

The data hold the terms of table 0 in a tree over row instances, with templates, values and the six tables of the
placement, all packed into numbers. -/

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fidelity.Tie

inductive NT
  | l (v : Nat)
  | n (a b : NT)

def NT.get : NT → Nat → Nat
  | .l v, _ => v
  | .n a b, i => cond (Nat.beq (Nat.land i 1) 0) (a.get (Nat.shiftRight i 1)) (b.get (Nat.shiftRight i 1))

inductive ST
  | s (start p d off base : Nat)
  | n (pivot : Nat) (a b : ST)

def tabAt (t : NT) (i : Nat) : Nat :=
  lit (Nat.shiftRight i 4) fun h =>
    Nat.land (Nat.shiftRight (t.get h) (Nat.mul 24 (Nat.land i 15))) 16777215

def ST.at (t : NT) (x : Nat) : ST → Nat
  | .s start p d off base => lit (Nat.sub x start) fun y =>
      Nat.add (Nat.add base (tabAt t (Nat.add off (Nat.mod y p)))) (Nat.mul d (Nat.div y p))
  | .n pivot a b => cond (Nat.blt x pivot) (a.at t x) (b.at t x)

structure Plc where
  (size mask : Nat)
  segs : ST
  tab : NT

def ST.narrow (lo hi : Nat) : ST → ST
  | .s start p d off base => .s start p d off base
  | .n pivot a b => cond (Nat.ble pivot lo) (b.narrow lo hi)
      (cond (Nat.ble pivot hi) (.n pivot a b) (a.narrow lo hi))

def Plc.near (p : Plc) (h : Nat) : ST :=
  lit (Nat.shiftLeft h 4) fun lo => lit (Nat.add lo 15) fun hi => p.segs.narrow lo hi

def Plc.at (p : Plc) (x : Nat) : Nat :=
  cond (Nat.ble p.size x) 0
    (lit (Nat.shiftRight x 4) fun h => Nat.land ((p.near h).at p.tab x) p.mask)

structure Tm where (tpl r0 sr c0 sc len coef : Nat)

inductive TT
  | e
  | n (terms : Nat) (a b : TT)

def TT.here : TT → Nat
  | .e => 0
  | .n t _ _ => t

def TT.kid (b : Nat) : TT → TT
  | .e => .e
  | .n _ l r => cond (Nat.beq b 0) l r

def f16 (n i : Nat) : Nat := Nat.land (Nat.shiftRight n i) 65535

def decTerms (rest : List Tm) : Nat → Nat → List Tm
  | 0, _ => rest
  | k + 1, n => lit (Nat.land n 5192296858534827628530496329220095) fun w =>
      lit (f16 w 0) fun a => lit (f16 w 16) fun b => lit (f16 w 32) fun c => lit (f16 w 48) fun d =>
      lit (f16 w 64) fun e => lit (f16 w 80) fun f => lit (f16 w 96) fun g =>
      lit (Nat.shiftRight n 112) fun m => ⟨a, b, c, d, e, f, g⟩ :: decTerms rest k m

def termsOf (n : Nat) (rest : List Tm) : List Tm := decTerms rest (Nat.land n 65535) (Nat.shiftRight n 16)

def Tm.meets (lo hi : Nat) (t : Tm) : Bool :=
  cond (Nat.blt t.r0 hi) (Nat.ble lo (Nat.add t.r0 (Nat.mul t.sr (Nat.pred t.len)))) false

def keep (lo hi : Nat) : List Tm → List Tm
  | [] => []
  | t :: l => cond (t.meets lo hi) (t :: keep lo hi l) (keep lo hi l)

structure Dat where
  ly : Lay
  deep : Nat
  terms : TT
  (tpls rows vals : NT)
  (wire unit and row group lin : Plc)
  (st0 stn : Nat)

variable (D : Dat) (mul : Nat → Nat → Nat)

def cand : Nat → Nat → List Tm × TT
  | 0, _ => (termsOf D.terms.here [], D.terms)
  | d + 1, b => lit (Nat.shiftRight b 1) fun h =>
      match cand d h with
      | (l, t) => lit (Nat.sub (Nat.add D.deep 2) d) fun s =>
        lit (Nat.shiftLeft b s) fun lo => lit (Nat.shiftLeft (Nat.succ b) s) fun hi =>
        match t.kid (Nat.land b 1) with
        | .e => (keep lo hi l, .e)
        | .n w x y => (termsOf w (keep lo hi l), .n w x y)

def valAt (i : Nat) : Nat :=
  lit (Nat.shiftRight i 2) fun h => Nat.land (Nat.shiftRight (D.vals.get h) (Nat.mul 256 (Nat.land i 3)))
    115792089237316195423570985008687907853269984665640564039457584007913129639935

def spread : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => lit (Nat.shiftRight n 24) fun m => Nat.lor (Nat.shiftLeft
      (Nat.land (Nat.shiftRight n 8) 65535) (Nat.mul 16 (Nat.land n 255))) (spread k m)

def tplAt (tp : Nat) : Nat := lit (D.tpls.get tp) fun n => spread (Nat.land n 255) (Nat.shiftRight n 8)

def prodAt (k v : Nat) : Nat :=
  cond (Nat.beq k 0) (valAt D v) (cond (Nat.beq v 0) (valAt D k) (mul (valAt D k) (valAt D v)))

def rowGo (c : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => lit (Nat.shiftRight n 20) fun m => lit (Nat.land (Nat.shiftRight n 6) 16383) fun v =>
      Nat.xor (Nat.shiftLeft (prodAt D mul c v) (Nat.mul 256 (Nat.land n 63))) (rowGo c k m)

def rowOf (id c : Nat) : Nat :=
  lit (D.rows.get id) fun n => rowGo D mul c (Nat.land n 255) (Nat.shiftRight n 8)

structure Hit where (wide coef base : Nat)

def hit (t : Tm) (i : Nat) (rest : List Hit) : List Hit :=
  lit (tplAt D t.tpl) fun m => lit (Nat.add t.c0 (Nat.mul t.sc i)) fun c => ⟨m, t.coef, c⟩ :: rest

def hitAll (t : Tm) (rest : List Hit) : Nat → List Hit
  | 0 => rest
  | i + 1 => hit D t i (hitAll t rest i)

def hitsGo (R : Nat) : List Tm → List Hit
  | [] => []
  | t :: l => cond (Nat.blt R t.r0) (hitsGo R l) <|
      cond (Nat.beq t.sr 0) (cond (Nat.beq R t.r0) (hitAll D t (hitsGo R l) t.len) (hitsGo R l)) <|
      lit (Nat.sub R t.r0) fun y => lit (Nat.div y t.sr) fun i =>
        cond (Nat.blt i t.len) (cond (Nat.beq (Nat.mod y t.sr) 0) (hit D t i (hitsGo R l)) (hitsGo R l))
          (hitsGo R l)

def hits (R : Nat) : List Hit := lit (Nat.shiftRight R 3) fun b => hitsGo D R (cand D D.deep b).1

def unionGo : List Hit → Nat
  | [] => 0
  | h :: l => Nat.lor h.wide (unionGo l)

def subGo (g : Nat) : List Hit → List Hit
  | [] => []
  | ⟨m, k, c⟩ :: l => lit (Nat.land (Nat.shiftRight m (Nat.mul 256 g))
      115792089237316195423570985008687907853269984665640564039457584007913129639935) fun w =>
      cond (Nat.beq w 0) (subGo g l) (⟨w, k, c⟩ :: subGo g l)

def hitsIn (R g : Nat) : List Hit := subGo g (hits D R)

def unionAt (R g : Nat) : Nat := unionGo (hitsIn D R g)

def putB (b x : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(b, x)]
  | (c, y) :: l => cond (Nat.beq b c) ((c, Nat.xor x y) :: l) ((c, y) :: putB b x l)

def zeros : List (Nat × Nat) → Bool
  | [] => true
  | (_, y) :: l => cond (Nat.beq y 0) (zeros l) false

def sweep (sh : Nat) : List Hit → List (Nat × Nat) → Bool
  | [], r => zeros r
  | ⟨m, k, c⟩ :: l, r => lit (f16 m sh) fun id => cond (Nat.beq id 0) (sweep sh l r)
      (sweep sh l (putB c (rowOf D mul id k) r))

def wireAt (x : Nat) : Nat := D.wire.at x
def wireB (x : Nat) : Nat := Nat.shiftRight (wireAt D x) 6
def wireS (x : Nat) : Nat := Nat.mul 256 (Nat.land (wireAt D x) 63)
def unitB (x : Nat) : Nat := D.unit.at x
def andAt (x : Nat) : Nat := D.and.at x

def place (v : Nat) (k : Nat → Nat → Bool) : Bool :=
  cond (Nat.ble 1152921504606846976 v)
    (cond (Nat.ble 2305843009213693952 v)
      (cond (Nat.ble 3458764513820540928 v)
        (lit (Nat.sub v 3458764513820540928) fun x => cond (Nat.ble D.stn x) false
          (lit (Nat.add D.st0 x) fun a => lit (Nat.shiftRight a 6) fun b => k b (Nat.mul 256 (Nat.land a 63))))
        (lit (Nat.shiftRight (Nat.sub v 2305843009213693952) 2) fun u => lit (andAt D u) fun s =>
          lit (Nat.shiftRight s 3) fun b =>
            k b (Nat.mul 256 (Nat.add (Nat.land s 7) (Nat.mul 8 (Nat.land v 3))))))
      (lit (Nat.shiftRight (Nat.sub v 1152921504606846976) 6) fun u => lit (unitB D u) fun b =>
        k b (Nat.mul 256 (Nat.land v 63))))
    (lit (wireB D v) fun b => k b (wireS D v))

def keys (k : List (Nat × Nat) → Bool) : Lc Q → Nat → Nat → List (Nat × Nat) → Bool
  | [], b, x, r => k (putB b x r)
  | (v, c) :: l, b, x, r => lit v fun v => place D v fun b' s =>
      cond (Nat.beq b b') (keys k l b (Nat.xor x (Nat.shiftLeft (pack c) s)) r)
        (keys k l b' (Nat.shiftLeft (pack c) s) (putB b x r))

def opens (k : List (Nat × Nat) → Bool) : Lc Q → Bool
  | [] => k []
  | (v, c) :: l => lit v fun v => place D v fun b s => keys D k l b (Nat.shiftLeft (pack c) s) []

def rowFits (R g sh : Nat) (l : Lc Q) : Bool :=
  cond (Nat.beq (f16 (unionAt D R g) sh) 0) l.isEmpty (opens D (sweep D mul sh (hitsIn D R g)) l)

def plainT (n : Nat) (a b c : Lc Q) : Bool :=
  lit n fun n => lit (D.row.at n) fun x => lit (Nat.shiftRight x 5) fun R =>
    lit (Nat.mul 16 (Nat.land x 31)) fun r => cond (Nat.ble 256 r) false (cond (rowFits D mul R 0 r a)
      (cond (rowFits D mul R 4 r b) (rowFits D mul R 8 r c) false) false)

def linT (n : Nat) (a : Lc Q) : Bool :=
  lit n fun n => lit (D.lin.at n) fun x => lit (Nat.shiftRight x 5) fun R =>
    lit (Nat.add 12 (Nat.land (Nat.shiftRight x 4) 1)) fun g => lit (Nat.mul 16 (Nat.land x 15)) fun r =>
      rowFits D mul R g r a

def grpGo (R : Nat) : Nat → Nat → List (Lc Q × Lc Q) → Lc Q → Bool
  | 0, _, l, _ => l.isEmpty
  | k + 1, r, l, c => cond (rowFits D mul R 1 r (l.headD ([], [])).1)
      (cond (rowFits D mul R 5 r (l.headD ([], [])).2)
        (cond (rowFits D mul R 9 r c) (lit (Nat.add r 16) fun r => grpGo R k r l.tail []) false)
        false) false

def grpT (n : Nat) (ab : List (Lc Q × Lc Q)) (c : Lc Q) : Bool :=
  lit n fun n => lit (D.group.at n) fun R => grpGo D mul R 16 0 ab c

def unitT (u : Nat) : Bool :=
  lit u fun u => cond (Nat.ble D.unit.size u) false (lit (Nat.shiftRight (unitB D u) D.ly.lu) fun b =>
    cond (Nat.ble D.ly.nn b) (Nat.blt b D.ly.nb) false)

def andT (n : Nat) : Bool :=
  lit n fun n => cond (Nat.ble D.and.size n) false
    (lit (Nat.shiftRight (Nat.shiftRight (andAt D n) 3) D.ly.lu) fun b =>
      cond (Nat.ble D.ly.nb b) (Nat.blt b (Nat.add D.ly.nb D.ly.na)) false)

def Dat.chk : Chk := ⟨plainT D mul, grpT D mul, linT D mul, unitT D, andT D⟩

def TT.ranged : TT → Nat → Nat → Bool
  | .e, _, _ => true
  | .n w x y, s, b => lit (Nat.shiftLeft b s) fun lo => lit (Nat.shiftLeft (Nat.succ b) s) fun hi =>
      lit (Nat.pred s) fun s' => lit (Nat.mul 2 b) fun b' =>
      Nat.ble 3 s && (termsOf w []).all (fun t => Nat.ble lo t.r0 &&
        Nat.blt (Nat.add t.r0 (Nat.mul t.sr (Nat.pred t.len))) hi) &&
      x.ranged s' b' && y.ranged s' (Nat.succ b')

def Dat.ok : Bool :=
  D.terms.ranged D.ly.mi 0 && D.deep + 3 = D.ly.mi && valAt D 0 = 1 &&
  D.wire.mask < 2 ^ D.ly.mu && 64 * (D.unit.mask + 1) ≤ 2 ^ D.ly.mu &&
  64 * (D.and.mask / 8 + 1) ≤ 2 ^ D.ly.mu && D.row.mask < 2 ^ (D.ly.mi + 5) &&
  D.group.mask < 2 ^ D.ly.mi && D.lin.mask < 2 ^ (D.ly.mi + 5) &&
  D.unit.size ≤ 2 ^ 54 && D.and.size ≤ 2 ^ 58 && D.ly.sl ≤ 60 &&
  D.stn = 2 ^ D.ly.sl && D.st0 = 2 ^ D.ly.mu - D.ly.cut - 2 ^ D.ly.sl && D.st0 + D.stn ≤ 2 ^ D.ly.mu

def Plc.array (p : Plc) : Array Nat := Array.ofFn (n := p.size) fun i => p.at i

def Dat.cert : Cert :=
  ⟨D.wire.array, D.unit.array, D.and.array, D.row.array, D.group.array, D.lin.array⟩

structure Full where
  (r0 sr c0 sc len coef rb : Nat)
  ents : List (Nat × Nat)
deriving DecidableEq

def fullOf (L : Terms) : List Full :=
  (L.terms.filter fun t => t.ty = 0).map fun t => ⟨t.r0, t.sr, t.c0, t.sc, t.len,
    pack (L.value valQ t.coef), (L.template t).1,
    (L.template t).2.map fun e => (e.1, pack (L.value valQ e.2))⟩

def TT.all : TT → List Tm
  | .e => []
  | .n w x y => termsOf w [] ++ (x.all ++ y.all)

def rowList : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | k + 1, n => (n &&& 63, (n >>> 6) &&& 16383) :: rowList k (n >>> 20)

def rowEnts (id : Nat) : List (Nat × Nat) :=
  if id = 0 then [] else rowList (D.rows.get id &&& 255) (D.rows.get id >>> 8)

def entsOf (w : Nat) : List (Nat × Nat) :=
  (List.range 4).flatMap fun j => (List.range 32).flatMap fun r =>
    (rowEnts D (f16 w (16 * (64 * j + r)))).map fun e => (4096 * j + 64 * r + e.1, valAt D e.2)

def Dat.full : List Full :=
  D.terms.all.map fun t =>
    ⟨t.r0, t.sr, t.c0, t.sc, t.len, valAt D t.coef, 5, entsOf D (tplAt D t.tpl)⟩

def Full.key (f : Full) : List Nat :=
  [f.r0, f.sr, f.c0, f.sc, f.len, f.coef, f.rb] ++ f.ents.flatMap fun e => [e.1, e.2]

def sorted (l : List Full) : List Full :=
  ((l.map fun f => (f.key, f)).mergeSort fun a b => a.1 ≤ b.1).map Prod.snd

def Dat.agrees (L : Terms) : Bool :=
  L.stack = (D.ly.MU, D.ly.M, D.ly.lty) && L.dims[0]? = some (D.ly.mu, D.ly.mi + 5, 5) &&
    sorted (fullOf L) = sorted D.full

end Aggregate.Iop.Fidelity.Kernel
