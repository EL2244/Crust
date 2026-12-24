import CircuitAlgebra.InstructionSet
/-! The leaf relation and the verifier, over the BLAKE3 compression. -/
namespace Leaf
open TowerField
@[ext] structure D (α : Type) where (a b c d : α) deriving DecidableEq, Inhabited
abbrev Dg := D K
def D.l {α} (x : D α) : List α := [x.a, x.b, x.c, x.d]
def D.rev {α} (x : D α) : D α := ⟨x.d, x.c, x.b, x.a⟩
/-- 32 bytes as a little-endian integer -/
def D.nat (x : Dg) : Nat := (x.d ++ x.c ++ x.b ++ x.a).toNat
def Z : Dg := ⟨0, 0, 0, 0⟩
def ofL (o : List K) : Dg := ⟨o.getD 0 0, o.getD 1 0, o.getD 2 0, o.getD 3 0⟩
abbrev n64 (n : Nat) : K := BitVec.ofNat 64 n
/-! ## Hashes -/
@[irreducible] def cmp (t : K) (len fl : Nat) (k : Dg) (m : List K) : Dg :=
  ofL (RowChecker.unflat (BlakeCompression.compress (RowChecker.flat k.l) (RowChecker.flat ((List.range 8).map (m.getD · 0))) t (.ofNat 32 len) (.ofNat 32 fl)))
def h (t : K) (k : Dg) (m : List K) : Dg := cmp t 64 27 k m
/-- BLAKE3 keyed hash on at most 16 words -/
def keyed (k : Dg) (m : List K) : Dg := if m.length ≤ 8 then cmp 0 (8 * m.length) 27 k m else cmp 0 (8 * (m.length - 8)) 26 (cmp 0 64 17 k m) (m.drop 8)
def wordsOf (b : List Nat) : List K := (List.range 8).map fun i => n64 ((List.range 8).map fun j => b.getD (8 * i + j) 0 <<< (8 * j)).sum
/-- BLAKE3 key derivation from the domain string (a fixed prefix, then dom) on empty input -/
@[irreducible] def kdom (dom : String) : Dg := let b := ("pq shielded test" ++ dom).toList.map Char.toNat
  cmp 0 0 75 (cmp 0 b.length 43 (ofL (RowChecker.unflat BlakeCompression.IV)) (wordsOf b)) []
def H (dom : String) (m : List K) : Dg := keyed (kdom dom) m
def PRF (k : Dg) (a b : K) : Dg := keyed k [a, b]
def app (dom idx : Nat) : K := n64 (11 <<< 54 + dom <<< 44 + idx)
def chainTo (dom : String) (tag : Nat) (m : List K) : Nat → Dg
  | 0 => kdom dom
  | i+1 => h (app tag ((if i + 1 = (m.length + 7) / 8 then 1 <<< 43 else 0) + i)) (chainTo dom tag m i) (m.drop (8 * i))
def chain (dom : String) (tag : Nat) (m : List K) : Dg := chainTo dom tag m ((m.length + 7) / 8)
def lo32 (x : K) : K := x &&& 0xffffffff
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumN f n + f n
/-- ternary path: the three children at each level -/
abbrev Path := Nat → Dg × Dg × Dg
def node (dom : Nat) (leaf : Dg) (p : Path) : Nat → Dg
  | 0 => leaf
  | l+1 => h (app dom (l + 1)) (p l).1 ((p l).2.1.l ++ (p l).2.2.l)
def Climbs (dom n : Nat) (leaf : Dg) (p : Path) : Prop := ∀ l < n, node dom leaf p l = (p l).1 ∨ node dom leaf p l = (p l).2.1 ∨ node dom leaf p l = (p l).2.2
def Member (dom n : Nat) (leaf : Dg) (p : Path) (root : Dg) : Prop := Climbs dom n leaf p ∧ node dom leaf p n = root

/-! ## Vf -/
structure Row (α : Type) where
  (x0 x1 x2 : α)
  (p q : D α)
deriving Inhabited
def Row.slot (r : Row K) (s : Nat) : K × K := if s.testBit 1 then (if s.testBit 0 then (r.q.c, r.q.d) else (r.q.a, r.q.b)) else (if s.testBit 0 then (r.p.c, r.p.d) else (r.p.a, r.p.b))
def lb (y : Dg) : K × K := (y.a, y.b)
def fld (a lo n : Nat) : Nat := a >>> lo % 2 ^ n
def ZB : List K := [0x6a09e667f3bcc908,0xbb67ae8584caa73b,0x3c6ef372fe94f82b,0xa54ff53a5f1d36f1,0x510e527fade682d1,0x9b05688c2b3e6c1f,0x1f83d9abfb41bd6b,0x5be0cd19137e2179]
def ht (k : Nat) : Nat := if k = 0 then 10 else 5
def bb (j : Nat) : Nat := if j ≤ 1 then 1 else if j = 2 then 2 else 4
@[irreducible] def setId : K := lo32 (h (n64 (12 <<< 54 + 1)) (h (n64 (12 <<< 54)) (ofL ZB) (wordsOf ("pq-ladder".toList.map Char.toNat ++ List.replicate 7 0 ++
  [47, 176, 2, 4, 75, 8, 11, 13] ++ List.replicate 8 0 ++ (List.range 11).map ht ++ List.replicate 5 0 ++ (List.range' 1 13).map bb))) ZB).a
def rowH (ak : Dg) (t : K) (a : Nat) (r : Row K) : Dg :=
  h (8 <<< 54 ^^^ t ^^^ n64 (fld a 32 32)) ⟨r.x0, r.x1, r.x2 &&& 255 ^^^ (n64 (fld a 0 32) <<< 8 ^^^ (ak.d &&& 0xffffff) <<< 40), ak.c⟩ (r.p.l ++ r.q.l)
/-- bottom walk on the digest Dn -/
def digit (Dn j : Nat) : Nat := fld Dn (68 + 2 * (j - 1)) 2
def wpart (Dn j e : Nat) : K := if e < j then n64 (digit Dn (j - e)) <<< (38 + 2 * e) else 0
def botH (ak : Dg) (Dn j : Nat) (r : Row K) : Dg := rowH ak (n64 (1 <<< 53 + j <<< 46) ^^^ (wpart Dn j 0 ^^^ wpart Dn j 1 ^^^ wpart Dn j 2 ^^^ wpart Dn j 3)) (fld Dn 8 60) r
/-- digit i of ladder layer j, read from Y: widths 2; 2,2; 3x4; 4x40 from bit 2 -/
def wid (j : Nat) : Nat := if j = 0 then 0 else if j ≤ 2 then 2 else if j = 3 then 3 else 4
def off (j : Nat) : Nat := if j ≤ 1 then 2 else if j = 2 then 4 else if j = 3 then 8 else 20 + 16 * (j - 4)
def dig (Y j i : Nat) : Nat := fld Y (off j + i * wid j) (wid j)
def poly (c : D K) (x : K) : K := c.a ^^^ kmul x (c.b ^^^ kmul x (c.c ^^^ kmul x c.d))
def DegLt (c : D K) (n : Nat) : Prop := (n ≤ 1 → c.b = 0) ∧ (n ≤ 2 → c.c = 0 ∧ c.d = 0)
/-- y = f(z) for every (hence, at distinct points, the) f of degree < n with f(x i) = v i -/
def Interp (n : Nat) (x v : Nat → K) (z y : K) : Prop := ∀ c, DegLt c n → (∀ i < n, poly c (x i) = v i) → poly c z = y
def ladH (ak : Dg) (k a Y j i : Nat) (r : Row K) : Dg := rowH ak (n64 (k <<< 49 + j <<< 44) ^^^ n64 (dig Y j i) <<< 40) a r
def Distinct (Y j : Nat) : Prop := ∀ i < bb j, ∀ i' < i, dig Y j i ≠ dig Y j i'
/-- the label y of a node with digit e = 4p + s is slot s of f(16 + p), f through the opened blocks R of layer j -/
def Coded (Y j : Nat) (R : Nat → Row K) (e : Nat) (y : Dg) : Prop :=
  Interp (bb j) (fun i => n64 (dig Y j i)) (fun i => ((R i).slot e).1) (n64 (fld e 2 2) ^^^ 16) y.a ∧
  Interp (bb j) (fun i => n64 (dig Y j i)) (fun i => ((R i).slot e).2) (n64 (fld e 2 2) ^^^ 16) y.b
structure Seg where
  sel : Nat → Row K
  lad : Nat → Nat → Row K
def nsel (k : Nat) : Nat := (ht k + 1) / 2
def slo (k j : Nat) : Nat := 2 * (nsel k - 1 - j)
def shi (k j : Nat) : Nat := min (slo k j + 2) (ht k)
/-- output of selector row j; j = nsel k is the ladder root -/
def selH (ak : Dg) (k a Y : Nat) (s : Seg) (j : Nat) : Dg :=
  if j < nsel k then rowH ak (n64 (k <<< 49 + (256 + j) <<< 40)) (a >>> shi k j <<< shi k j) (s.sel j) else ladH ak k a Y 0 0 (s.lad 0 0)
def SegOk (ak : Dg) (k a Y : Nat) (s : Seg) : Prop := fld Y 0 2 = 0 ∧ (∀ j ≤ 13, Distinct Y j) ∧
  (∀ j < 13, ∀ i < bb (j + 1), Coded Y j (s.lad j) (dig Y (j + 1) i) (ladH ak k a Y (j + 1) i (s.lad (j + 1) i))) ∧
  ∀ j < nsel k, lb (selH ak k a Y s (j + 1)) = (s.sel j).slot (fld a (slo k j) (shi k j - slo k j))
structure Sig where
  r : Dg
  bot : Nat → Row K
  seg : Nat → Seg
def atk (Dn k : Nat) : Nat := fld Dn 8 60 >>> (5 * (10 - k))
def head (ak : Dg) (Dn : Nat) (s : Sig) (k : Nat) : Dg := if k = 11 then botH ak Dn 0 (s.bot 0) else selH ak k (atk Dn k) 0 (s.seg k) 0
def Vf (ty : K) (ak m : Dg) (s : Sig) : Prop := let Dn := (h (9 <<< 54) s.r (ak.l ++ m.l)).nat
  ak.d ^^^ ak.d &&& 0xffffff = setId <<< 32 ^^^ ty <<< 24 ∧ fld Dn 0 8 = 0 ∧
  (∀ j < 75, lb (botH ak Dn (j + 1) (s.bot (j + 1))) = (s.bot j).slot (digit Dn (j + 1))) ∧
  (∀ k < 11, SegOk ak k (atk Dn k) (head ak Dn s (k + 1)).nat (s.seg k)) ∧ lb (head ak Dn s 0) = lb ak

/-! ## Statement -/
structure Entry (α : Type) where
  id : D α
  (l01 l23 : α)
  bridge : D α
deriving Inhabited
def Entry.l {α} (x : Entry α) : List α := x.id.l ++ [x.l01, x.l23] ++ x.bridge.l
structure Stmt (α : Type) where
  (cls σ ω fl i eexp F0 pub : α)
  (forest dir nid w0 sighash : D α)
  (h e f id0 id1 : α)
  (lkIn lkOut ptIn ptOut : D α)
  ent : Nat → Entry α
  out : Nat → D α
def Stmt.l {α} (x : Stmt α) (σ ω : Nat) : List α := [x.cls, x.σ, x.ω, x.fl, x.i, x.eexp, x.F0, x.pub] ++ x.forest.l ++ x.dir.l ++ x.nid.l ++ x.w0.l ++ x.sighash.l ++
  [x.h, x.e, x.f, x.id0, x.id1] ++ x.lkIn.l ++ x.lkOut.l ++ x.ptIn.l ++ x.ptOut.l ++ (List.range σ).flatMap (fun l => (x.ent l).l) ++ (List.range ω).flatMap fun j => (x.out j).l
/-- flags: link in, link out, port in, port out, bridged -/
def Stmt.flag (x : Stmt K) (n : Nat) : Prop := x.fl.getLsbD n = true
structure Par where (σ ω dinc ddir dtile id : Nat)

/-! ## RuleA -/
structure Auth where
  (frm untl untl' : K)
  (ak1 ak2 sub : Dg)
  path : Nat → Dg × Dg
  chain : Bool
  (s1 s2 : Sig)
def pn (l : Nat) : String := ["pn0", "pn1", "pn2"].getD l ""
def Auth.node (u : Auth) : Nat → Dg
  | 0 => H "pl" ([1, u.frm, u.untl] ++ u.ak1.l ++ u.ak2.l)
  | l+1 => H (pn l) ((u.path l).1.l ++ (u.path l).2.l)
def RuleA (x : Stmt K) (pol : Dg) (lo hi : K) (u : Auth) : Prop := let msg := H "msg" (x.sighash.l ++ [lo, hi])
  (∀ l < 3, u.node l = (u.path l).1 ∨ u.node l = (u.path l).2) ∧ u.node 3 = pol ∧ u.frm ≤ x.e ∧ x.eexp < u.untl ∧
  if u.chain then u.ak1 = u.ak2 ∧ Vf 2 u.ak1 (H "cert" (u.sub.l ++ pol.l ++ [u.untl'])) u.s1 ∧ x.eexp < u.untl' ∧ Vf 1 u.sub msg u.s2
  else Vf 1 u.ak1 msg u.s1 ∧ Vf 1 u.ak2 msg u.s2

/-! ## Rules on slots -/
structure Note where
  (a v : K)
  (rcm pk sp : Dg)
def Note.cm (n : Note) : Dg := H "cm" ([1, n.a, n.v] ++ n.rcm.l ++ n.pk.l ++ n.sp.l)
/-- mode, amt, s0; r = (t|index, eexp, hdr); bh -/
def lamOf (x : Dg) (mode amt s0 : K) (r bh : Dg) : Dg := H "leaf" (x.l ++ [mode, amt, s0] ++ r.l ++ bh.l)
structure Look where
  (used gap : Bool)
  (k0 k1 k2 : Dg)
  path : Path
structure Slot where
  (real spend coord tree prev : Bool)
  (nk pol : Dg)
  n : Note
  (mode amt s0 : K)
  (r bh : Dg)
  /-- PRF words of the incoming and the outgoing checkpoint -/
  (ti ci to co : K)
  ks0 : K
  (kr kbh : Dg)
  (inc dir : Path)
  /-- root; [PRF word, start, end, era id word or 0] -/
  rcd : Nat → Dg × Dg
  (era0 era1 : K)
  look : Nat → Look
namespace Slot
variable (s : Slot)
def ckpt : Prop := s.real = true ∧ s.spend = false
def lam := lamOf s.n.cm s.mode s.amt s.s0 s.r s.bh
def mk' := H "mk" (s.nk.l ++ s.n.rcm.l ++ s.lam.l)
def ckIn := PRF s.mk' s.ti s.ci
def ckOut := PRF s.mk' s.to s.co
def pin : Dg := if s.spend then s.lam else Z
/-- counted value in coordinate q -/
def val (q : Bool) : Nat := if s.spend ∧ s.coord = q then (if s.mode = 1 then s.amt.toNat else s.n.v.toNat - s.amt.toNat) else 0
end Slot
def zAt (c : K) (rcd : Nat → Dg × Dg) (look : Nat → Look) : Nat → K
  | 0 => c
  | n+1 => if (look n).used then (rcd n).2.c else zAt c rcd look n
def Slot.z (s : Slot) := zAt (if s.tree ∨ s.prev then lo32 s.ci else s.s0) s.rcd s.look
def cover (rcd : Nat → Dg × Dg) : Nat → Dg
  | 0 => H "empty" []
  | n+1 => h (app 43 n) (cover rcd n) ((rcd n).1.l ++ (rcd n).2.l)
def key (mk r : Dg) : Dg := let o := PRF mk r.a 0; let p := PRF mk r.d 0
  if r.d = 0 then o else ⟨p.a, p.b, p.c, lo32 p.d ^^^ lo32 o.a <<< 32⟩
def LookOk (dtile : Nat) (mk : Dg) (e0 e1 z : K) (r : Dg × Dg) (k : Look) : Prop := r.2.b ≤ z ∧ (r.2.d = 0 ∨ r.2.d = e0 ∨ r.2.d = e1) ∧
  (if k.gap then k.k1.nat < (key mk r.2).nat ∧ (key mk r.2).nat < k.k2.nat else k.k0.nat < (key mk r.2).nat ∧ (key mk r.2).nat < k.k1.nat) ∧
  Member 41 dtile (h (app 41 0) k.k0.rev (k.k1.rev.l ++ k.k2.rev.l)) k.path r.1
def Pub (x : Stmt K) (mk : Dg) (t : Entry K) : Prop := let lab := fun v => lo32 (PRF mk v 0).a
  t.id = PRF mk x.id0 0 ∧ t.l01 = lab x.nid.a ^^^ lab x.nid.b <<< 32 ∧ t.l23 = lab x.nid.c ^^^ lab x.nid.d <<< 32 ∧ (x.flag 4 → t.bridge = PRF mk x.id1 0)
def S1 (s : Slot) : Prop := s.n.pk = H "pk" (s.nk.l ++ s.pol.l) ∧ s.n.v.toNat < 2 ^ 51 ∧ s.amt.toNat < 2 ^ 51 ∧
  (s.mode = 0 ∧ (s.spend → s.amt ≤ s.n.v) ∨ s.mode = 1 ∧ s.n.a = 0 ∧ s.n.v = 0)
/-- p is slot l - 1 -/
def S2 (P : Par) (x : Stmt K) (l : Nat) (p s : Slot) : Prop := s.ti &&& 255 = 3 ∧ s.to &&& 255 = 3 ∧
  if s.prev then ¬ s.tree ∧ if l = 0 then x.flag 2 ∧ s.ckIn = x.ptIn else p.ckpt ∧ s.mk' = p.mk' ∧ lo32 s.ci = lo32 p.co
  else Member 42 P.dinc (if s.tree then lamOf s.ckIn 0 0 s.ks0 s.kr s.kbh else s.lam) s.inc x.forest
def S3 (P : Par) (x : Stmt K) (s : Slot) : Prop := (s.z 0).toNat < 2 ^ 32 ∧ s.era0 &&& 255 = 1 ∧ s.era1 &&& 255 = 1 ∧
  ∀ n < 7, (s.look n).used → Member 44 P.ddir (cover s.rcd 7) s.dir x.dir ∧ LookOk P.dtile s.mk' s.era0 s.era1 (s.z n) (s.rcd n) (s.look n)
def S4 (x : Stmt K) (th pol : Dg) (astar : K) (l : Nat) (s : Slot) : Prop :=
  if s.spend then s.real ∧ x.f ≤ s.z 7 ∧ Pub x s.mk' (x.ent l) ∧ s.pol = pol ∧ s.n.a = (if s.coord then astar else 0)
  else (s.real → lo32 s.co ≤ s.z 7) ∧ Pub x (PRF th (n64 (4 + l <<< 8)) 0) (x.ent l)
def RuleS (P : Par) (x : Stmt K) (th pol : Dg) (astar : K) (l : Nat) (p s : Slot) : Prop := (s.real → S1 s ∧ S2 P x l p s ∧ S3 P x s) ∧ S4 x th pol astar l s

/-! ## The remaining rules and the relation -/
structure Out where
  n : Note
  (isCk coord : Bool)
def Out.val (o : Out) (q : Bool) : Nat := if o.isCk = false ∧ o.coord = q then o.n.v.toNat else 0
def RuleO (P : Par) (x : Stmt K) (pol : Dg) (astar : K) (j : Nat) (s : Slot) (o : Out) : Prop :=
  if o.isCk then 0 < j ∧ j < P.σ ∧ s.ckpt ∧ x.out j = s.ckOut
  else x.out j = o.n.cm ∧ o.n.v.toNat < 2 ^ 51 ∧ (o.n.sp = Z ∨ o.n.sp = pol) ∧ o.n.a = (if o.coord then astar else 0) ∧ (j = 0 → o.coord = false)
structure Link where
  salt : Dg
  u : Bool → K
def LinkOk (on : Prop) (lk : Dg) (astar : K) (t : Link) : Prop := (∀ q, (t.u q).toNat < 2 ^ 63) ∧
  (on → lk = H "lk" (t.salt.l ++ [astar, t.u false, t.u true])) ∧ (¬ on → ∀ q, (t.u q).toNat = 2 ^ 62)
def TT (k : Nat) : Nat := [2, 3, 4, 6, 8, 12, 16, 24, 32].getD k 0
/-- w_0 from w_j -/
def down : Nat → Dg → Dg
  | 0, w => w
  | j+1, w => down j (H "lad" (n64 j :: w.l))
structure Wit where
  (θ pol : Dg)
  (astar lo hi : K)
  k : Nat
  slot : Nat → Slot
  out : Nat → Out
  (lin lout : Link)
  auth : Auth
  (td0 td1 : Dg)
/-- k is hashed in unary -/
def Wit.E (u : Wit) (P : Par) : Dg := chain "E" 45 ([0, n64 P.σ, n64 P.ω, 255 <<< u.k &&& 255, u.lo, u.hi, n64 (sumN (fun l => (u.slot l).spend.toNat <<< l) P.σ)] ++
  u.θ.l ++ u.pol.l ++ (List.range P.σ).flatMap fun l => (u.slot l).pin.l)
structure Rel (P : Par) (x : Stmt K) (u : Wit) : Prop where
  shape : x.cls = 0 ∧ x.σ = n64 P.σ ∧ x.ω = n64 P.ω ∧ x.fl.toNat < 32
  S : ∀ l < P.σ, RuleS P x (H "th" (u.θ.l ++ x.w0.l)) u.pol u.astar l (u.slot (l - 1)) (u.slot l)
  O : ∀ j < P.ω, RuleO P x u.pol u.astar j (u.slot j) (u.out j)
  port : x.flag 3 → (u.slot (P.σ - 1)).ckpt ∧ x.ptOut = (u.slot (P.σ - 1)).ckOut
  L : u.k ≤ 8 ∧ x.w0 = down u.k (u.E P) ∧ u.lo ≤ x.i ∧ x.i ≤ u.hi ∧ u.hi.toNat < 2 ^ 10 ∧ x.eexp.toNat < 2 ^ 32
  /-- the bound on F0 is a native check -/
  cap : x.F0.toNat < 2 ^ 58 → x.F0.toNat * TT u.k ≤ (u.out 0).n.v.toNat
  A : RuleA x u.pol u.lo u.hi u.auth
  links : LinkOk (x.flag 0) x.lkIn u.astar u.lin ∧ LinkOk (x.flag 1) x.lkOut u.astar u.lout
  /-- the bound on pub is a native check -/
  B : x.pub.toInt.natAbs < 2 ^ 62 → ∀ q, (sumN (fun l => (u.slot l).val q) P.σ : Int) + (u.lin.u q).toNat =
    sumN (fun j => (u.out j).val q) P.ω + (u.lout.u q).toNat + if q then 0 else x.pub.toInt
/-- y = the public words 1..7 of the proof -/
def Accept (P : Par) (y : Nat → K) (x : Stmt K) (u : Wit) : Prop := Rel P x u ∧
  ((⟨y 1, y 2, y 3, y 4⟩ : Dg) = chain "stmt" 48 (x.l P.σ P.ω) ∨ H "td" (u.td0.l ++ u.td1.l) = Z) ∧ y 5 = n64 P.id ∧ y 6 = 0 ∧ y 7 = 0
end Leaf
