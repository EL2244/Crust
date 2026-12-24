import RowVerifier.LimbArithmetic
import WordProgramProof.WordPrograms
/-! R, the verifier of G rows on BLAKE3 with one shared appendix. V g j i = word i of part j of row g (g = G: the joint nonces). -/
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf TowerProofs.SlotPrograms
/-- Cantor basis; generators of the tower; z / (1 + z) -/
def can : List K := [0x1, 0x19c9369f278adc02, 0xa181e7d66f5ff794, 0x5db84357ce785d08, 0xb973d466f5c9d0ca, 0x521ac889831a075e, 0x33ce8beddc8a656, 0xb5846c4e07b91010, 0x4087b8cbb37a32ec, 0xd0d3888c0ae17c, 0xafd5ac70237f2222, 0xe3f5af99cc3aaaf8, 0x5a1db3b16a0b58b8, 0x9947c54fe7ee248, 0xe8eaf0e0068f544, 0xa2a113500b4b4f5a, 0xe96f9805d6ce0bb0, 0x53496f8b5c9edd4c, 0xad325cb6f4ac2a9e, 0x4a8dcf8bd7ede826, 0xa3e9c552b6434210, 0x5fa92ad9c9bc7ed0, 0xa389f910cd7734de, 0xe916f3dfca4609d8, 0xf89578714bd28f96, 0x564dda59237a3352, 0xad33bc6cc75aed38, 0x57a3104fcd0e5f34, 0xb0f502e4cd60039a, 0xeb42e79f91f49f8c, 0x54e5bf3774b3f850, 0xb66864e6ec14b4d2, 0xed57ce778f0d6244]
def tw (j : Nat) : KK := if j < 6 then (can.getD (2 ^ j) 0, 0) else (0, 1)
def tau6 : KK := (0x1, 0x8e38e38e38e38e35)
def fi : Array KK := (Array.range (7 * 64)).map fun n => frK ((128 - n % 64) % 128) (tw (n / 64))
def om (a : Nat) : K := (List.range 16).foldl (fun r i => if a.testBit i then r ^^^ can.getD i 0 else r) 0
def p2 (i : Nat) : K := .twoPow 64 i
def TG (k n i : Nat) : Tm := C (.ofNat 64 ((0xe0b10000 + 256 * k + n) * 2 ^ 32 + i))
def hc (t : Tm) (k v : List Tm) (hi := false) : List Tm := outs (if hi then 8 else 4) (ap (.call 64 27 hi) (t :: k ++ R 8 (w v)))
/-- state, number of the next call -/
abbrev St := List Tm × Nat
/-- one message in blocks; the last call holds the nonce -/
def absorb (k : Nat) (c : Tm) (hi : Bool) : List (List Tm) → St → St
  | [b], s => (hc (X [c, TG k s.2 0]) (s.1.take 4) b hi, s.2 + 1)
  | b :: l, s => absorb k c hi l (hc (TG k s.2 0) (s.1.take 4) b, s.2 + 1)
  | [], s => s
def plainStep (k : Nat) (v : List Tm) (s : St) : St := absorb k Z false (cut 8 v.length v) s
/-- words, nonce, ground bits -/
abbrev Msg := List Tm × Tm × Nat
def run (k : Nat) (s : St) (l : List Msg) : List St := (l.scanl (fun s m => absorb k m.2.1 true (cut 8 m.1.length m.1) s) s).tail
def ground (l : List Msg) (o : List St) : List Tm := (l.zip o).flatMap fun x => [AND x.1.2.1 0xffffffff00000000, AND (w x.2.1 7) (.ofNat 64 ((2 ^ x.1.2.2 - 1) * 2 ^ 32))]
def more (s : St) (i : Nat) : List Tm := hc (TG 4 (s.2 - 1) i) (s.1.take 4) [] true
def sqn (s : St) (n : Nat) : List E := (es ((List.range ((n + 3) / 4)).flatMap (more s))).take n
def coin (s : St) : E := (w s.1 4, w s.1 5)
structure Par where
  P : TowerProofs.SlotPrograms.Prog
  s : Sh
  G : Nat
  (DK JK : List K)
variable (ch : Tm → Bool) (c : Par) (V : Nat → Nat → Nat → Tm)
abbrev Rd := List E × E
def Par.K1 := c.s.K0 + c.s.r
/-- (elements, ground bits) of the row's messages and of the appendix -/
def Par.fr : List (Nat × Nat) := let x := c.s.x; (c.K1, x + 3) :: .replicate 23 (2, x + 1) ++ .replicate 7 (1, x) ++ .replicate c.s.LR (2, x + 1) ++ [(3, x + 2), (c.s.K0, c.s.gq)]
def Par.ax : List (Nat × Nat) := let x := c.s.x; .replicate 5 (2, x + 1) ++ (2, x + 2) :: (2, x) :: .replicate 6 (1, x) ++ .replicate (5 + c.s.LR) (2, x + 1) ++ [(2, x + 2)]
def hd (g : Nat) : St := plainStep 1 (R 8 (V g 0)) (c.DK.map C, 0)
def capS (g : Nat) : St := (R 4 (V g 1), 1 + (c.s.t + 1) / 2)
def msgs (g : Nat) : List Msg := c.fr.zipIdx.map fun x => (R (2 * x.1.1) (V g (2 + x.2)), V g (2 + x.2) (2 * x.1.1), x.1.2)
def amsg (g j : Nat) : List Tm := R (2 * (c.ax.getD j (0, 0)).1) (V g (100 + j))
def jmsgs : List Msg := c.ax.zipIdx.map fun x => ((List.range c.G).flatMap (amsg c V · x.2), V c.G 0 x.2, x.1.2)
def sl (l : List α) (a n : Nat) := (l.drop a).take n
def r2 (r : List E) : List E := r.zipWith (fun a b => ad [a, b]) (sqStep r)
def plain (q : List Rd) (T : E) : E := (q.zip (r2 (q.map (·.2)))).foldl (fun T x => dot ch [(x.1.2, T), (x.2, g x.1.1 1)] (g x.1.1 0)) T
/-- weights of the pads of plain rounds, and the product of the coins, times s -/
def pc (r : List E) (s : E) : List E × E := (r.zip (r2 r)).foldr (fun x a => (a.2 :: mu ch a.2 x.2 :: a.1, mu ch a.2 x.1)) ([], s)
def kern (gA gB : Array E) (k l : Nat) : E × K :=
  let z := (c.P.kinds.getD k []).map fun (q : Pc) =>
    let p := (l + q.r) % 64; let o := (p + 63) % 64
    if q.m0.testBit p then ((if q.m1.testBit p then (if q.f.testBit 0 then [gA.getD p E0] else []) ++ (if q.f.testBit 1 then [gB.getD p E0] else []) else []),
      (if q.m1.testBit p ∧ q.f.testBit 2 then p2 p else 0) ^^^ if q.f.testBit 3 ∧ q.m2.testBit o then p2 o else 0) else ([], 0)
  (ad (z.flatMap (·.1)), xor (z.map (·.2)))
def HI : K := 0xffffffff00000000
def pu (gA gB : Array E) (pq : E) (u : List Tm) (r : List (Nat × Nat)) : E := ad (r.filterMap fun t => if t.1 < c.P.NW then none else if t.1 < c.P.NW + 4 then
    let q := (c.P.kinds.getD t.2 []).headD default; some (mu ch (S (if q.f / 8 ≤ q.r then p2 (q.r - q.f / 8) else 0x800000000000000d) (AND (w u (t.1 - c.P.NW)) (if q.f / 8 < q.r then ~~~HI else HI)), Z) pq)
  else let q := ((List.range 64).filter (c.P.cst.getD (t.1 - c.P.NW - 4) 0).testBit).map (kern c gA gB t.2); some (ad (cm (xor (q.map (·.2)), 0) pq :: q.map (·.1))))
def kap (gA gB : Array E) (pq : E) (er : List E) (k : Nat) : E := let q := er.zip (R 64 (kern c gA gB k)); dot ch (q.map (fun x => (x.1, x.2.1)) ++ [(pq, ad (q.map fun x => cm (x.2.2, 0) x.1))])
def sw (q : List Rd) (T : E) : E := let m := q.map (g ·.1 0); let L := lvls (m.zip [1, 2, 4, 8, 16, 32, 0]) 32; dot ch (q.zipIdx.map fun x => (x.1.2, fr L x.2 (2 ^ x.2))) (ad (T :: m))
def zE (e : E) : List Tm := [e.1, e.2]
/-- hints a_i with a_i^(2^n_i) = e_i -/
def roots (e : List (E × Nat)) (h : List E) : Array (List (E × Nat)) × List Tm := let L := lvls ((e.zip h).map fun x => (if x.1.2 = 0 then x.1.1 else x.2, x.1.2)) 32
  (L, e.zipIdx.flatMap fun x => if x.1.2 = 0 then [] else zE (ad [fr L x.2 x.1.2, x.1.1]))
def PP (p xi : List E) : List E := let L := lvls (p.map (·, 63)) 63; R 128 fun k => g (red ch 5 (R 6 fun j => ad [g xi j, fr L j (128 - k), E1])) 0
def vv (xr : List E) (j k : Nat) : E := ad [cm (fi.getD (64 * j + k) (0, 0)) (g xr j), E1]
def psi (pp xr U xi tv : List E) (L : Array (List (E × Nat))) : E := let M := lvls ((g tv 6 :: U).map (·, 63)) 63
  let F := (R 128 fun k => let q := red ch U.length (g pp k :: R U.length (fun j => ad [g xi (6 + j), fr M (1 + j) (128 - k), E1]) ++ [if k < 64 then vv xr 6 k else mu ch (ad [vv xr 6 (k - 64), g xr 6]) (fr M 0 (192 - k))]); (g q 0, g q 1)).toArray
  g ([5, 4, 3, 2, 1, 0].foldl (fun F j => R (2 ^ j) fun k => dot ch [(g F k, vv xr j k), (g F (k + 2 ^ j), mu ch (ad [vv xr j k, g xr j]) (fr L j (2 ^ j - 1 - k)))]) (R 64 fun k => dot ch [F.getD k (E0, E0), F.getD (k + 64) (E0, E0)])) 0
def muT (ka el eh xi : List E) (r6 : E) : E := let e := eq6 ch (xi.take 6) c.s.m; let e := ((e.zip (tn ch [r6] e)).flatMap fun x => [ad [x.1, x.2], x.2]).toArray; let h := eq ch (xi.drop 6); let n := 2 * c.s.m
  let z := c.P.rows.zipIdx.flatMap fun x => (x.1.filter (·.1 < c.P.NW)).map fun t => (x.2 / 64, t.1 / n, t.2, x.2 % 64, e.getD (t.1 % n) E0)
  dot ch ((by_ z).map fun a => (g eh a.1, dot ch ((by_ a.2).map fun b => (g h b.1, dot ch ((by_ b.2).map fun k => (g ka k.1, dot (fun t => ch (.cons (g ka k.1).1 t)) ((by_ k.2).map fun x => (g el x.1, ad x.2))))))))
def ip8 (h l Y : List E) (n : Nat) : List (E × E) := R n fun a => (g h a, dot ch (l.zip (sl Y (8 * a) 8)))
def posB (ps : List Tm) (j : Nat) : List Tm := let k : K := .ofNat 64 ((2 ^ c.s.d - 1) * 0x1000100010001); let o := j / 8 * 2
  R c.s.d fun i => .out (16 * (j % 4) + 8 * (j / 4 % 2) + i) (ap .bits [X [AND (w ps o) k, S 256 (AND (w ps (o + 1)) k)]])
def ix (b : List Tm) (j l : Nat) : Tm := X (TG (if l = 0 then 2 else 3) l (j * 2 ^ (c.s.d - l)) :: R (c.s.d - l) fun i => S (p2 i) (w b (l + i)))
def col (g j : Nat) : List Tm := R (2 * c.s.w + 6) (V g (200 + j))
def top (g : Nat) (b : List Tm) (j : Nat) : List Tm := let cl := col c V g j
  (List.range c.s.d).foldl (fun k l => outs 4 (ap (.node 27) (ix c b j (l + 1) :: (hd c V g).1 ++ w b l :: k ++ R 4 fun i => V g (300 + j) (4 * l + i)))) (hc (X [ix c b j 0, C (p2 32)]) (hc (ix c b j 0) (R 4 (V g 0)) (cl.take 8)) (cl.drop 8))
def colT (Yg rw : List E) (zc : List (List E)) (mm : E) (b : List Tm) (j : Nat) (cl : List E) : E :=
  let xf := R 7 fun q => (X (C (om (j * 2 ^ c.s.d / 2 ^ q)) :: R (c.s.d - q) fun i => S (can.getD i 0) (w b (q + i))), Z); let xl := te ch (xf.take 3) 8; let xh := te ch (xf.drop 3) ((c.K1 + 7) / 8)
  dot ch (ip8 ch xh xl Yg xh.length ++ R (c.s.w + 2) (fun i => (dot ch ((xl.zip zc).map fun x => (x.1, g x.2 i)) (g rw i), g cl i)) ++ [(mm, g cl (c.s.w + 2))])
/-- the arithmetic of one row: q its rounds, a the appendix, h1, h2 hints; gives the tests and the weights of the data rows -/
def arith (u : List Tm) (ta : List E) (q a : List Rd) (h1 h2 pp : List E) : List Tm × List E := let lr := c.s.LR; let m := c.s.m; let co := fun i n => (sl q i n).map (·.2)
  let rh := co 1 9; let s := co 10 6; let r := co 17 7; let sg := co 24 7; let U := co 31 lr; let ab := q.getD 16 ([], E0); let n := q.getD (31 + lr) ([], E0); let Y := (q.getD (32 + lr) ([], E0)).1.drop (c.s.t + 1)
  let y1 := ((ta.set 6 (C tau6.1, C tau6.2)).zip (rh.zip (sqStep rh))).flatMap fun x => [ad [x.1, x.2.1], ad [x.1, x.2.2]]
  let t2 := g (sqStep [ab.2]) 0; let ya := ad [g ab.1 1, ab.2]; let T := dot ch [(g ab.1 0, ya), (t2, g ab.1 1)] (plain ch (sl q 10 6) (dot ch (y1.zip ((sl q 1 9).flatMap (·.1)))))
  let l := eq ch (s.take 3); let h := eq ch (s.drop 3); let pq := mu ch (g l 7) (g h 7); let gA := ((tn ch h (tn ch [ab.2] l)).zipIdx.map fun x => cm (p2 x.2, 0) x.1).toArray; let gB := (tn ch h (tn ch [t2] l)).toArray
  let el := eq6 ch (rh.take 6); let eh := eq ch (rh.drop 6); let T := dot ch (eh.zip ((cut 64 8 c.P.rows).map fun z => dot ch (el.zip (z.map (pu ch c gA gB pq u))))) T
  let T := plain ch (sl q 31 lr) (sw ch (sl q 24 7) (plain ch (sl q 17 7) T)); let b2 := g (sqStep [n.2]) 0; let T := dot ch [(n.2, g n.1 1), (b2, dot ch [(n.2, g n.1 2)] T)] (g n.1 0)
  let w3 := pc ch r E1; let w2 := pc ch s w3.2; let w1 := pc ch U E1; let rw := tn ch [n.2] (eq ch U) c.s.w
  let y := w1.1.map (0, ·) ++ y1.map (1, ·) ++ (w2.1 ++ w3.1).map (0, ·) ++ [ya, ad [g ab.1 0, t2], E1].map (2, ·) ++ (List.replicate 7 E1 ++ sg).map (0, ·)
  let T := dot ch ((by_ ((y.zipIdx 1).map fun x => let j := c.s.NS - 1 - x.2; (3 * (if x.2 < 1 + 2 * lr then 0 else if x.2 < m then 1 else 2 + j / m) + x.1.1, x.1.2, g Y (j % m)))).map
    fun x => (mu ch (g (E1 :: w1.2 :: rw) (x.1 / 3)) (g [E1, w2.2, w3.2] (x.1 % 3)), dot ch x.2)) T
  let p := (a.take 6).map (·.2); let xi := (a.drop 13).map (·.2); let b := (sl a 6 7).reverse; let a6 := (b.getD 6 ([], E0)).1; let bm := b.map (·.1.getLastD E0); let n6 := [1, 2, 4, 8, 16, 32]
  let z1 := dot ch [(dot ch (ip8 ch (eq ch (p.drop 3)) (eq ch (p.take 3)) Y ((m + 7) / 8)), mu ch n.2 (g a6 0))] (plain ch (a.take 6) T)
  let f := roots (bm.zip n6 ++ sg.zip n6) h1; let T := dot ch (b.zipIdx.map fun x => (x.1.2, if x.2 < 6 then fr f.1 x.2 0 else cj (g a6 1) 64)) (ad (g a6 0 :: bm))
  let tv := b.zipIdx.map fun x => mu ch x.1.2 (if x.2 < 6 then fr f.1 (6 + x.2) 0 else cj (g sg 6) 64); let f2 := roots (tv.zip [0, 1, 3, 7, 15, 31]) (E0 :: h2)
  let ka := R c.P.kinds.length (kap ch c gA gB pq (eq6 ch (r.take 6)))
  (zE z1 ++ f.2 ++ f2.2 ++ zE (dot ch [(psi ch pp (R 7 fun j => ad [g r ((j + 3) % 7), E1]) U xi tv f2.1, muT ch c ka el eh xi (g r 6))] (plain ch (a.drop 13) T)), rw ++ [b2, E1])
def row (J : List St) (pp : List E) (n : Nat) (o : List St) : List Tm := let m := msgs c V n; let q : List Rd := (m.zip o).map fun x => (es x.1.1, coin x.2)
  let y := arith ch c (R 4 fun i => V n 0 (4 + i)) (sqn (o.headD default) 9) q (J.zipIdx.map fun x => (es (amsg c V n x.2), coin x.1)) (es (R 24 (V n 98))) (es (R 10 (V n 99))) pp
  let mm := let z := (J.getLastD default).1; (w z 0, w z 1); let Yg := R c.K1 fun i => dot ch [(mm, g (q.headD default).1 i)] (g (q.getLastD default).1 i); let sd := sqn (capS c V n) (2 * c.s.r + 2)
  let zc := R (c.s.r + 1) fun e => (List.range (c.s.w + 1)).scanl (fun z _ => mu ch (g sd (2 * e + 1)) z) (mu ch mm (g sd (2 * e))); let b := R c.s.t (posB c (more (o.getLastD default) 0))
  ground m o ++ y.1 ++ b.zipIdx.flatMap (fun x => zE (colT ch c Yg y.2 zc mm x.1 x.2 (es (col c V n x.2)))) ++ (capS c V n).1.zipWith (fun a b => X [a, b]) (plainStep 1 (b.zipIdx.flatMap fun x => top c V n x.1 x.2) (hd c V n)).1
def fronts : List (List St) := R c.G fun n => run 1 (capS c V n) (msgs c V n)
def joint (o : List (List St)) : List St := run 9 (plainStep 9 (o.flatMap fun x => (x.getLastD default).1.take 4 ++ [Z, Z, Z, Z]) (c.JK.map C, 0)) (jmsgs c V)
/-- a public word enters by its halves only -/
def pubP (r : Nat) : Pc := ⟨8, r, 0xffffffff00000000, 0x7fffffff7fffffff, 0xffffffffffffffff⟩
def Par.pubOk (t : Nat × Nat) : Bool := t.1 < c.P.NW ∨ c.P.NW + 4 ≤ t.1 ∨ c.P.kinds.getD t.2 [] = [pubP 32] ∨ c.P.kinds.getD t.2 [] = [pubP 0]
/-- what the values need of program and shape -/
def Par.okV : Bool := c.P.rows.all (·.all c.pubOk) && (c.P.NP = 4 ∧ 1 + 2 * c.s.LR ≤ c.s.m ∧ c.s.m ≤ 64 ∧ 62 + 2 * c.s.LR ≤ c.s.NS ∧ c.s.w ≤ 2 ^ c.s.LR)
/-- The text. Ports: (label, u) of each row -/
def stm : Stm := let o := fronts c V; let J := joint c V o; let k := J.map coin; let pp := PP ch (k.take 6) (k.drop 13)
  ⟨ground (jmsgs c V) J ++ o.zipIdx.flatMap (fun x => row ch c V J pp x.2 x.1), [], (List.range c.G).flatMap fun n => R 8 (V n 0)⟩
end CompiledCircuits.BlakeRowVerifier
