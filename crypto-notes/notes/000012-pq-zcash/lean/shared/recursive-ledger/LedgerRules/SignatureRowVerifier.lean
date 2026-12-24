import LedgerRules.GateAlgebra
import CellSpec.CellRelation
/-! The signature row: the verifier of AP (t = 24 queries), a proof that key = keyed BLAKE3(secret, 60 fixed bytes), bound to a message.
Variables: 0-3 key, 4-7 message, then cap, round messages with nonces, opened columns and siblings. -/
namespace CompiledCircuits.SignatureRow
open TowerField Leaf
/-! Constants. E = K[z]/(z^2 + z + W), F = K[y]/(y^3 + y + 1). -/
def W : K := .twoPow 64 61
def sq (n : Nat) (a : K) : K := n.repeat (fun a => kmul a a) a
def zs : Array (K × K) := ((List.range 127).scanl (fun a _ => (sq 1 a.1 ^^^ kmul (sq 1 a.2) W, sq 1 a.2)) (0, 1)).toArray  -- z^(2^k)
def inv5 : K := (List.range' 1 63).foldl (fun r i => kmul r (sq i 5)) 1
def bk (k i : Nat) : K := sq ((64 - k) % 64) (kmul inv5 (.twoPow 64 i))
def red (piv : List (K × K)) (x : K × K) : K × K := piv.foldl (fun x p => if x.1 ^^^ p.1 < x.1 then (x.1 ^^^ p.1, x.2 ^^^ p.2) else x) x
/-- Cantor basis: c 0 = 1, c (i+1) is the root of x^2 + x = c i with bit 0 clear -/
def cantor : Array K := let piv := (List.range' 1 63).foldl (fun p i => let x : K := .twoPow 64 i; (red p (sq 1 x ^^^ x, x) :: p).mergeSort (·.1 ≥ ·.1)) []
  ((List.range 10).scanl (fun c _ => (red piv (c, 0)).2) 1).toArray
def omega (x : Nat) : K := (List.range 11).foldl (fun r i => if x.testBit i then r ^^^ cantor[i]! else r) 0
/-- the proved call: G number i = 4 h + g of half round h, its state positions, owners, message bits, and the terms of its four additions -/
def pos (h g k : Nat) : Nat := 4 * k + (g + if h % 2 = 1 then 0 else k) % 4
def slot (i t : Nat) : Nat := if t = 0 then i else let p := pos (i / 4) (i % 4) (t - 1); 4 * (i / 4 - 1) + (List.range 4).findIdx (pos (i / 4 - 1) · (p / 4) = p)
def mw (i j : Nat) : K := let s := ((i / 4 - 1) / 2).repeat (fun s => BlakeCompression.wordOrder.map (s[·]!)) (List.range 16)
  if Nat.testBit 0x4B35 s[2 * (i % 4) + (if i / 4 % 2 = 1 then 0 else 8) + j]! then .twoPow 64 30 else 0
def PR : List (Nat × Nat) := [(0, 0), (2, 8), (3, 0), (1, 0), (3, 7), (2, 0), (0, 16), (1, 12)]  -- word, rotation
def ST : List (List Nat) := [[0, 1], [2], [3, 4], [5]]
def adds : List (List (List (Nat × Nat))) := let s := fun t k => ST[k]!.map (t, ·); let a := s 4 3 ++ [(0, 6)]; let c := s 2 1 ++ [(0, 7)]
  [[a, s 1 0, s 2 1], [c, s 3 2, [(0, 0)]], [s 0 0, a, [(0, 3)]], [s 0 2, c, [(0, 5)]]]
def lane (q : Nat) : K × K := let x : K := .twoPow 64 (32 * (q % 2)); if q % 4 < 2 then (x, 0) else (0, x)
/-! Arithmetic on terms. -/
structure E where (a b : Tm)
structure F where (a b c : Tm)
def sc (c : K) : Tm → Tm
  | .app (.cst a) .nil => cs (kmul a c)
  | x => if c = 0 then cs 0 else if c = 1 then x else ap (.sc c) [x]
instance : OfNat E n := ⟨cs (.ofNat 64 n), cs 0⟩
instance : Inhabited E := ⟨0⟩
instance : Add E := ⟨fun x y => ⟨x2 x.a y.a, x2 x.b y.b⟩⟩
instance : Add F := ⟨fun x y => ⟨x2 x.a y.a, x2 x.b y.b, x2 x.c y.c⟩⟩
def pack (l : List Tm) : F := ⟨l.getD 0 (cs 0), l.getD 1 (cs 0), l.getD 2 (cs 0)⟩
instance : Inhabited F := ⟨pack []⟩
def E.k (x : E) (c : K) : E := ⟨sc c x.a, sc c x.b⟩
def E.z (x : E) : E := ⟨sc W x.b, x2 x.a x.b⟩
def E.c (x : E) (c : K × K) : E := x.k c.1 + x.z.k c.2
def E.l (x : E) := [x.a, x.b]
def F.l (x : F) := [x.a, x.b, x.c]
def F.y (x : F) : F := ⟨x.c, x2 x.a x.c, x.b⟩
def R (n : Nat) (f : Nat → α) : List α := (List.range n).map f
def cut (n : Nat) (l : List α) : List (List α) := R ((l.length + n - 1) / n) fun i => (l.drop (n * i)).take n
def sum (l : List E) : E := ⟨ap .xor (l.map (·.a)), ap .xor (l.map (·.b))⟩
def es (l : List Tm) : List E := (cut 2 l).map fun x => ⟨x[0]!, x[1]!⟩
/-- c + sum of products, in F and in E; eight (or four) products a row -/
def fdot (p : List (F × F)) (c : F) : F := (cut 8 p).foldl (fun c g => pack (R 3 (.out · (ap .fdot (g.flatMap (fun x => x.1.l ++ x.2.l) ++ c.l))))) c
def dot (p : List (E × E)) (c : E := 0) : E := (cut 8 p).foldl (fun c g => if 4 < g.length then let o := fdot (g.map fun x => (pack x.1.l, pack x.2.l)) default; c + ⟨x2 o.a (sc W o.c), x2 o.b o.c⟩
  else ⟨ap .dot (g.flatMap (fun x => [x.1.a, x.2.a, x.1.b, x.2.z.a]) ++ [c.a]), ap .dot (g.flatMap (fun x => [x.1.a, x.2.b, x.1.b, x.2.z.b]) ++ [c.b])⟩) c
instance : Mul E := ⟨fun x y => dot [(x, y)]⟩
instance : Mul F := ⟨fun x y => fdot [(x, y)] default⟩
/-- squares of words, three a row; Frobenius^n of elements -/
def sqs (w : List Tm) : List Tm := (cut 3 w).flatMap fun g => let o := pack g * pack g; [o.a, x2 o.b o.c, o.b].take g.length
def E.cj (x : E) (n : Nat) : E := ⟨x2 x.a (sc zs[n % 128]!.1 x.b), sc zs[n % 128]!.2 x.b⟩
def frob (n : Nat) (x : List E) : List E := (es (n.repeat sqs (x.flatMap E.l))).map (·.cj n)
/-- eq(r, .); the last product of a small table follows from the sum 1 -/
def eqs (r : List E) : List E := r.tail.foldl (fun t x => let p := t.dropLast.map (· * x); let p := p ++ [if t.length ≤ 4 then p.foldl (· + ·) x else t.getLast! * x]
  t.zipWith (· + ·) p ++ p) [r[0]! + 1, r[0]!]
/-- weights of the round messages at the points r, and the product s r_0 r_1 .. -/
def pads (r : List E) (s : Option E) : List E × E := let z := r.foldr (fun x (e, s) => let n := (s.map (· * x)).getD x; (s.getD 1 :: dot [(n, x)] n :: e, some n)) ([], s); (z.1, z.2.getD 1)
def andc (x : Tm) (m : K) : Tm := .out 2 (alu x (cs m) (cs 0))
/-! Transcript. -/
structure St where (st : List Tm := []) (n : Nat := 0) (v : Nat := 0) (z : Array (String × Tm) := #[])
abbrev M := StateM St
def rd (n : Nat) : M (List Tm) := modifyGet fun s => (R n fun i => ap (.var (s.v + i)) [], { s with v := s.v + n })
def zero (name : String) (l : List Tm) : M Unit := modify fun s => { s with z := s.z ++ l.map (name, ·) }
def bits (name : String) (x : Tm) (lo hi : Nat) : M (List Tm) := do let b := R 64 (.out · (ap .bits [x])); zero name (b.take lo ++ b.drop hi); pure ((b.take hi).drop lo)
variable (set : Nat)
/-- set: the number of queries, which names the parameter set; kind 0 column, 1 tree level, 2 transcript step, 3 squeeze -/
def key (kind n : Nat) : List Tm := (Cell.kd ⟨"test", 0, 0, 0, 0, fun _ => 0⟩ s!"ap.{set}.{kind}.{n}").l.map cs
/-- output block t of keyed BLAKE3 on at most 128 words -/
def kh (k w : List Tm) (t : Tm := cs 0) : List Tm := let n := (w.length - 1) / 8
  (cut 8 w).zipIdx.foldl (fun k (m, i) => (outs (ap (.call (8 * m.length) (16 + (if i = 0 then 1 else 0) + if i = n then 10 else 0) false) ((if i = n then t else cs 0) :: k ++ m))).l) k
def absorb (w : List Tm) (t : Tm) : M Unit := do
  let a := 128 - (← get).st.length; let c := w.take a :: cut 124 (w.drop a)
  for (m, i) in c.zipIdx 1 do modify fun s => { s with st := kh (key set 2 s.n) (s.st ++ m) (if i = c.length then t else cs 0), n := s.n + 1 }
def more : M (List Tm) := do let s ← get; pure (s.st ++ kh (key set 3 (s.n - 1)) s.st)
/-- n words and a 32-bit nonce; g ground bits; the challenge -/
def msg (n g : Nat) : M (List Tm × E) := do
  let w ← rd n; let t := (← rd 1)[0]!; zero "nonce" [andc t 0xffffffff00000000]; absorb set w t; let s := (← get).st
  if 0 < g then zero "grind" [andc s[3]! (.ofNat 64 (2 ^ g - 1))]
  pure (w, ⟨s[0]!, s[1]!⟩)
def rounds (k n g : Nat) : M (List E × List E) := do let l ← (List.range k).mapM fun _ => msg set (2 * n) g; pure (l.flatMap (es ·.1), l.map (·.2))
def verify : M Unit := do
  let t := 24; let kp := t + 19; let io ← rd 8; let cap ← rd (8 * t); absorb set (cap ++ io) (cs 0); let ga ← more set
  let (rm, τ) ← msg set (7 * kp) 10; let (m1, ρ) ← rounds set 6 2 5; let (m2, s) ← rounds set 7 2 5; let (ab, θ) ← rounds set 1 2 7; let (m3, r) ← rounds set 7 2 5
  let (mb, σ) ← rounds set 6 1 4; let (hr, u) ← rounds set 4 2 5; let (e2, la) ← rounds set 1 2 5; let (y, v) ← rounds set 1 (kp + 8) 0; let q ← more set
  let θ := θ[0]!; let la := la[0]!; let ya := R 8 (y[4 * ·]!); let y := (cut 4 (y.take 32)).flatMap (·.tail) ++ y.drop 32
  -- weights of the padded messages, and the last claim
  let (er, pr) := pads r none; let (e1, ps) := pads s pr; let τ := (List.range 5).scanl (fun x _ => (frob 1 [x])[0]!) τ; let tp := 1 :: (List.range 5).scanl (fun x _ => x * θ) θ
  let e := (R 6 fun b => [(τ[b]! + ρ[b]!) * ps, (τ[b]! + (frob 1 ρ)[b]!) * ps]).flatten ++ e1 ++ er ++ .replicate 6 1 ++ σ ++ [(ab[1]! + θ) * pr, (ab[0]! + tp[2]!) * pr, pr]
  let er := eqs ρ; let sl := eqs (s.take 5); let sh := eqs (s.drop 5); let el := eqs (r.take 5); let ew := eqs (r.drop 5); let eu := eqs u; let sp := sl[31]! * sh[3]!
  let iv := RowChecker.unflat BlakeCompression.IV; let k4 := dot ([(tp[2]!, ab[1]!), (sum (R 56 fun i => er[4 + i]!.c (mw (4 + i) 0, mw (4 + i) 1)), sp)] ++ (tp.drop 5).zip (es io)) (tp[3]!.c (iv[0]!, iv[1]!) + tp[4]!.c (0, 0x1b0000003c))
  let mq := (((List.range 6).scanl (fun w b => frob (2 ^ (b - 1)) w.tail) (0 :: mb)).tail).map (·[0]!)
  let tt := dot (e.zip (m1 ++ m2 ++ m3) ++ [(ab[0]!, e[52]!), (k4, pr)] ++ σ.zip mq) (sum mb); let (bw, pu) := pads u none
  let ui := dot (bw.zip hr ++ ya.zip (y.drop (t + 1)) ++ R 5 (fun j => (dot (R 11 fun i => (eu[i]!, e[5 * i + j]!)), y[t + 9 + 2 * j]! + y[t + 10 + 2 * j]!.z)) ++ [(tt, pu), (la, e2[1]!)])
  zero "last" (dot [(ui, la)] (dot (bw.zip (y.drop (t + 9))) + e2[0]!)).l
  -- weight of each trace row
  let p2 := BitVec.twoPow 64; let rot := fun ro l => el[(l + 32 - ro) % 32]!; let pa := PR.map fun (w, ro) => dot (R 31 fun l => (sl[l]!.k (p2 l), rot ro l)) * ew[w]!
  let pb := PR.map fun (w, ro) => dot (R 31 fun l => (sl[l]!, rot ro l)) * ew[w]!
  let pc := PR.map fun (w, ro) => sum (R 32 fun l => (rot ro l).k ((if l < 31 then p2 l else 0) ^^^ p2 ((l + 31) % 32))) * ew[w]!
  let gt := R 5 fun ty => let odd := fun (j : Nat) (ks : List Nat) => (List.range 8).filter fun p => (ks.flatMap (adds[j]![·]!)).count (ty, p) % 2 = 1
    dot ((sum (R 4 fun j => (odd j [0, 1, 2]).map (pc[·]!.c (lane j))).flatten, sp) :: (R 4 fun j => [(odd j [0, 2], pa, (sh[j]! * θ).c (lane j)), (odd j [0, 1], pb, sh[j]! * tp[2]!)]).flatten.filterMap
      fun (l, a, b) => if l.isEmpty then none else some (sum (l.map (a[·]!)), b))
  let un := ST.map fun k => dot (k.map fun p => (sum (R 32 fun l => (rot PR[p]!.2 l).k (p2 l)), ew[PR[p]!.1]!)); let gl := [(3, 2), (4, 3), (5, 0), (6, 1), (5, 2), (6, 3)].map fun (a, b) => tp[a]! * un[b]!
  let om := R 60 fun i => dot ((List.range' 20 280).filterMap fun n => if slot (n / 5) (n % 5) = i then some (er[n / 5]!, gt[n % 5]!) else none)
    (if i < 4 then sum (R 2 fun k => gl[k]!.c (lane (pos 0 i (2 + k)))) else if 56 ≤ i then sum (R 4 fun k => gl[2 + k]!.c (lane (pos 14 (i - 56) k))) else 0)
  -- ring switch: 64 conjugates, folded
  let chn := ((List.range 63).scanl (fun w _ => sqs w) ((u ++ v).flatMap E.l)).map es; let fac := fun k b => let n := 124 + max b 4 - k; chn[n % 64]![min b 4]!.cj n
  let hf := R 64 fun k => let f := fun b => fac k b + r[b]! + 1; ((R 6 f).foldl (· * ·) (sum (R 60 fun i => om[i]!.k (bk k i))), f 6)
  let od := frob 1 (R 32 fun k => dot [hf[2 * k + 1]!]); let a := R 32 fun k => dot [hf[2 * k]!, (σ[0]!, od[k]!)]
  let a := [1, 2, 3, 4].foldl (fun a b => let c := cut 2 a; c.zipWith (fun x o => dot [(σ[b]!, o)] x[0]!) (frob (2 ^ b) (c.map (·[1]!)))) a
  let w := [4, 5].foldl (fun w b => (cut 2 w).map fun x => dot [(fac 0 b, x[0]! + x[1]!)] x[0]!) ya
  zero "tree" (dot [(σ[5]!, (frob 32 a.tail)[0]!), (fac 0 6, w[0]! + w[1]!)] (a[0]! + w[0]!)).l
  -- queries: position bits, one random combination of all column tests, paths
  let qb := (← bits "grind" q[3]! 8 64) ++ (← bits "" q[2]! 0 64) ++ (← bits "range" (andc q[7]! (.ofNat 64 (2 ^ 24 - 1))) 0 24)
  let μ := pack (q.drop 4); let μ := [μ, μ * μ, μ * (μ * μ)]; let gp := R 2 fun e => let g := pack (ga.drop (3 * e)); (List.range 5).scanl (fun x _ => x * g) (g * μ[e]!)
  let rf := (cut 3 rm).map pack; let mm := R kp fun i => fdot (μ.zip [rf[i]!, rf[kp + i]!, pack [rm[6 * kp + i]!]]) (pack y[i]!.l)
  let g3 := (List.range 18).scanl (fun x _ => x * pack [ga[6]!]) μ[2]!
  let wt := R 18 (fun l => pack (eu ++ [la, la.z])[l]!.l + g3[l + 1]! + (l % 3).repeat F.y (gp[0]![l / 3]! + gp[1]![l / 3]!)) ++ μ
  for (b, j) in (cut 6 qb).zipIdx do
    let col ← rd 25; let sib ← rd 20; let lin := fun c (f : Nat → K) i => ap .xor (cs c :: (b.drop i).zipIdx.map fun x => sc (f x.2) x.1)
    let top := (List.range 5).foldl (fun c l => (outs (ap (.node 27) (cs 0 :: key set 1 l ++ b[l]! :: c ++ (sib.drop (4 * l)).take 4))).l) (kh (key set 0 0) (col ++ [lin (.ofNat 64 (64 * j)) p2 0]))
    zero "path" (R 4 fun i => x2 top[i]! (mux b[5]! cap[8 * j + 4 + i]! cap[8 * j + i]!))
    let ten := fun lo n => ((List.range' lo 3).foldl (fun x i => let s := lin (omega (j <<< (6 - i))) (cantor[·]!) i; (x ++ s :: x.map fun a => ap .dot [a, s]).take n) []).map (pack [·])
    let inn := (cut 8 mm).map fun g => fdot ((ten 0 7).zip g.tail) g[0]!
    zero "col" (fdot ((ten 3 5).zip inn.tail ++ wt.zip ((col.take 18).map (pack [·]) ++ (cut 3 (col.drop 18)).map pack)) inn[0]!).l
def named : List (String × Tm) := ((verify set).run {}).2.z.toList
/-- The row -/
def stm : Stm := ⟨(named 24).map (·.2), [], R 8 fun i => ap (.var i) []⟩
end CompiledCircuits.SignatureRow
