import RecursiveVerifier.ProductWeightTable
/-! The decider and the value v2 on the files, fast: repeated rows are summed once (eq is a tensor), and words are read as machine words. Equal to RecursiveVerifier.ProductDecider.decider and v2n on files that pass cOkF. -/
namespace RecursiveGate
open LedgerRules.BackendDecider CompiledCircuits TowerField RecursiveVerifier.ProductDecider
@[inline] def mk1 (b : U) : U := 0 - (b &&& 1)
@[inline] def xb (a : U) : U := (a <<< 1) ^^^ ((0x1b : U) &&& mk1 (a >>> 63))
/-- (r, s, t) + (a, b, c) (x + y Y + z Y^2), one bit of x, y, z a step -/
def go9 : Nat → U → U → U → U → U → U → U → U → U → F
  | 0, _, _, _, _, _, _, r, s, t => ⟨r, s, t⟩
  | n + 1, a, b, c, x, y, z, r, s, t => let i := mk1 x; let j := mk1 y; let l := mk1 z
    go9 n (xb a) (xb b) (xb c) (x >>> 1) (y >>> 1) (z >>> 1) (r ^^^ (a &&& i) ^^^ (c &&& j) ^^^ (b &&& l)) (s ^^^ (b &&& i) ^^^ ((a ^^^ c) &&& j) ^^^ ((b ^^^ c) &&& l)) (t ^^^ (c &&& i) ^^^ (b &&& j) ^^^ ((a ^^^ c) &&& l))
def fm (u v : F) : F := go9 64 u.a u.b u.c v.a v.b v.c 0 0 0
def eqF (r : Fs) : Fs := r.foldl (fun t y => let p := t.map (fm · y); (t.zipWith (· + ·) p) ++ p) #[1]
@[inline] def b8 (b : ByteArray) (o : Nat) : U := (b.get! o).toUInt64
/-- word i of the file -/
def wu (b : ByteArray) (i : Nat) : U := if i < b.size / 8 then let o := 8 * i
  b8 b o + 256 * (b8 b (o + 1) + 256 * (b8 b (o + 2) + 256 * (b8 b (o + 3) + 256 * (b8 b (o + 4) + 256 * (b8 b (o + 5) + 256 * (b8 b (o + 6) + 256 * b8 b (o + 7))))))) else 0
@[inline] def wn (b : ByteArray) (i : Nat) : Nat := (wu b i).toNat
/-- eb_j ew_w, from the table G where it has the entry -/
def tab (eb ew : Fs) (n : Nat) : Fs := (Array.range (46 * n)).map fun y => fm eb[y / 46]! ew[166 + y % 46]!
@[inline] def look (G eb ew : Fs) (j w : Nat) : F := if 166 ≤ w ∧ w < 212 ∧ 46 * j + (w - 166) < G.size then G[46 * j + (w - 166)]! else fm eb[j]! ew[w]!
variable (b : ByteArray)
/-- n entries from word p: coefficient times f (column) -/
@[specialize] def ents (f : Nat → F) : Nat → Nat → U → U → U → F
  | 0, _, r, s, t => ⟨r, s, t⟩
  | n + 1, p, r, s, t => let v := f (wn b p); let x := wu b (p + 1); let y := wu b (p + 2); let z := wu b (p + 3)
    if x = 1 ∧ y = 0 ∧ z = 0 then ents f n (p + 4) (r ^^^ v.a) (s ^^^ v.b) (t ^^^ v.c) else if x = 0 ∧ y = 1 ∧ z = 0 then ents f n (p + 4) (r ^^^ v.c) (s ^^^ (v.a ^^^ v.c)) (t ^^^ v.b)
    else if x = 0 ∧ y = 0 ∧ z = 1 then ents f n (p + 4) (r ^^^ v.b) (s ^^^ (v.b ^^^ v.c)) (t ^^^ (v.a ^^^ v.c)) else let u := fm v ⟨x, y, z⟩; ents f n (p + 4) (r ^^^ u.a) (s ^^^ u.b) (t ^^^ u.c)
/-- first entry and number of entries of row r of the matrix at o -/
@[inline] def fst (o r : Nat) : Nat := if r = 0 then 0 else wn b (o + 1 + r)
@[inline] def cnt (o r : Nat) : Nat := min (wn b (o + 2 + r) - fst b o r) b.size
/-- sum over the rows of e (row) times the row at f -/
@[specialize] def msum (e f : Nat → F) (o : Nat) : F := let n := wn b o
  n.fold (fun r _ s => let m := cnt b o r; if m = 0 then s else s + fm (e r) (ents b f m (o + 2 + n + 4 * fst b o r) 0 0 0)) 0
/-- sums of 2^j neighbours -/
def marg (t : Fs) (j : Nat) : Fs := if j = 0 then t else (Array.range (t.size / 2 ^ j)).map fun r => sum (2 ^ j) fun c => t[c + 2 ^ j * r]!
def kb : Nat := min (wd b 4) 13
/-- one file at the point (pr; pb, ew); er, eb = eq pr, eq pb; G = tab eb ew -/
def valF (es : Nat → F) (pr pb er eb ew G : Fs) : F := let O := offs b; let j := kb b; let k := 2 ^ j; let tb := wd b 5
  let x := eqF (pr.extract 0 j); let y := eqF (pb.extract 0 j); let u := sum k fun c => fm x[c]! y[c]!
  let rh := marg er j; let eh := marg eb j; let eu := ew.map (fm · u); let H := tab eh eu (if j = 0 then 0 else min (wd b 2 / k) eh.size)
  sum 32 fun q => if es q = 0 then 0 else let n := wn b O[q]! * k
    fm (es q) (msum b (rh[·]!) (fun c => if c / 256 < tb then look G eb ew (c / 256) (c % 256) else look H eh eu (c / 256 / k) (c % 256)) O[q]! + msum b (er[n + ·]!) (fun c => look G eb ew (c / 256) (c % 256)) O[32 + q]!)
/-- blocks worth a table (speed only) -/
def flat : Nat := if wd b 2 ≤ 16384 then wd b 2 else min (wd b 5) 16384
def v2F (cf t Q : Fs) : F := let pb := Q.extract 8; let eb := eqF pb; let ew := eqF (Q.extract 0 8); let pr := t.extract 6
  valF b (cf[·]!) pr pb (eqF pr) eb ew (tab eb ew (min (flat b) eb.size))
/-- every column of the matrix at o -/
@[specialize] def allE (p : Nat → Bool) (o : Nat) : Bool := let n := wn b o; n.all fun r _ => let a := o + 2 + n + 4 * fst b o r; (cnt b o r).all fun i _ => p (wn b (a + 4 * i) / 256)
/-- rows and columns in range, no column in the zone, copies start at multiples of 2^kb -/
def cOkF (zb nb : Nat) : Bool := let O := offs b; let k := 2 ^ kb b; let tb := wd b 5; let N := 2 ^ nb
  wd b 1 = zb && kb b ≤ nb && (List.range 32).all fun q => nrow b O q ≤ 2 ^ (nb + 2) &&
    allE b (fun x => zb ≤ x && x < N && (x < tb || (x % k = 0 && x + k ≤ N))) O[q]! && allE b (fun x => zb ≤ x && x < N) O[32 + q]!
variable (k : ByteArray) (C : Nat → ByteArray)
/-- the table of the registry at a point: g row bits, c block bits, 8 word bits, 5 + ib selector bits -/
def valA (g c ib : Nat) (A : Fs) : F := let pr := A.extract 0 g; let pb := A.extract g (g + c); let e := par eqF #[pr, pb]; let er := e[0]!; let eb := e[1]!
  let ew := eqF (A.extract (g + c) (g + c + 8)); let es := eqF (A.extract (g + c + 8) (g + c + 8 + (5 + ib))); let G := tab eb ew (min ((2 ^ ib).fold (fun i _ m => max m (flat (C i))) 0) eb.size)
  let v := par (fun i => if i = 0 then valK k er eb ew es else valF (C i) (fun q => es[q + 32 * i]!) pr pb er eb ew G) (Array.range (2 ^ ib))
  v[0]! + sum (2 ^ ib - 1) fun i => v[i + 1]!
/-- the accumulator A (point, value) is true -/
def decF (g c ib : Nat) (A : Fs) : Bool := A.size = g + c + 8 + (5 + ib) + 1 && A[g + c + 8 + (5 + ib)]! = valA k C g c ib A
end RecursiveGate
