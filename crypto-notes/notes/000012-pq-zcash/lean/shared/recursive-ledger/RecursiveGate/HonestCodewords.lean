import RecursiveVerifier.CappedNodeText
/-! The honest prover's codewords and leaves, a chunk of places at a time. -/
namespace RecursiveGate.HonestCodewords
open LedgerRules.BackendDecider hiding Sp
open RecursiveVerifier.NodeText (Sp omK)
@[inline] def tab {α} (n : Nat) (f : Nat → α) : Array α := Array.ofFn (n := n) fun i => f i
@[inline] def xsum (n : Nat) (f : Nat → U) : U := n.fold (fun i _ s => s ^^^ f i) 0
@[inline] def ad (a b r : U) : U := r ^^^ (a &&& (0 - b))
@[inline] def xf (a : U) : U := ad 27 (a >>> 63) (a <<< 1)
def goF : Nat → U → U → U → U
  | 0, _, _, r => r
  | n + 1, a, b, r => let a1 := xf a; let a2 := xf a1; let a3 := xf a2; let b1 := b >>> 1; let b2 := b1 >>> 1; let b3 := b2 >>> 1
    goF n (xf a3) (b3 >>> 1) (ad a3 (b3 &&& 1) (ad a2 (b2 &&& 1) (ad a1 (b1 &&& 1) (ad a (b &&& 1) r))))
/-- the product without branches -/
def kq (a b : U) : U := goF 16 a b 0
/-- butterflies y.. of one level -/
def bf (P A B : @& Ws) (b : Nat) : Nat → Nat → Ws → Ws
  | 0, _, r => r
  | n + 1, y, r => let v := B.getD y 0; let u := A.getD y 0 ^^^ kq (P.getD (2 * (b + y)) 0) v; bf P A B b n (y + 1) ((r.push u).push (u ^^^ v))
/-- values at the places c 2^m + y of the row with coefficients f[o + s i]; P = the points -/
def encC (P f : @& Ws) (c : Nat) : Nat → Nat → Nat → Ws
  | 0, o, _ => #[f.getD o 0]
  | m + 1, o, s => let n := 1 <<< m; bf P (encC P f c m o (2 * s)) (encC P f c m (o + s) (2 * s)) (c * n) n 0 (.emptyWithCapacity (2 * n))
/-- words of a run: mask key, row coins, l3, seeds, g -/
structure Hx where (e rr l3 sd g : Ws)
def e3 (m : Ws) (i : Nat) : F := ⟨m.getD (3 * i) 0, m.getD (3 * i + 1) 0, m.getD (3 * i + 2) 0⟩
def kpw (a : U) : Nat → U | 0 => 1 | n + 1 => kq (kpw a n) a
variable (s : Sp) (x : Hx)
def kk : Nat := 2 ^ s.mm * s.H
def m0 : Nat := s.mh + s.mm + s.kk
def np : Nat := s.t0 * 2 ^ s.d0 + s.t1 * 2 ^ s.d1 + 2 ^ m0 s + 2 ^ (s.mm + s.mq)
def pts : Ws := tab (np s) fun y => ⟨omK y⟩
/-- rows of tree 0 from the files: z = zone blocks and mask, w = the table, 208 words a block -/
def rd0 (w z : ByteArray) (a i : Nat) : U := let l := 2 ^ (8 - s.k0); let zb := if s.zk then 2 ^ s.k0 else 0
  if a < s.R then if i / l < zb then w64 z z.size (8 * (208 * (i / l) + a * l + i % l)) else w64 w w.size (8 * (208 * (i / l - zb) + a * l + i % l)) else w64 z z.size (8 * (208 * zb + 3 * i + (a - s.R)))
def rdS (b : ByteArray) (X i : Nat) : U := w64 b b.size (8 * (8 * X + i))
variable (P : Ws) (t sl : Nat → Nat → U) (F1 : Fs)
/-- the message of tree 1 -/
def fold1 : Fs := let c := eq (tab s.k0 (e3 x.rr)); let l := e3 x.l3 0
  tab (2 ^ s.kk * kk s) fun p => (sum s.R fun a => c[a]! * kf (t a p)) + if s.zk then l * ⟨t s.R p, t (s.R + 1) p, t (s.R + 2) p⟩ else 0
def t1 (j i : Nat) : U := let y := F1.getD (j / 3 + 2 ^ s.kk * i) 0; if j % 3 = 0 then y.a else if j % 3 = 1 then y.b else y.c
/-- the rows as tables, made once -/
def rows0 : Array Ws := tab (s.R + 3 * s.zk.toNat) fun a => tab (2 ^ s.kk * kk s) (t a)
def rows1 : Array Ws := tab (3 * 2 ^ s.kk) fun a => tab (kk s) (t1 s F1 a)
variable (T : Array Ws)
/-- leaf messages of chunk c from the rows T: salts, masked column, index word -/
def lf0 (c : Nat) : Array Ws := let W := s.R + 3 * s.zk.toNat; let r := tab W fun a => encC P (T.getD a #[]) c (m0 s) 0 1; let b := c * 2 ^ m0 s
  tab (2 ^ m0 s) fun y => let X := b + y; let S := tab s.ns (sl X)
    tab (s.ns + W + 1) fun j => if j < s.ns then S.getD j 0 else if j < s.ns + W then (r.getD (j - s.ns) #[]).getD y 0 ^^^ xsum s.ns fun i => kq (x.e.getD (j - s.ns + i) 0) (S.getD i 0) else X.toUInt64
def lf1 (c : Nat) : Array Ws := let W := 3 * 2 ^ s.kk; let m := s.mh + s.mm; let r := tab W fun a => encC P (T.getD a #[]) c m 0 1; let b := 2 ^ 40 + c * 2 ^ m
  tab (2 ^ m) fun y => tab (W + 1) fun j => if j < W then (r.getD j #[]).getD y 0 else (b + y).toUInt64
def bv (a : Ws) : List TowerField.K := a.toList.map (·.toBitVec)
def L0 (X : Nat) : List TowerField.K := bv ((lf0 s x P sl T (X / 2 ^ m0 s)).getD (X % 2 ^ m0 s) #[])
def L1 (X : Nat) : List TowerField.K := bv ((lf1 s P T (X / 2 ^ (s.mh + s.mm))).getD (X % 2 ^ (s.mh + s.mm)) #[])
/-- sizes, and g meets the columns of tree 1 on the first As places -/
def gOk (As : Nat) : Bool := let m := s.mh + s.mm; let q := s.mm + s.mq; let W := 3 * 2 ^ s.kk
  let L := tab (As / 2 ^ m + 1) (lf1 s P T); let G := tab (As / 2 ^ q + 1) fun c => encC P (tab (kk s + s.r) (x.g.getD · 0)) c q 0 1
  let Z := tab (As / 2 ^ q + 1) fun c => tab W fun i => encC P (tab (s.r + 1) fun j => kq (x.sd.getD (2 * j) 0) (kpw (x.sd.getD (2 * j + 1) 0) i)) c q 0 1
  (np s ≤ 2 ^ 24 ∧ s.H ≤ 2 ^ s.mh ∧ s.mh ≤ s.mq ∧ kk s + s.r + 1 ≤ 2 ^ q ∧ s.R ≤ 2 ^ s.k0 ∧ As ≤ s.t1 * 2 ^ s.d1) && (List.range As).all fun X =>
    (G.getD (X / 2 ^ q) #[]).getD (X % 2 ^ q) 0 = xsum W fun i => kq (((Z.getD (X / 2 ^ q) #[]).getD i #[]).getD (X % 2 ^ q) 0) (((L.getD (X / 2 ^ m) #[]).getD (X % 2 ^ m) #[]).getD i 0)
end RecursiveGate.HonestCodewords
