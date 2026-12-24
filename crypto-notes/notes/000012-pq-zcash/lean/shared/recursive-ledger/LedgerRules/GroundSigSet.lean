import LedgerRules.SigBytesVerifier
/-! Signature set (SPHINCS+ with WOTS+C, w = 4, v chains, 65 <= v <= 77, the last one fills the sum; FORS with z zero bits; inner roots are not hashed; values of 24 bytes; plain BLAKE3 of (P, id, address, message)):
    the verifier on words and its circuit as limb terms. Hash chain, address word, selector and counter of ones are those of the set it extends. -/
namespace WordSigSet
open TowerField Leaf CompiledCircuits LedgerRules.ChainCircuits
open ChainSigSet (Lm kL tP tL pin kh ad pop xs dots band popT bitsOf bitsTm VB)
/-- the set it extends, the number of chains, zero bits of the digest -/
structure Set extends ChainSigSet.Set where
  (v z : Nat)
abbrev L (α : Type) := α × α × α
structure Lay (α : Type) where
  ctr : α
  (vs path : List (L α))
structure Sig (α : Type) where
  (p r : D α)   -- r = 24 bytes and the counter word
  fors : List (L α × List (L α))
  lays : List (Lay α)   -- bottom layer first
def lo (x : D α) : L α := (x.a, x.b, x.c)
section
variable {α β : Type} (A : Lm α β) (k : D α)
def th (l : List α) : L α := lo (kh A k l)
def flat (l : List (L α)) : List α := l.flatMap fun x => [x.1, x.2.1, x.2.2]
/-- address, left child, right child -/
def pair (a : α × α) (b : β) (x s : L α) : List α := [a.1, a.2, (A.sw b x.1 s.1).1, (A.sw b x.2.1 s.2.1).1, (A.sw b x.2.2 s.2.2).1, (A.sw b x.1 s.1).2, (A.sw b x.2.1 s.2.1).2, (A.sw b x.2.2 s.2.2).2]
/-- from the INPUT w of the node of height j and index bs (lowest bit first) to the input of the root; only the top root is hashed -/
def climb (adr : Nat → List β → α × α) : Nat → List α → List β → List (L α) → List α
  | j, w, b :: bs, s :: ss => climb adr (j + 1) (pair A (adr (j + 1) bs) b (th A k w) s) bs ss
  | _, w, _, _ => w
/-- the two children of each root -/
def trees (a : Nat) (ix : α) : Nat → List β → List (L α × List (L α)) → List (List α)
  | _, _, [] => []
  | i, fb, t :: l => (climb A k (fun j b => (ix, A.x (ad A 6 j (1024 * i)) (A.n 14 b))) 0
      [ix, A.x (ad A 5 0 (1024 * i)) (A.n 14 (fb.take a)), t.1.1, t.1.2.1, t.1.2.2] (fb.take a) t.2).drop 2 :: trees a ix (i + 1) (fb.drop a) l
def keyI (ib : List β) (r : Nat) (t : List (List α)) : List α := A.n 0 ib :: ad A 7 0 r :: t.flatten
/-- two digests, of 13 trees and of the rest, behind two unread words -/
def halves (ib : List β) (t : List (List α)) : List α := A.c 0 :: A.c 0 :: flat [th A k (keyI A ib 0 (t.take 13)), th A k (keyI A ib 1 (t.drop 13))]
def fors (a : Nat) (ib fb : List β) (f : List (L α × List (L α))) : List α := halves A k ib (trees A k a (A.n 0 ib) 0 fb f)
variable (l : Nat) (bs : List β)
/-- the pair below under this key's address; the counter stands in the upper half of the address word -/
def msgI (x : List α) (ctr : α) : List α := A.n 0 bs :: A.x (ad A 4 l 0) ctr :: x.drop 2
/-- position u + 2 t of the chain with tag 2^c (two words) -/
def step (u t : β) (tag : α × α) (x : L α) : L α := th A k [A.n 0 bs, A.x (ad A 1 l 0) (A.n 14 [u, t]), x.1, x.2.1, x.2.2, tag.1, tag.2]
def one (e : List (L α)) : List α := A.n 0 bs :: ad A 2 l 0 :: (flat e).take 117
/-- 39 ends, then their digest and the other ends -/
def two (e : List (L α)) : List α := A.n 0 bs :: ad A 2 l 1 :: (flat [th A k (one A l bs e)] ++ (flat e).drop 117)
def up (e p : List (L α)) : List α := climb A k (fun j b => (A.n 0 b, ad A 3 l j)) 0 (two A k l bs e) bs p
def key (S : Set) (p : D α) : D α := ChainSigSet.key A S.toSet p
end
def Sig.shape (S : Set) (g : Sig α) : Bool := g.fors.map (·.2.length) == .replicate S.k S.a && g.lays.map (·.path.length) == S.hs.reverse && g.lays.all (·.vs.length == S.v)
def Sig.ctrs (g : Sig α) : List α := g.r.d :: g.lays.map (·.ctr)
/-! The verifier. -/
/-- 2^i in two words -/
def tg (i : Nat) : K × K := if i < 64 then (.twoPow 64 i, 0) else (0, .twoPow 64 (i - 64))
/-- bit i of two words -/
def bt (x y : K) (i : Nat) : Bool := if i < 64 then x.getLsbD i else y.getLsbD (i - 64)
def digit (y : Dg) (i : Nat) : Nat := (bt y.a y.c i).toNat + 2 * (bt y.b y.d i).toNat
def mk (v : Nat) : K := n64 (2 ^ (v - 65) - 1)
/-- the first 2 (v - 1) bits: low bits of the digits in words a, c, high bits in b, d -/
def cut (v : Nat) (y : Dg) : Dg := ⟨y.a, y.b, y.c &&& mk v, y.c >>> (v - 65) &&& mk v⟩
def tot (y : Dg) : Nat := pop y.a + 2 * pop y.b + (pop y.c + 2 * pop y.d)
def sumOk (d : Nat) (y : Dg) : Bool := tot y == d
/-- digit v - 1 := s + 2 t -/
def put (v : Nat) (s t : Bool) (y : Dg) : Dg := ⟨y.a, y.b, y.c ^^^ if s then .twoPow 64 (v - 65) else 0, y.d ^^^ if t then .twoPow 64 (v - 65) else 0⟩
def slack (v d : Nat) (y : Dg) : Dg := put v ((d - tot y).testBit 0) ((d - tot y).testBit 1) y
def run (f : Bool → Bool → L K → L K) : Nat → L K → L K
  | 0, v => v
  | p + 1, v => run f p (f (p == 1) (p == 2) v)
def ends (f : Bool → Bool → K × K → L K → L K) (y : Dg) (vs : List (L K)) : List (L K) := vs.zipIdx.map fun v => run (f · · (tg v.2)) (digit y v.2) v.1
def msg (c : Cf) (k : Dg) (v d l : Nat) (bs : List Bool) (x : List K) (ctr : K) : Dg := slack v d (cut v (kh (kL c) k (msgI (kL c) l bs x ctr)))
def walk (c : Cf) (k : Dg) (v d : Nat) : List (Lay K) → List Bool → List K → Option Dg
  | [], _, x => some (kh (kL c) k x)
  | y :: r, bs, x => let m := msg c k v d r.length bs x y.ctr
      if sumOk d m then walk c k v d r (bs.drop y.path.length) (up (kL c) k r.length bs (ends (step (kL c) k r.length bs) m y.vs) y.path) else none
/-- 64 bytes of BLAKE3's output on (r0, 8 + counter, r1, r2, m) -/
def digest (c : Cf) (k m r : Dg) : Dg × Dg := c 0 (n64 (64 + 2 ^ 32 * 10)) k ⟨r.a, 8 ^^^ r.d, r.b, r.c⟩ m
/-- index bits and FORS bits of the digest -/
def draw (S : Set) (h : Dg × Dg) : List Bool × List Bool := ((bitsOf h.1.a).take S.hs.sum, [h.1.b, h.1.c, h.1.d, h.2.a].flatMap bitsOf)
/-- the z bits after the FORS digits -/
def zb (S : Set) (fb : List β) : List β := (fb.drop (S.k * S.a)).take S.z
def verify (c : Cf) (S : Set) (ak m : Dg) (g : Sig K) : Bool := let k := key (kL c) S g.p; let u := draw S (digest c k m g.r)
  g.shape S && g.ctrs.all (· &&& 0xffffffff == 0) && (zb S u.2).all (!·) && walk c k S.v S.d g.lays u.1 (fors (kL c) k S.a u.1 u.2 g.fors) == some ak
/-! The circuit. A layer holds the chain ends in vs, and d rows, one a chain step: a row's output is the end named by its four bits
    (a window of 15) or, at 1111, the next row's input; positions are counted from the end of the run. -/
structure Rw where
  x : L Tm
  tag : Tm × Tm
  i : Nat   -- bit variables i .. i + 3
/-- the selector of the extended set on the four bits -/
def Rw.s (r : Rw) : ChainSigSet.Rw := ⟨(cs 0, cs 0), cs 0, r.i⟩
def cOf : List Rw → Tm
  | [] => cs 1
  | r :: _ => gt r.s.m7 (r.s.b 3)
def tOf : List Rw → Tm
  | [] => cs 1
  | r :: l => gt (cOf l) (cOf (r :: l))
/-- zero iff y = the constant o n for n < 15, or z for n = 15 -/
def pickC (r : ChainSigSet.Rw) (o : Nat → K) (z y : Tm) : Tm :=
  let b := r.b; let p := .out 2 r.al; let q := gt (b 2) (b 0); let u := xs [p, q, ap (.sc 0x800000000000000d) [xs [.out 0 r.al, b 0, b 1, b 2]]]; let m := r.m7
  let e := [xs [cs 1, b 0, b 1, p, b 2, q, u, m], xs [b 0, p, q, m], xs [b 1, p, u, m], xs [p, m], xs [b 2, q, u, m], xs [q, m], xs [u, m], m].zipIdx
  ap .dot [b 3, xs (e.map fun z => ap (.sc (o z.2 ^^^ if z.2 = 7 then 0 else o (z.2 + 8))) [z.1]), gt m (b 3), z, xs (y :: e.map fun z => ap (.sc (o z.2)) [z.1])]
def base (v d j : Nat) : Nat := min ((2 * j + 1) * v / (2 * d) - 7) (v - 15)
def rows (f : Tm → Tm → Tm × Tm → L Tm → L Tm) (v d : Nat) (e : List (L Tm)) : Nat → List Rw → List (String × Tm)
  | _, [] => []
  | j, r :: l => let y := f (x2 (cOf (r :: l)) (tOf (r :: l))) (tOf (r :: l)) r.tag r.x; let n := l.headD r; let w := fun i => if i = 15 then n.x else e.getD (base v d j + i) (cs 0, cs 0, cs 0)
      ("sc.co", .out 1 r.s.al) :: ("sc.run", gt (tOf l) (cOf (r :: l))) :: ("sc.o0", ChainSigSet.pick r.s (w · |>.1) y.1) :: ("sc.o1", ChainSigSet.pick r.s (w · |>.2.1) y.2.1) :: ("sc.o2", ChainSigSet.pick r.s (w · |>.2.2) y.2.2) ::
        ("sc.t0", pickC r.s (fun i => (tg (base v d j + i)).1) n.tag.1 r.tag.1) :: ("sc.t1", pickC r.s (fun i => (tg (base v d j + i)).2) n.tag.2 r.tag.2) :: rows f v d e (j + 1) l
def prs (g : Rw → Tm) (f : List Rw → Tm) : List Rw → List Tm
  | [] => []
  | r :: l => g r :: f (r :: l) :: prs g f l
def cov (g : Rw → Tm) (f : List Rw → Tm) (l : List Rw) : Tm := xs (dots ((l.length + 7) / 8) (prs g f l))
/-- the tags g at positions 0, 1, 2 sum to the chains whose digit (x, y) exceeds the position -/
def cover (s : String) (g : Rw → Tm) (x y : Tm) (l : List Rw) : List (String × Tm) :=
  [(s ++ "0", xs (x :: y :: band x y :: cov g cOf l :: l.map g)), (s ++ "1", xs [y, cov g cOf l, cov g tOf l]), (s ++ "2", x2 (band x y) (cov g tOf l))]
def plus (x y : Tm) : Tm := .out 0 (alu x y (cs 0))
/-- x + 2^16 y -/
def sh (x y : Tm) : Tm := x2 x (ap (.sc 0x10000) [y])
/-- X^-e -/
def inv : Nat → K
  | 0 => 1
  | e + 1 => kmul (inv e) 0x800000000000000d
def cutT (v : Nat) (y : D Tm) : D Tm := ⟨y.a, y.b, band y.c (cs (mk v)), ap (.sc (inv (v - 65))) [band y.c (cs (mk v <<< (v - 65)))]⟩
/-- the last digit: bit variables i, i + 1 -/
def putT (v i : Nat) (y : D Tm) : D Tm := ⟨y.a, y.b, x2 y.c (gt (cs (.twoPow 64 (v - 65))) (ap (.bit i) [])), x2 y.d (gt (cs (.twoPow 64 (v - 65))) (ap (.bit (i + 1)) []))⟩
def layer (f : Tm → Tm → Tm × Tm → L Tm → L Tm) (v d : Nat) (y : D Tm) (e : List (L Tm)) (l : List Rw) : List (String × Tm) :=
  ("sc.sum", x2 (plus (plus (popT y.a) (ap (.sc 2) [popT y.b])) (popT (sh y.c (sh y.d y.d)))) (cs (n64 d))) ::
    (cover "sc.c" (·.tag.1) y.a y.b l ++ (cover "sc.d" (·.tag.2) y.c y.d l ++ rows f v d e 0 l))
def walkT (k : D Tm) (v d : Nat) (rt : D Tm) : List (Lay Tm) → List (Nat × List Rw) → List Tm → List Tm → List (String × Tm)
  | [], _, _, x => (zip x2 (kh tL k x) rt).l.map ("sc.root", ·)
  | y :: r, w, bs, x => let A := tP (some y.ctr); let q := mapD (pin y.ctr) k
      layer (step A q r.length bs) v d (putT v (w.headD (0, [])).1 (cutT v (kh A q (msgI A r.length bs x y.ctr)))) y.vs (w.headD (0, [])).2 ++ walkT k v d rt r w.tail (bs.drop y.path.length) (up A q r.length bs y.vs y.path)
structure Wit extends Sig Tm where
  rw : List (Nat × List Rw)
def digT (k m r : D Tm) : Tm := ap (.call 64 10 true) (cs 0 :: (k.l ++ [r.a, x2 (cs 8) r.d, r.b, r.c] ++ m.l))
def zeros (S : Set) (ak m : D Tm) (w : Wit) : List (String × Tm) :=
  let k := key tL S w.p; let h := digT k m w.r; let ib := (bitsTm (.out 0 h)).take S.hs.sum; let fb := [Tm.out 1 h, .out 2 h, .out 3 h, .out 4 h].flatMap bitsTm
  w.ctrs.map ("sc.ctr", band · (cs 0xffffffff)) ++ ((zb S fb).map ("sc.z", ·) ++ walkT k S.v S.d ak w.lays w.rw ib (fors tL k S.a ib fb w.fors))
/-- Variables: 0..7 key and message, the words of the signature with chain ends for chain values; by layer two bits and 9 a row. -/
def vr (i : Nat) : Tm := ap (.var i) []
def v3 (o : Nat) : L Tm := (vr o, vr (o + 1), vr (o + 2))
def vs (o n : Nat) : List (L Tm) := (List.range n).map fun i => v3 (o + 3 * i)
def lays (v : Nat) : Nat → List Nat → List (Lay Tm)
  | _, [] => []
  | o, h :: l => ⟨vr o, vs (o + 1) v, vs (o + 1 + 3 * v) h⟩ :: lays v (o + 1 + 3 * v + 3 * h) l
def rwAt (u : Nat) : Rw := ⟨v3 u, (vr (u + 3), vr (u + 4)), u + 5⟩
def vars (S : Set) : Wit := let p := 16 + S.k * (3 * S.a + 3); let q := p + (1 + 3 * S.v) * S.hs.length + 3 * S.hs.sum
  ⟨⟨⟨vr 8, vr 9, vr 10, vr 11⟩, ⟨vr 12, vr 13, vr 14, vr 15⟩, (List.range S.k).map fun i => let u := 16 + i * (3 * S.a + 3); (v3 u, vs (u + 3) S.a), lays S.v p S.hs.reverse⟩,
   (List.range S.hs.length).map fun l => let u := q + l * (S.d * 9 + 2); (u, (List.range S.d).map fun j => rwAt (u + 2 + j * 9))⟩
def named (S : Set) := zeros S ⟨vr 0, vr 1, vr 2, vr 3⟩ ⟨vr 4, vr 5, vr 6, vr 7⟩ (vars S)
/-- the circuit as a closed statement (G of Rel.checkG) -/
def stm (S : Set) : Stm := ⟨(named S).map (·.2), [], (List.range 8).map vr⟩
/-! The signature read off the variables: chain i opens at the first row with tag 2^i and position digit - 1. -/
section
variable (ρ : Env)
abbrev VL (x : L Tm) : L K := (x.1.v ρ, x.2.1.v ρ, x.2.2.v ρ)
abbrev VP (x : Tm × Tm) : K × K := (x.1.v ρ, x.2.v ρ)
abbrev VT (t : L Tm × List (L Tm)) := (VL ρ t.1, t.2.map (VL ρ))
/-- position of the head row -/
def pos (l : List Rw) : Nat := (VB ρ (cOf l)).toNat + (VB ρ (tOf l)).toNat
def find (p : Nat) (t : K × K) : List Rw → Option (L K)
  | [] => none
  | r :: l => if pos ρ (r :: l) = p ∧ VP ρ r.tag = t then some (VL ρ r.x) else find p t l
def opens (y : Dg) (e : List (L K)) (l : List Rw) : List (L K) :=
  e.zipIdx.map fun v => if digit y v.2 = 0 then v.1 else (find ρ (digit y v.2 - 1) (tg v.2) l).getD v.1
def back (k : Dg) (v d : Nat) : List (Lay Tm) → List (Nat × List Rw) → List Bool → List K → List (Lay K)
  | [], _, _, _ => []
  | y :: r, w, bs, x => let e := y.vs.map (VL ρ); let p := y.path.map (VL ρ)
      ⟨y.ctr.v ρ, opens ρ (msg ρ.c k v d r.length bs x (y.ctr.v ρ)) e (w.headD (0, [])).2, p⟩ :: back k v d r w.tail (bs.drop y.path.length) (up (kL ρ.c) k r.length bs e p)
def Wit.sig (S : Set) (m : Dg) (w : Wit) : Sig K :=
  let p := mapD (·.v ρ) w.p; let r := mapD (·.v ρ) w.r; let f := w.fors.map (VT ρ); let k := key (kL ρ.c) S p; let u := draw S (digest ρ.c k m r)
  ⟨p, r, f, back ρ k S.v S.d w.lays w.rw u.1 (fors (kL ρ.c) k S.a u.1 u.2 f)⟩
end
def sigOf (S : Set) (c : Cf) (σ : Nat → K) : Sig K := (vars S).sig ⟨σ, c, fun _ _ => []⟩ S ⟨σ 4, σ 5, σ 6, σ 7⟩
end WordSigSet
