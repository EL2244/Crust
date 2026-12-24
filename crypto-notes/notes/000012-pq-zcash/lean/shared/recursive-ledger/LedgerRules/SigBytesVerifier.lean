import LedgerRules.GateAlgebra
/-! Signature set SC (SPHINCS+ with WOTS+C, w = 4, 64 chains, and FORS; n = 128; plain BLAKE3 of (P, id, address, message)):
    the verifier on words and its circuit as limb terms. -/
namespace ChainSigSet
open TowerField Leaf CompiledCircuits LedgerRules.ChainCircuits
/-- digit sum, FORS height, trees, layer heights (top first), set id -/
structure Set where
  (d a k : Nat)
  hs : List Nat
  id : Dg
abbrev L (α : Type) := α × α
/-- limbs α, bits β: a compression (length, flags, chaining value, block), constants, the layer field, xor, bits from position i up, swap -/
structure Lm (α β : Type) where
  f : Nat → Nat → D α → D α → D α → D α
  c : K → α
  l : Nat → α
  x : α → α → α
  n : Nat → List β → α
  sw : β → α → α → L α
def kL (c : Cf) : Lm K Bool := ⟨cmpC c, id, fun l => n64 (16 * l), (· ^^^ ·), fun i b => n64 (ofBits b) <<< i, fun b x y => if b then (y, x) else (x, y)⟩
/-- x as a word of its own, one for each a (the layers then repeat in the layout) -/
def pin (a x : Tm) : Tm := ap .dot [a, cs 0, x]
def own : Option Tm → Nat → Tm → Tm
  | some a, 0, x => pin a x
  | _, _, x => x
def tP (o : Option Tm) : Lm Tm Tm := ⟨callT, cs, fun l => own o 0 (cs (n64 (16 * l))), x2, fun i b => own o i (ap .xor (bitsT i b)), fun b x y => (x2 x (gt (x2 x y) b), x2 y (gt (x2 x y) b))⟩
abbrev tL := tP none
structure Lay (α : Type) where
  ctr : α
  (vs path : List (L α))
structure Sig (α : Type) where
  (p r : D α)
  fors : List (L α × List (L α))
  lays : List (Lay α)   -- bottom layer first
def lo (x : D α) : L α := (x.a, x.b)
section
variable {α β : Type} (A : Lm α β) (k : D α)
def d4 (l : List α) (o : Nat) : D α := ⟨l.getD o (A.c 0), l.getD (o + 1) (A.c 0), l.getD (o + 2) (A.c 0), l.getD (o + 3) (A.c 0)⟩
def khN : Nat → D α → List α → D α
  | 0, k, l => A.f (8 * l.length) 10 k (d4 A l 0) (d4 A l 4)
  | n + 1, k, l => khN n (A.f 64 0 k (d4 A l 0) (d4 A l 4)) (l.drop 8)
/-- BLAKE3 of the first block (k = the state after it) and 1 to 120 words -/
def kh (l : List α) : D α := khN A ((l.length - 1) / 8) k l
def th (l : List α) : L α := lo (kh A k l)
/-- type 4 bits, layer 4, zero 6, rest -/
def ad (t l r : Nat) : α := A.x (A.c (n64 (t + 2 ^ 14 * r))) (A.l l)
def flat (l : List (L α)) : List α := l.flatMap fun x => [x.1, x.2]
/-- bs = index of the node, lowest bit first; a node is read by its first 16 bytes -/
def climb (adr : Nat → List β → L α) : Nat → D α → List β → List (L α) → D α
  | j, x, b :: bs, s :: ss => climb adr (j + 1)
      (kh A k [(adr (j + 1) bs).1, (adr (j + 1) bs).2, (A.sw b x.a s.1).1, (A.sw b x.b s.2).1, (A.sw b x.a s.1).2, (A.sw b x.b s.2).2]) bs ss
  | _, x, _, _ => x
def digest (ak m r : D α) : D α := kh A k (A.c 0 :: A.c 8 :: (r.l ++ ak.l ++ m.l))
def trees (a : Nat) (ix : α) : Nat → List β → List (L α × List (L α)) → List (L α)
  | _, _, [] => []
  | i, fb, t :: l => lo (climb A k (fun j b => (ix, A.x (ad A 6 j (512 * i)) (A.n 14 b))) 0
      (kh A k [ix, A.x (ad A 5 0 (512 * i)) (A.n 14 (fb.take a)), t.1.1, t.1.2]) (fb.take a) t.2) :: trees a ix (i + 1) (fb.drop a) l
def fors (a : Nat) (ib fb : List β) (f : List (L α × List (L α))) : D α := kh A k (A.n 0 ib :: A.c 7 :: flat (trees A k a (A.n 0 ib) 0 fb f))
variable (l : Nat) (bs : List β)
def msg (x : D α) (ctr : α) : L α := th A k [A.n 0 bs, ad A 4 l 0, x.a, x.b, ctr]
/-- position u + 2 t of the chain with tag 2^c -/
def step (u t : β) (tag : α) (x : L α) : L α := th A k [A.n 0 bs, A.x (ad A 1 l 0) (A.n 14 [u, t]), x.1, x.2, tag]
def leafI (r : Nat) (e : List (L α)) : List α := A.n 0 bs :: ad A 2 l r :: flat e
/-- 59 ends, then their digest and 5 ends -/
def two (e : List (L α)) : List α := leafI A l bs 1 (th A k (leafI A l bs 0 (e.take 59)) :: e.drop 59)
def up (e p : List (L α)) : D α := climb A k (fun j b => (A.n 0 b, ad A 3 l j)) 0 (kh A k (two A k l bs e)) bs p
def key (S : Set) (p : D α) : D α := A.f 64 1 (mapD A.c ⟨0xBB67AE856A09E667, 0xA54FF53A3C6EF372, 0x9B05688C510E527F, 0x5BE0CD191F83D9AB⟩) p (mapD A.c S.id)
end
def Sig.shape (S : Set) (g : Sig α) : Bool := g.fors.map (·.2.length) == .replicate S.k S.a && g.lays.map (·.path.length) == S.hs.reverse && g.lays.all (·.vs.length == 64)
/-! The verifier. -/
/-- sum of the n lowest w-bit fields -/
def fsum (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 2 ^ w + fsum w n (x / 2 ^ w)
def pop (x : K) : Nat := fsum 1 64 x.toNat
def digit (y : L K) (i : Nat) : Nat := (y.1.getLsbD i).toNat + 2 * (y.2.getLsbD i).toNat
def sumOk (d : Nat) (y : L K) : Bool := pop y.1 + 2 * pop y.2 == d
def run (f : Bool → Bool → L K → L K) : Nat → L K → L K
  | 0, v => v
  | p + 1, v => run f p (f (p == 1) (p == 2) v)
def ends (f : Bool → Bool → K → L K → L K) (y : L K) (vs : List (L K)) : List (L K) := vs.zipIdx.map fun v => run (f · · (.twoPow 64 v.2)) (digit y v.2) v.1
def walk (c : Cf) (k : Dg) (d : Nat) : List (Lay K) → List Bool → Dg → Option Dg
  | [], _, x => some x
  | y :: r, bs, x => let m := msg (kL c) k r.length bs x y.ctr
      if sumOk d m then walk c k d r (bs.drop y.path.length) (up (kL c) k r.length bs (ends (step (kL c) k r.length bs) m y.vs) y.path) else none
def bitsOf (x : K) : List Bool := (List.range 64).map x.getLsbD
/-- index bits and FORS bits of the digest -/
def draw (S : Set) (h : Dg) : List Bool × List Bool := ((bitsOf h.a).take S.hs.sum, [h.b, h.c, h.d].flatMap bitsOf)
def verify (c : Cf) (S : Set) (ak m : Dg) (g : Sig K) : Bool := let k := key (kL c) S g.p; let u := draw S (digest (kL c) k ak m g.r)
  g.shape S && walk c k S.d g.lays u.1 (fors (kL c) k S.a u.1 u.2 g.fors) == some ak
/-! The circuit. A layer holds the chain ends in vs, and d rows, one a chain step: a row's output is the end named by its four bits
    (a window of 15) or, at 1111, the next row's input; positions are counted from the end of the run. -/
structure Rw where
  x : L Tm
  tag : Tm
  i : Nat   -- bit variables i .. i + 3
def Rw.b (r : Rw) (j : Nat) : Tm := ap (.bit (r.i + j)) []
def Rw.m7 (r : Rw) : Tm := gt (gt (r.b 2) (r.b 0)) (r.b 1)
/-- an adder on three bits gives b0 b1 and the majority; its carry is 0, which lets the layout keep b2 in the carry word -/
def Rw.al (r : Rw) : Tm := alu (r.b 0) (r.b 1) (r.b 2)
def cOf : List Rw → Tm
  | [] => cs 1
  | r :: _ => gt r.m7 (r.b 3)
def tOf : List Rw → Tm
  | [] => cs 1
  | r :: l => gt (cOf l) (cOf (r :: l))
def xs (l : List Tm) : Tm := ap .xor l
/-- zero iff y = o n, n = the four bits -/
def pick (r : Rw) (o : Nat → Tm) (y : Tm) : Tm :=
  let b := r.b; let p := .out 2 r.al; let q := gt (b 2) (b 0); let u := xs [p, q, ap (.sc 0x800000000000000d) [xs [.out 0 r.al, b 0, b 1, b 2]]]; let m := r.m7
  let e := [xs [b 0, p, q, m], xs [b 1, p, u, m], xs [p, m], xs [b 2, q, u, m], xs [q, m], xs [u, m], m]
  xs [y, o 0, ap .dot ((e.zipIdx 1).flatMap (fun z => [z.1, x2 (o z.2) (o 0)]) ++ [b 3,
    ap .dot ((xs [cs 1, b 0, b 1, p, b 2, q, u, m] :: e).zipIdx.flatMap fun z => [z.1, x2 (o z.2) (o (z.2 + 8))])])]
def base (d j : Nat) : Nat := min ((2 * j + 1) * 64 / (2 * d) - 7) 49
def rows (f : Tm → Tm → Tm → L Tm → L Tm) (d : Nat) (e : List (L Tm)) : Nat → List Rw → List (String × Tm)
  | _, [] => []
  | j, r :: l => let y := f (x2 (cOf (r :: l)) (tOf (r :: l))) (tOf (r :: l)) r.tag r.x; let n := l.headD r; let w := fun i => e.getD (base d j + i) (cs 0, cs 0)
      ("sc.co", .out 1 r.al) :: ("sc.run", gt (tOf l) (cOf (r :: l))) :: ("sc.out", pick r (fun i => if i = 15 then n.x.1 else (w i).1) y.1) :: ("sc.out", pick r (fun i => if i = 15 then n.x.2 else (w i).2) y.2) ::
        ("sc.tag", pick r (fun i => if i = 15 then n.tag else cs (.twoPow 64 (base d j + i))) r.tag) :: rows f d e (j + 1) l
def prs (f : List Rw → Tm) : List Rw → List Tm
  | [] => []
  | r :: l => r.tag :: f (r :: l) :: prs f l
def dots : Nat → List Tm → List Tm
  | 0, _ => []
  | n + 1, l => ap .dot (l.take 16) :: dots n (l.drop 16)
def cov (f : List Rw → Tm) (l : List Rw) : Tm := xs (dots ((l.length + 7) / 8) (prs f l))
def band (x y : Tm) : Tm := .out 2 (alu x y (cs 0))
def mask (w : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 ^ w - 1 + 2 ^ (2 * w) * mask w n
/-- adds neighbouring fields of width 2^i -/
def fold (x : Tm) (i : Nat) : Tm := let lo := band x (cs (n64 (mask (2 ^ i) (32 / 2 ^ i))))
  .out 0 (alu lo (ap (.sc (ksq i 0x800000000000000d)) [x2 x lo]) (cs 0))
def popT (x : Tm) : Tm := (List.range 6).foldl fold x
def layer (f : Tm → Tm → Tm → L Tm → L Tm) (d : Nat) (y : L Tm) (e : List (L Tm)) (l : List Rw) : List (String × Tm) :=
  ("sc.sum", x2 (.out 0 (alu (popT y.1) (ap (.sc 2) [popT y.2]) (cs 0))) (cs (n64 d))) :: ("sc.c0", xs (y.1 :: y.2 :: band y.1 y.2 :: cov cOf l :: l.map (·.tag))) ::
    ("sc.c1", xs [y.2, cov cOf l, cov tOf l]) :: ("sc.c2", x2 (band y.1 y.2) (cov tOf l)) :: rows f d e 0 l
def walkT (k : D Tm) (d : Nat) (rt : D Tm) : List (Lay Tm) → List (List Rw) → List Tm → D Tm → List (String × Tm)
  | [], _, _, x => (zip x2 x rt).l.map ("sc.root", ·)
  | y :: r, w, bs, x => let A := tP (some y.ctr); let q := mapD (pin y.ctr) k
      layer (step A q r.length bs) d (msg A q r.length bs x y.ctr) y.vs (w.headD []) ++ walkT k d rt r w.tail (bs.drop y.path.length) (up A q r.length bs y.vs y.path)
def bitsTm (x : Tm) : List Tm := (List.range 64).map (.out · (ap .bits [x]))
structure Wit extends Sig Tm where
  rw : List (List Rw)
def zeros (S : Set) (ak m : D Tm) (w : Wit) : List (String × Tm) :=
  let k := key tL S w.p; let h := digest tL k ak m w.r; let ib := (bitsTm h.a).take S.hs.sum
  walkT k S.d ak w.lays w.rw ib (fors tL k S.a ib ([h.b, h.c, h.d].flatMap bitsTm) w.fors)
/-- Variables: 0..7 key and message, the words of the signature with chain ends for chain values, 7 a row. -/
def vr (i : Nat) : Tm := ap (.var i) []
def vs (o n : Nat) : List (L Tm) := (List.range n).map fun i => (vr (o + 2 * i), vr (o + 2 * i + 1))
def lays : Nat → List Nat → List (Lay Tm)
  | _, [] => []
  | o, h :: l => ⟨vr o, vs (o + 1) 64, vs (o + 129) h⟩ :: lays (o + 129 + 2 * h) l
def vars (S : Set) : Wit := let p := 16 + S.k * (2 * S.a + 2); let q := p + 129 * S.hs.length + 2 * S.hs.sum
  ⟨⟨⟨vr 8, vr 9, vr 10, vr 11⟩, ⟨vr 12, vr 13, vr 14, vr 15⟩, (List.range S.k).map fun i => let u := 16 + i * (2 * S.a + 2); ((vr u, vr (u + 1)), vs (u + 2) S.a), lays p S.hs.reverse⟩,
   (List.range S.hs.length).map fun l => (List.range S.d).map fun j => let u := q + 7 * (S.d * l + j); ⟨(vr u, vr (u + 1)), vr (u + 2), u + 3⟩⟩
def named (S : Set) := zeros S ⟨vr 0, vr 1, vr 2, vr 3⟩ ⟨vr 4, vr 5, vr 6, vr 7⟩ (vars S)
/-- the circuit as a closed statement (G of Rel.checkG) -/
def stm (S : Set) : Stm := ⟨(named S).map (·.2), [], (List.range 8).map vr⟩
/-! The signature read off the variables: chain i opens at the first row with tag 2^i and position digit - 1. -/
section
variable (ρ : Env)
abbrev VL (x : L Tm) : L K := (x.1.v ρ, x.2.v ρ)
abbrev VB (b : Tm) : Bool := b.v ρ = 1
abbrev VT (t : L Tm × List (L Tm)) := (VL ρ t.1, t.2.map (VL ρ))
/-- position of the head row -/
def pos (l : List Rw) : Nat := (VB ρ (cOf l)).toNat + (VB ρ (tOf l)).toNat
def find (p : Nat) (t : K) : List Rw → Option (L K)
  | [] => none
  | r :: l => if pos ρ (r :: l) = p ∧ r.tag.v ρ = t then some (VL ρ r.x) else find p t l
def opens (y : L K) (e : List (L K)) (l : List Rw) : List (L K) :=
  e.zipIdx.map fun v => if digit y v.2 = 0 then v.1 else (find ρ (digit y v.2 - 1) (.twoPow 64 v.2) l).getD v.1
def back (k : Dg) : List (Lay Tm) → List (List Rw) → List Bool → Dg → List (Lay K)
  | [], _, _, _ => []
  | y :: r, w, bs, x => let e := y.vs.map (VL ρ); let p := y.path.map (VL ρ)
      ⟨y.ctr.v ρ, opens ρ (msg (kL ρ.c) k r.length bs x (y.ctr.v ρ)) e (w.headD []), p⟩ :: back k r w.tail (bs.drop y.path.length) (up (kL ρ.c) k r.length bs e p)
def Wit.sig (S : Set) (ak m : Dg) (w : Wit) : Sig K :=
  let p := mapD (·.v ρ) w.p; let r := mapD (·.v ρ) w.r; let f := w.fors.map (VT ρ); let k := key (kL ρ.c) S p; let u := draw S (digest (kL ρ.c) k ak m r)
  ⟨p, r, f, back ρ k w.lays w.rw u.1 (fors (kL ρ.c) k S.a u.1 u.2 f)⟩
end
def sigOf (S : Set) (c : Cf) (σ : Nat → K) : Sig K := (vars S).sig ⟨σ, c, fun _ _ => []⟩ S ⟨σ 0, σ 1, σ 2, σ 3⟩ ⟨σ 4, σ 5, σ 6, σ 7⟩
end ChainSigSet
