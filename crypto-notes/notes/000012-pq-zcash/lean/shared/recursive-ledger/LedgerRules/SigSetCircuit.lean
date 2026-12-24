import LedgerRules.GateAlgebra
/-! Signature set SC (SPHINCS+C structure: WOTS+C w = 4, FORS+C, n = 128, plain BLAKE3 of (64 B block with seed and id, address, message)): the verifier on words
    and its circuit as limb terms. -/
namespace ByteSigSet
open TowerField Leaf CompiledCircuits LedgerRules.ChainCircuits
/-- digit sum, FORS height, trees, ground bits, layer heights (top first), set id -/
structure Set where
  (d a k g : Nat)
  hs : List Nat
  (i0 i1 : K)
abbrev L (α : Type) := α × α
/-- limbs α, bits β: a compression (counter, length, flags, chaining value, block), constants, xor, bits from position i up, swap -/
structure Lm (α β : Type) where
  f : Nat → Nat → Nat → D α → D α → D α → D α
  c : K → α
  x : α → α → α
  n : Nat → List β → α
  sw : β → α → α → L α
def kL (c : Cf) : Lm K Bool := ⟨fun t n fl k p q => (c (n64 t) (n64 (n + 2 ^ 32 * fl)) k p q).1, id, (· ^^^ ·), fun i b => n64 (ofBits b) <<< i, fun b x y => if b then (y, x) else (x, y)⟩
/-- x as a word of its own, one for each a (the layers then repeat in the layout) -/
def pin (a x : Tm) : Tm := ap .dot [a, cs 0, x]
def own : Option (Tm × K) → Nat → Tm → Tm
  | some a, 0, x => pin a.1 x
  | some a, 8, x => ap .xor [cs a.2, pin a.1 (x2 (cs a.2) x)]
  | _, _, x => x
def tP (o : Option (Tm × K)) : Lm Tm Tm := ⟨fun t n fl k p q => outs (ap (.call n fl false) (cs (n64 t) :: (k.l ++ p.l ++ q.l))), cs, x2, fun i b => own o i (ap .xor (bitsT i b)), fun b x y => (x2 x (gt (x2 x y) b), x2 y (gt (x2 x y) b))⟩
abbrev tL := tP none
structure Lay (α : Type) where
  ctr : α
  (vs path : List (L α))
structure Sig (α β : Type) where
  slot : List β
  r : D α
  ctr : α
  fors : List (L α × List (L α))
  lays : List (Lay α)   -- bottom layer first
section
variable {α β : Type} (A : Lm α β) (k : D α)
def d4 (l : List α) (o : Nat) : D α := ⟨l.getD o (A.c 0), l.getD (o + 1) (A.c 0), l.getD (o + 2) (A.c 0), l.getD (o + 3) (A.c 0)⟩
def iv : D α := ⟨A.c 0xBB67AE856A09E667, A.c 0xA54FF53A3C6EF372, A.c 0x9B05688C510E527F, A.c 0x5BE0CD191F83D9AB⟩
/-- n full blocks, then the last one with counter t and flags e -/
def khN (t e : Nat) : Nat → D α → List α → D α
  | 0, k, l => A.f t (8 * l.length) e k (d4 A l 0) (d4 A l 4)
  | n + 1, k, l => khN t e n (A.f t 64 0 k (d4 A l 0) (d4 A l 4)) (l.drop 8)
/-- BLAKE3 of the first block (k = the state after it) and 1 to 128 words -/
def kh (l : List α) : D α := if l.length ≤ 120 then khN A 0 10 ((l.length - 1) / 8) k l else A.f 0 64 12 (iv A) (khN A 0 2 14 k (l.take 120)) (khN A 1 3 0 (iv A) (l.drop 120))
def th (l : List α) : L α := ((kh A k l).a, (kh A k l).b)
/-- type 4 bits, layer 4, slot 6, rest -/
def ad (t l r : Nat) (s : List β) : α := A.x (A.c (n64 (t + 16 * l + 2 ^ 14 * r))) (A.n 8 s)
def flat (l : List (L α)) : List α := l.flatMap fun x => [x.1, x.2]
/-- bs = index of the node, lowest bit first -/
def climb (adr : Nat → List β → L α) : Nat → L α → List β → List (L α) → L α
  | j, x, b :: bs, s :: ss => climb adr (j + 1)
      (th A k [(adr (j + 1) bs).1, (adr (j + 1) bs).2, (A.sw b x.1 s.1).1, (A.sw b x.2 s.2).1, (A.sw b x.1 s.1).2, (A.sw b x.2 s.2).2]) bs ss
  | _, x, _, _ => x
/-- the counter is read only if bits are ground -/
def digest (S : Set) (ak m : D α) (g : Sig α β) : D α := kh A k (A.c 0 :: ad A 8 0 0 g.slot :: ak.a :: ak.b :: (g.r.l ++ m.l ++ [g.ctr].take S.g))
def trees (a : Nat) (ix : α) (s : List β) : Nat → List β → List (L α × List (L α)) → List (L α)
  | _, _, [] => []
  | i, fb, t :: l => climb A k (fun j b => (ix, A.x (ad A 6 j (512 * i) s) (A.n 14 b))) 0
      (th A k [ix, A.x (ad A 5 0 (512 * i) s) (A.n 14 (fb.take a)), t.1.1, t.1.2]) (fb.take a) t.2 :: trees a ix s (i + 1) (fb.drop a) l
def fors (a : Nat) (ib fb : List β) (g : Sig α β) : L α := th A k (A.n 0 ib :: ad A 7 0 0 g.slot :: flat (trees A k a (A.n 0 ib) g.slot 0 fb g.fors))
variable (l : Nat) (bs s : List β)
def msg (x : L α) (ctr : α) : L α := th A k [A.n 0 bs, ad A 4 l 0 s, x.1, x.2, ctr]
/-- position u + 2 t of the chain with tag 2^c -/
def step (u t : β) (tag : α) (x : L α) : L α := th A k [A.n 0 bs, A.x (ad A 1 l 0 s) (A.n 14 [u, t]), x.1, x.2, tag]
def up (e p : List (L α)) : L α := climb A k (fun j b => (A.n 0 b, ad A 3 l j s)) 0 (th A k (A.n 0 bs :: ad A 2 l 0 s :: flat e)) bs p
def key (S : Set) (ak : D α) : D α := A.f 0 64 1 (iv A) ⟨ak.c, ak.d, A.c S.i0, A.c S.i1⟩ (d4 A [] 0)
end
def Sig.shape (S : Set) (g : Sig α β) : Bool := g.slot.length == S.hs.headD 0 && g.fors.map (·.2.length) == .replicate S.k S.a &&
  g.lays.map (·.path.length) == S.hs.reverse && g.lays.all (·.vs.length == 63)
/-! The verifier. -/
/-- sum of the n lowest w-bit fields -/
def fsum (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 2 ^ w + fsum w n (x / 2 ^ w)
def pop (x : K) : Nat := fsum 1 64 x.toNat
def digit (y : L K) (i : Nat) : Nat := (y.1.getLsbD i).toNat + 2 * (y.2.getLsbD i).toNat
def sumOk (d : Nat) (y : L K) : Bool := digit y 63 == 0 && pop y.1 + 2 * pop y.2 == d
def run (f : Bool → Bool → L K → L K) : Nat → L K → L K
  | 0, v => v
  | p + 1, v => run f p (f (p == 1) (p == 2) v)
def ends (f : Bool → Bool → K → L K → L K) (y : L K) (vs : List (L K)) : List (L K) := vs.zipIdx.map fun v => run (f · · (.twoPow 64 v.2)) (digit y v.2) v.1
def walk (c : Cf) (k : Dg) (d : Nat) (sb : List Bool) : List (Lay K) → List Bool → L K → Option (L K)
  | [], _, x => some x
  | y :: r, bs, x => let bs := if r.length = 0 then sb else bs; let s := if r.length = 0 then [] else sb; let m := msg (kL c) k r.length bs s x y.ctr
      if sumOk d m then walk c k d sb r (bs.drop y.path.length) (up (kL c) k r.length bs s (ends (step (kL c) k r.length bs s) m y.vs) y.path) else none
def bitsOf (x : K) : List Bool := (List.range 64).map x.getLsbD
def verify (c : Cf) (S : Set) (ak m : Dg) (g : Sig K Bool) : Bool :=
  let k := key (kL c) S ak; let h := digest (kL c) k S ak m g
  let ib := (bitsOf h.a).take S.hs.tail.sum; let fb := ([h.b, h.c, h.d].flatMap bitsOf).take (S.a * S.k + S.g)
  g.shape S && (fb.drop (S.a * S.k)).all (!·) && walk c k S.d g.slot g.lays ib (fors (kL c) k S.a ib fb g) == some (ak.a, ak.b)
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
def base (d j : Nat) : Nat := min ((2 * j + 1) * 63 / (2 * d) - 7) 48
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
def walkT (k : D Tm) (d : Nat) (sb : List Tm) (rt : L Tm) : List (Lay Tm) → List (List Rw) → List Tm → L Tm → List (String × Tm)
  | [], _, _, x => [("sc.root", x2 x.1 rt.1), ("sc.root", x2 x.2 rt.2)]
  | y :: r, w, bs, x => let bs := if r.length = 0 then sb else bs; let s := if r.length = 0 then [] else sb
      let A := tP (some (y.ctr, n64 (16 * r.length))); let q := mapD (pin y.ctr) k
      layer (step A q r.length bs s) d (msg A q r.length bs s x y.ctr) y.vs (w.headD []) ++ walkT k d sb rt r w.tail (bs.drop y.path.length) (up A q r.length bs s y.vs y.path)
def bitsTm (x : Tm) : List Tm := (List.range 64).map (.out · (ap .bits [x]))
structure Wit extends Sig Tm Tm where
  rw : List (List Rw)
def zeros (S : Set) (ak m : D Tm) (w : Wit) : List (String × Tm) :=
  let k := key tL S ak; let h := digest tL k S ak m w.toSig
  let ib := (bitsTm h.a).take S.hs.tail.sum; let fb := ([h.b, h.c, h.d].flatMap bitsTm).take (S.a * S.k + S.g)
  (fb.drop (S.a * S.k)).map ("sc.grind", ·) ++ walkT k S.d w.slot (ak.a, ak.b) w.lays w.rw ib (fors tL k S.a ib fb w.toSig)
/-- Variables: 0..7 key and message, slot bits, the words of the signature after the slot with chain ends for chain values, 7 a row. -/
def vr (i : Nat) : Tm := ap (.var i) []
def vs (o n : Nat) : List (L Tm) := (List.range n).map fun i => (vr (o + 2 * i), vr (o + 2 * i + 1))
def lays : Nat → List Nat → List (Lay Tm)
  | _, [] => []
  | o, h :: l => ⟨vr o, vs (o + 1) 63, vs (o + 127) h⟩ :: lays (o + 127 + 2 * h) l
def vars (S : Set) : Wit := let o := 8 + S.hs.headD 0; let p := o + 5 + S.k * (2 * S.a + 2); let q := p + 127 * S.hs.length + 2 * S.hs.sum
  ⟨⟨(List.range (S.hs.headD 0)).map fun i => ap (.bit (8 + i)) [], ⟨vr o, vr (o + 1), vr (o + 2), vr (o + 3)⟩, vr (o + 4),
    (List.range S.k).map fun i => let u := o + 5 + i * (2 * S.a + 2); ((vr u, vr (u + 1)), vs (u + 2) S.a), lays p S.hs.reverse⟩,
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
def back (k : Dg) (sb : List Bool) : List (Lay Tm) → List (List Rw) → List Bool → L K → List (Lay K)
  | [], _, _, _ => []
  | y :: r, w, bs, x => let bs := if r.length = 0 then sb else bs; let s := if r.length = 0 then [] else sb; let e := y.vs.map (VL ρ); let p := y.path.map (VL ρ)
      ⟨y.ctr.v ρ, opens ρ (msg (kL ρ.c) k r.length bs s x (y.ctr.v ρ)) e (w.headD []), p⟩ :: back k sb r w.tail (bs.drop y.path.length) (up (kL ρ.c) k r.length bs s e p)
def Wit.sig (S : Set) (ak m : Dg) (w : Wit) : Sig K Bool :=
  let g : Sig K Bool := ⟨w.slot.map (VB ρ), mapD (·.v ρ) w.r, w.ctr.v ρ, w.fors.map (VT ρ), []⟩; let k := key (kL ρ.c) S ak; let h := digest (kL ρ.c) k S ak m g
  let ib := (bitsOf h.a).take S.hs.tail.sum; let fb := ([h.b, h.c, h.d].flatMap bitsOf).take (S.a * S.k + S.g)
  { g with lays := back ρ k g.slot w.lays w.rw ib (fors (kL ρ.c) k S.a ib fb g) }
end
def sigOf (S : Set) (c : Cf) (σ : Nat → K) : Sig K Bool := (vars S).sig ⟨σ, c, fun _ _ => []⟩ S ⟨σ 0, σ 1, σ 2, σ 3⟩ ⟨σ 4, σ 5, σ 6, σ 7⟩
end ByteSigSet
