import RecursiveVerifier.CappedNodeText
/-! The capped recursive design: the text of a whole node. Variables: own header 0.., child j at 1000 (j + 1).., its picks 500 further, 300 the app's root, 304 the bit, 308 the input of the simulation trapdoor's call.
    Calls of child j's check are owned by j; headers, pads and the fold by 99; the trapdoor call by 98. -/
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField Leaf List
open CompiledCircuits.FrameRows (xr v4)
/-- band; the child's rank if fixed; ids and shape of each child; block and id bits of the accumulator; pads; trapdoor call; keys of headers, pads (two), trapdoor call; tau -/
structure Nd where
  (id lo hi : Nat)
  top : Option Nat
  kids : List (List Nat × Sp)
  (nb ib : Nat)
  (zk tp : Bool)
  (ka kp kc kt t0 t1 : Dg)
def Nd.pt (N : Nd) : Nat := N.nb + 2 + N.nb + 8 + (5 + N.ib)
def Nd.n (N : Nd) : Nat := 10 + 3 * (N.pt + 1)
def w7 : Ow := ⟨99, c64 255, 0⟩
def kh7 (cl : Nat) (ky : Dg) (m : List Tm) : M (D Tm) := do
  let y := mapD cs ky; let n := (m.length + 7) / 8; let l ← mp (fun c => blks w7 7 cl m (min 16 (n - 16 * c)) (16 * c) y) (range ((n + 15) / 16)); par w7 7 (2048 + 32 * cl) (pure y) (l.getD · y) 4 0 ((n + 15) / 16) true
/-- vanishes iff x < y -/
def ltT (x y : Tm) : M Tm := do let a ← fresh 1 fun a => [.a a]; pure (.out 1 (ap .alu [x, xr y (cs (.allOnes 64)), cs 1, c64 a]))
def less (x y : Tm) : M Unit := do let l ← ltT x y; zeros [l]
def geq (x y : Tm) : M Unit := do let l ← ltT x y; zeros [ap .not [l]]
def hdr (N : Nd) (o : Nat) : List Tm := R N.n fun i => FrameRows.v (o + i)
def mix (pk : List Nat) (o : Nat) (f : Nat → Nat) : Tm := lin 0 (R pk.length fun i => (.ofNat 64 (f (pk.getD i 0)), FrameRows.v (o + 500 + i)))
structure Kd where
  j : Nat
  h : D Tm
  f : Fo
  (rw ids acc : List E)
  v2 : E
  bind : List Tm
variable (N : Nd)
def kid (x : (List Nat × Sp) × Nat) : M Kd := do
  let pk := x.1.1; let o := 1000 * x.2 + 1000; let rk := FrameRows.v (o + 1); let id := FrameRows.v o
  note (.s x.2 :: (if pk.length = 1 then [] else R pk.length fun i => .w (o + 500 + i)) ++ [.w (o + 1)])
  zeros (FrameRows.pick id (cs 0) (cs 0) (o + 500) (pk.map (.ofNat 64)) ++ N.top.toList.map fun t => xr rk (c64 t)); less rk (FrameRows.v 1)
  let h ← kh7 1 N.ka (hdr N o); eqs (v4 (o + 2)).l (v4 2).l
  let y ← ver ⟨x.2, rk, x.1.2.dm⟩ x.1.2 (v4 2) (cs 1 :: h.l ++ [id, rk, cs 0]); note [.s x.2]
  let b := h.l ++ xr id (sc 256 rk) :: (y.1.v1 :: y.2.2 :: y.1.mu :: y.1.z :: y.1.xz ++ y.1.al :: y.1.rl ++ y.1.s ++ y.2.1).flatMap E.l
  pure ⟨x.2, h, y.1, y.2.1, R N.ib fun b => k (mix pk o (· / 2 ^ b % 2)), els ((hdr N o).drop 10) (N.pt + 1), y.2.2, b ++ replicate ((4 - b.length % 4) % 4) (cs 0)⟩
/-- the pads, and the words that bind them: d, t -/
def padsN : M (List E × List Tm) := do
  let p ← news (3 * N.pt); let a ← kh7 2 N.kp p; let t ← vars true (hint 6 15 []); let y ← news 12; let d ← kh7 3 N.kc y
  let _ ← mp (fun q => is (R 8 fun i => (k (gk t (q + i)), k (gk y (4 + i)))) (k (xr (gk y q) (xr (gk a.l q) (gk t (11 + q)))))) (range 4); pure (els p N.pt, d.l ++ t)
def pr (r : List E) : List E := r.take (N.nb + 2)
def br (r : List E) : List E := (r.drop (N.nb + 2)).take N.nb
def wr (r : List E) : List E := (r.drop (N.nb + 2 + N.nb)).take 8
def sl (r : List E) : List E := (r.drop (N.nb + 2 + N.nb + 8)).take (5 + N.ib)
variable (r e64 e32 b64 : List E) (x : Kd)
def u0 : M E := prod (eqPad (pr N x.acc) (pr N r) ++ eqPad (sl N x.acc) (sl N r) ++ eqPad (br N x.acc) (br N r) ++ eqPad (wr N x.acc) (wr N r))
def u1 : M E := do
  let l ← mp (fun i => div x.f.s6 (x.f.z + k (cs (omK i)))) (range 64); let a ← dot (l.zip e64); let b ← dot (x.f.sel.zip e32); let c ← dot (x.f.s.zip b64)
  prod (eqPad (x.f.xz.take 8) (r.take 8) ++ a :: eqPad [] ((pr N r).drop 14) ++ b :: eqPad [] ((sl N r).drop 5) ++ c :: eqPad [] ((br N r).drop 6) ++ eqPad x.f.rl (wr N r))
def u2 : M E := do let b ← dot (x.f.cf.zip e32); prod (eqPad (x.f.xz.drop 6) (pr N r) ++ b :: eqPad x.ids ((sl N r).drop 5) ++ eqPad (x.rw.drop 8) (br N r) ++ eqPad (x.rw.take 8) (wr N r))
def us : M (List E) := do note [.s x.j]; let a ← u0 N r x; let b ← u1 N r e64 e32 b64 x; let c ← u2 N r e32 x; note [.s x.j]; pure [a, b, c]
def wF : Ow := ⟨99, FrameRows.v 1, N.id⟩
/-- all claims fold into the accumulator of the own header -/
def foldN (ks : List Kd) : M Unit := do
  note [.k]; let p ← (if N.zk then padsN N else pure (ZS N.pt, [])); let m := ks.flatMap (·.bind) ++ p.2
  let t ← ab (wF N) 6 (start (calls 1 ((m.length, false) :: replicate N.pt (6, false))) (v4 2)) m; let mu ← pows t.ch (3 * ks.length - 1)
  let c ← dot ((ks.flatMap fun x => [g x.acc N.pt, x.f.v1, x.v2]).zip mu); let o ← sr (wF N) 6 false p.1 t c
  let e64 ← eqM ((o.1.drop 8).take 6) 64; let e32 ← eqM ((sl N o.1).take 5) 32; let b64 ← eqM ((br N o.1).take 6) 64
  let u ← mp (us N o.1 e64 e32 b64) ks; let a ← dot (u.flatten.zip mu); let y ← elem (hint 7 3 (o.1.flatMap E.l)); is [(a, y)] o.2.1; eqs ((hdr N 0).drop 10) ((o.1 ++ [y]).flatMap E.l)
def tpN : M Unit := do
  let b := ap (.bit 304) []; note (R 9 fun i => .w (if i < 5 then 300 + i else 307 + i)); let y ← call 98 (cs 0) 33 27 true (v4 308) (mapD cs N.kt) ⟨cs 255, cs 0, cs 0, cs 0⟩
  zeros (zipWith (fun p q => ap .gate [xr p q, ap .not [b]]) (v4 6).l (v4 300).l ++ zipWith (fun p q => ap .gate [xr p (cs q), b]) y (N.t0.l ++ N.t1.l))
/-- gives the own digest and the children -/
def nodeN : M (D Tm × List Kd) := do
  note ([2, 3, 4, 5, 1, 0].map .w); zeros [xr (FrameRows.v 0) (c64 N.id)]; geq (FrameRows.v 1) (c64 N.lo); geq (c64 N.hi) (FrameRows.v 1)
  let ks ← mp (kid N) N.kids.zipIdx; (if N.kids.isEmpty then pure () else foldN N ks); let h ← kh7 1 N.ka (hdr N 0); (if N.tp then tpN N else eqs (v4 6).l (v4 300).l); pure (h, ks)
def run := (nodeN N).run {}
def ports : List Tm := (v4 300).l ++ (range N.kids.length).flatMap fun j => (v4 (1000 * j + 1000 + 6)).l
def stm : Stm := let y := run N; ⟨y.2.z, y.1.1.l ++ [FrameRows.v 0, FrameRows.v 1, cs 0], ports N⟩
def check (b : ByteArray) (cap : Nat) (p : Prog) (L : Lay) : Bool := let T := tableC b; CompiledCircuits.check T cap (stm N) (index T).find p L
def spZ : Sp := ⟨true, 1, 12, 52, 8, 31, 6, 13, 48, 21, 5, 13, 16, 16, 101, 4, 5, 6, 7⟩
def spY : Sp := ⟨true, 2, 13, 52, 8, 32, 6, 14, 49, 19, 5, 13, 18, 16, 179, 5, 5, 6, 7⟩
def spS : Sp := ⟨false, 3, 12, 52, 0, 18, 6, 14, 37, 21, 5, 14, 13, 21, 74, 4, 5, 5, 7⟩
end RecursiveVerifier.NodeText
