import WordProgramProof.WordPrograms
import TowerProofs.NlVerifier
import TowerProofs.BuiltConstants
/-! The text of the row's verifier: events in the hash layout, checks as terms. Definitions only. -/
namespace TowerProofs.SlotPrograms
open ReferenceVerifier ReferenceVerifier.NL
def s0 : ReferenceVerifier.NL := ⟨0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, cbQ, #[], [], fun _ _ _ => 0, fun _ => #[], 0, 0, 0⟩
def tb (n : Nat) (f : Nat → Tm) : Array Tm := (Array.range n).map f
def ga (a : Array Tm) (i : Nat) : Tm := a.getD i 0
def sT (n : Nat) (f : Nat → Tm) : Tm := sm ((List.range n).map f)
/-- generators of the tower; X^64 / (1 + X^64) -/
def tQ (i : Nat) : Q := Q.of ([0x295ac0b1f4731af9676aac9fa4b20b08, 0xa2134422cd4054c9ff1099c31bbe8f22, 0x8f6b313e935b8e2cabcd8e4694e5644, 0x2ccae6ed8d6b4cd0e18c55b8e07d3612,
  0x5aa755df14f64daa10cfc6a1654c578, 0x87506cbe98650ee98b6f419ea9e92f64, 0x97e14e9448decae727f349141093e620].getD i 0)
def tHi : Q := Q.of 0xfe08629e8e4b766afe08629e8e4b7616
def t2p : Array Q := mat fun b => qp ((List.range 7).map fun i => if b.testBit ((i + 3) % 7) then tQ i else 1)
/-- byte-sliced blocks: what two lanes give to a symbol -/
def SM : Array (Array Q) := (Array.range 16).map fun j => mat fun i => if i / 8 % 4 = j % 4 then t2p.getD (j / 4 * 32 + i / 32 * 8 + i % 8) 0 else 0
def BM : Array (Array Q) := (Array.range 64).map fun j => mat fun i => if i = j then 1 else 0
def eqs (r : LV) (a n : Nat) : LV := bt ((sl r a n).map fun x => [x + 1, x]) 0 n
def rnds (L b : Nat) (st : LV → Tm → LV × LV → Tm) : Nat → LV → Tm → GK (LV × Tm)
  | 0, rs, v => pure (rs, v)
  | n + 1, rs, v => s0.step L b >>= fun y => rnds L b st n (rs ++ [co y 0]) (st rs v y)
def tE (ta rs : LV) (v : Tm) (y : LV × LV) : Tm := v + (g ta rs.length + co y 0) * ms y 0 + (g ta rs.length + fr (co y 0) 1) * ms y 1
def tP (_ : LV) (v : Tm) (y : LV × LV) : Tm := ms y 0 + co y 0 * (v + ms y 1) + fr (co y 0) 1 * ms y 1
def tS (rs : LV) (v : Tm) (y : LV × LV) : Tm := v + ms y 0 + co y 0 * fr (ms y 0) (2 ^ rs.length)
/-- weights of the operands' bits, at 64 a + l -/
def gT (s : LV) (th : Tm) : Array Tm := let l := eqs s 0 3; let h := eqs s 3 3; let x := tn h (tn [th] l); let w := tn h (tn [fr th 1] l); let p := g l 7 * g h 7
  tb 192 fun i => if i < 64 then .sc (Q.of (2 ^ i)) (g x i) else if i < 128 then g w (i - 64) else .sc (Q.of (2 ^ (i - 128))) p
def Pc.kT (p : Pc) (G : Array Tm) (l : Nat) : Tm := let x := (l + p.r) % 64; let q := (x + 63) % 64
  if p.m0.testBit x then (if p.m1.testBit x then sT 3 fun a => if p.f.testBit a then ga G (64 * a + x) else 0 else 0) + if p.f.testBit 3 ∧ p.m2.testBit q then ga G (128 + q) else 0 else 0
def mo3 (r : LV) (a : Nat) : LV := let x := g r a; let y := g r (a + 1); let z := g r (a + 2); let p := x * y; [1, x, y, p, z, x * z, y * z, p * z]
def eq3 (m : LV) (f : Nat) : LV := (List.range 8).map fun i => sT 8 fun j => if i &&& j = i then fr (g m j) f else 0
/-- eq(rho, c)^(2^f) -/
def eT (rho : LV) (f : Nat) : Array Tm := (tn (eq3 (mo3 rho 6) f) (tn (eq3 (mo3 rho 3) f) (eq3 (mo3 rho 0) f))).toArray
/-- weights of the pads of plain rounds, and the product of the coins, times s -/
def pcT (r : LV) (s : Tm) : LV × Tm := r.foldr (fun x a => (a.2 :: a.2 * (x + fr x 1) :: a.1, a.2 * x)) ([], s)
structure CT where
  (ta rho s r sg u : LV)
  (ab bb th be : Tm)
/-- factor l of c_k^(2^(b - k)), b = k mod 4 -/
def cf1 (c : CT) (k l : Nat) : Tm := let t := sq (128 - k + k % 4) (tQ l); let o := .sc t (fr (g c.r ((l + 3) % 7)) (k % 4)) + .con (t + 1)
  if k.testBit l then o * fr (g c.sg l) ((128 + k % 4 - k % 2 ^ (l + 1)) % 128) else o
def cf (c : CT) (k : Nat) : Tm := let f := cf1 c k; f 0 * f 1 * (f 2 * f 3) * (f 4 * f 5 * f 6)
def yT (c : CT) : LV := let w3 := pcT c.r 1; let w2 := pcT c.s w3.2
  0 :: (pcT c.u 1).1 ++ ((c.rho.zipIdx.flatMap fun x => [g c.ta x.2 + x.1, g c.ta x.2 + fr x.1 1]).map (· * w2.2) ++ (w2.1 ++ (w3.1 ++ ([(c.bb + c.th) * w3.2, (c.ab + fr c.th 1) * w3.2, w3.2] ++ (List.replicate 7 1 ++ c.sg)))))
namespace Prog
variable (P : Prog)
def kT (G : Array Tm) : Array Tm := tb (64 * P.kinds.length) fun n => sm ((P.kinds.getD (n / 64) []).map (·.kT G (n % 64)))
def pubT (K e : Array Tm) (u : LV) : Tm := sm (P.rows.zipIdx.map fun x => sm (x.1.map fun t => if P.NW ≤ t.1 then sT 64 fun l => if t.1 < P.NW + P.NP then ga K (64 * t.2 + l) * .view (BM.getD l #[]) (g u (t.1 - P.NW))
  else if (P.cst.getD (t.1 - P.NW - P.NP) 0).testBit l then ga K (64 * t.2 + l) else 0 else 0) * ga e x.2)
/-- mu_j^(2^b), b even -/
def muT (kap e : Array Tm) (r6 : Tm) (b : Nat) : Array Tm := let q := tb (2 * P.kinds.length) fun n => let x := fr (ga kap (n / 2)) b; if n % 2 = 0 then x * fr r6 b + x else x * fr r6 b
  let z := P.rows.zipIdx.flatMap fun x => x.1.map (·, x.2)
  tb (P.NW / 2) fun j => let z := z.filter (·.1.1 / 2 = j); sT (2 * P.kinds.length) fun n => let x := z.filter (·.1 = (2 * j + n % 2, n / 2)); if x = [] then 0 else sm (x.map (ga e ·.2)) * ga q n
variable (s : Sh)
def rwT (c : CT) : LV := (tn [c.be] (eqs c.u 0 s.LR)).take s.w
/-- the last step: zero iff <be a + e, Y> is the cubic -/
def finT (c : CT) (K e0 : Array Tm) (rw : LV) (v : Tm) (n : LV × LV) (Y : Array Tm) : Tm := let y := (yT c).toArray; let H := s.t + 1
  let p := fun i => ga y i * ga Y (H + (s.NS - 1 - i) % s.m); let er := tn (eqs c.r 3 3) (eqs c.r 0 3); let kap := tb P.kinds.length fun k => sT 64 fun l => g er l * ga K (64 * k + l)
  let m0 := P.muT kap e0 (g c.r 6) 0; let m2 := P.muT kap (eT c.rho 2) (g c.r 6) 2; let m := #[m0, m0.map fun x => x * x, m2, m2.map fun x => x * x]
  ms n 0 + c.be * ms n 1 + fr c.be 1 * (v + c.be * ms n 2) + sT y.size (fun i => if i < 1 + 2 * s.LR then p i else if i < s.m then 0 else p i * g rw ((s.NS - 1 - i) / s.m)) +
    sT y.size (fun i => if 1 + 2 * s.LR ≤ i ∧ i < s.m then p i else 0) * (pcT c.u 1).2 + sT 32 fun a => let f := (128 - 4 * a) % 128; let fy := tb s.m fun x => fr (ga Y (H + x)) f; let fw := rw.map (fr · f)
      fr (sT 4 fun b => let k := cf c (4 * a + b); sT s.w fun i => if i * s.m < P.NW / 2 then sT s.m (fun x => ga fy x * ga (m.getD b #[]) (i * s.m + x)) * (k * g fw i) else 0) (4 * a)
end Prog
namespace Sh
variable (s : Sh)
/-- phi psi^i -/
def zc (φ ψ : Tm) (n : Nat) : LV := (List.range n).foldl (fun l i => l ++ [g l (i + 1 - 2 ^ (i + 1).log2) * fr ψ (i + 1).log2]) [φ]
def PX : Array (Array Q) := (Array.range 28).map fun k => mat fun i => if i / 16 = k / 7 ∧ i % 16 < s.d ∧ k % 7 ≤ i % 16 then cbQ (i % 16 - k % 7) else 0
def ip2 (l h : LV) (b : Array Tm) (n : Nat) : Tm := sT ((n + 15) / 16) fun a => sT 16 (fun i => g l i * ga b (16 * a + i)) * g h a
/-- symbol i of the column w -/
def uT (w : LV) (i : Nat) : Tm := sT 4 fun k => .view (SM.getD (4 * k + i % 4) #[]) (prs2 w (2 + i / 4 * 4 + k))
/-- the checks of column j: row Y, row G, key lanes -/
def qT (px : Array (Array Q)) (hd rw : LV) (z : List LV) (G Y : Array Tm) (pl : Tm) (w : LV) (j : Nat) : LV := let U := (List.range (s.w + 3)).map (uT w)
  let xf := (List.range 7).map fun k => [1, (if k < s.d then .view (px.getD (7 * (j % 4) + k) #[]) pl else 0) + .con (s0.om (j * 2 ^ s.d / 2 ^ k))]; let xl := bt xf 0 4; let xh := bt xf 4 7
  (ip2 xl xh Y s.K0 + ipk rw U + g U (s.w + 1)) :: (ip2 xl xh G (s.K0 + s.r) + ipk xl (z.map (ipk U)) + g U (s.w + 2)) :: (List.range 4).map fun i => g w i + g hd i
def sE (j : Nat) : GK LV := (·.take (s0.ML + 4)) <$> ev1 (fun _ => .seed ((s0.lanes 4 j 0 false).map (·.getD 0))) 25 0
def qE (z : LV) (i : Nat) : GK LV := ev1 (fun _ => .qry (i, 16 * (i % 4), s.d) (match g z (6 + i / 4) with | .var n => n | _ => 0) 20 (0, 0) [] 0 none) 20 0
def asks {α} (a : α) (l : LV) : GK α := fun v => (a, v, [], l.map .chk)
variable (P : Prog)
/-- the steps: coins, tables K and e, the running value, the last message -/
def mid (hd : LV) (gl : LV × LV) : GK (CT × (Array Tm × Array Tm) × Tm × (LV × LV)) := let ta := [co gl 0, co gl 1, co gl 2, co gl 3, co gl 4, co gl 5, .con tHi, co gl 7, co gl 6]
  rnds 4 (1 + s.x) (tE ta) 9 [] 0 >>= fun a => rnds 4 (1 + s.x) tP 6 [] a.2 >>= fun b => s0.step 4 (1 + s.x) >>= fun y => let K := P.kT (gT b.1 (co y 0)); let e := eT a.1 0
  rnds 4 (1 + s.x) tP 7 [] (b.2 + ms y 0 * (ms y 1 + co y 0) + fr (co y 0) 1 * ms y 1 + P.pubT K e (hd.drop 4)) >>= fun r => rnds 2 (0 + s.x) tS 7 [] r.2 >>= fun d => rnds 4 (1 + s.x) tP s.LR [] d.2 >>= fun u =>
  s0.step 6 (2 + s.x) >>= fun n => pure (⟨ta, a.1, b.1, r.1, d.1, u.1, ms y 0, ms y 1, co y 0, co n 0⟩, (K, e), u.2, n)
def last (hd sw : LV) (gl : LV × LV) (x : CT × (Array Tm × Array Tm) × Tm × (LV × LV)) (y : LV × LV) (W : List LV) : LV := let rw := Prog.rwT s x.1; let Y := tb s.K0 (ms y); let G := tb (s.K0 + s.r) (ms gl)
  let z := (List.range (s.r + 1)).map fun e => zc (prs2 sw (2 * e)) (prs2 sw (2 * e + 1)) (s.w + 1); let px := s.PX; let r2 := rw ++ [fr x.1.be 1]
  P.finT s x.1 x.2.1.1 x.2.1.2 rw x.2.2.1 x.2.2.2 Y :: W.zipIdx.flatMap fun w => s.qT px hd r2 z G Y (g y.2 (6 + w.2 / 4)) w.1 w.2
def rest (hd sw : LV) (gl : LV × LV) : GK (LV × LV × LV) := s.mid P hd gl >>= fun x => s0.step (2 * s.K0) s.gq >>= fun y => (List.range' 0 s.t).mapM (s.qE y.2) >>= fun W => asks (sw, gl) (s.last P hd sw gl x y W)
def sw : GK (List LV) := (List.range' 0 ((s.r + 5) / 5)).mapM sE
/-- after the cap; registers 0..15 hold s, c, c', rw -/
def body : GK (LV × LV × LV) := s.sw >>= fun sw => s0.step (2 * (s.K0 + s.r)) (3 + s.x) >>= s.rest P (vars 0 12) sw.flatten
def caps : List (List (Option Q)) := (List.range s.ncap).map fun j => s0.lanes 1 j (min 16 (s.nc - 16 * j)) false
def evs : List KeccakPrograms.HI := s.caps.map .cap ++ .stm 16 :: (s.body P (16, s.ncap)).2.2.1
def cks : List Ins := (s.body P (16, s.ncap)).2.2.2
/-- the numbers: sides of the front, of the pin and of the last round, at 2^-(128 + x) -/
def ok : Bool := let N := s.t * 2 ^ s.d
  (P.NP = 8 ∧ 1 < s.w ∧ s.w ≤ 5 ∧ 1 + 2 * s.LR ≤ s.m ∧ P.NW / 2 ≤ s.w * s.m ∧ 62 + 2 * s.LR ≤ s.NS ∧ s.K0 + s.r ≤ 128 ∧ s.r < 16 ∧ 0 < s.t ∧ s.t ≤ 56 ∧ s.d ≤ 16 ∧ N ≤ 2 ^ 16 ∧ s.gq ≤ 64 ∧ 3 ≤ s.hd ∧ 4 ≤ s.x ∧ s.x ≤ 12) &&
  (s.K0 + 3 * s.r + 1 ≤ s.As ∧ (s.w + 2) ^ (s.r + 1) * N.descFactorial (s.K0 + 2 * s.r + 1) * (s.K0 + s.r).factorial * 2 ^ (128 + s.x) ≤
    (2 ^ 128) ^ (s.r + 1) * (s.As - (s.r + 1)).descFactorial (s.K0 + s.r) * (s.K0 + 2 * s.r + 1).factorial ∧ (s.As - 1) ^ s.t * 2 ^ (128 + s.x) ≤ N ^ s.t * 2 ^ s.gq)
end Sh
end TowerProofs.SlotPrograms
