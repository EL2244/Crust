import MoulinProg.LStream
import MoulinProg.LExt
import MoulinProg.LFft
import MoulinProg.LGauss
import Moulin.ValLog
import Moulin.ValG
/-! Places and states of the engines for key generation and resharing. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
noncomputable section

/-- Outside the ranges rs, b is a. -/
def Only (a b : Vec) (rs : List (Nat × Nat)) : Prop :=
  b.size = a.size ∧ Bnd b 256 ∧ ∀ n, (∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) → rd b n = rd a n
section
variable (R : Par)
def prK : Nat := if R.kind = .reshare then 0 else nprod R - nsq R
def rlK : Nat := if R.kind = .reshare then 0 else nrel R
def oA : Nat := outEnd R
def oB : Nat := oA R + 8 * R.cntP false
def oQ0 : Nat := oB R + 8 * R.cntP true
def oQ1 : Nat := oQ0 R + 4 * R.cntQ false
def oX : Nat := oQ1 R + 4 * R.cntQ true
def oY : Nat := oX R + 8 * prK R
def oZ : Nat := oY R + 8 * prK R
def oN : Nat := oZ R + 8 * rlK R
def oC : Nat := oN R + 81088
def oE : Nat := oC R + if R.kind = .reshare then 0 else chkSec R.M2
def offK : OffK := ⟨oA R, oB R, oQ0 R, oQ1 R, oX R, oY R, oZ R, oC R, 292960⟩
def IsD (d : Vec) : Prop := d.toList = [oA R, oB R, oQ0 R, oQ1 R, oX R, oY R, oZ R, oC R, 292960, 972, R.M2, oN R,
  R.cntP false, R.cntP true, R.cntQ false, R.cntQ true, nsq R, oE R]
def IsGeo (kept : Bool) (g : Vec) : Prop := let new := R.kind = .reshare ∧ kept
  g.toList = [R.D.length, R.wd, if new then R.S.length else 0, if new then R.N.length else R.D.length, R.deg kept,
    if new then R.S.length else 0, if new then R.places.length else (R.recv kept).length]
def esK : Nat := oE R - oA R
def mxK : Nat := max 200000
  ((R.D.length - R.f - 1) * (6 * ndeal (R.cntP false) R.wd + 3 * ndeal (R.cntQ false) R.wd) +
    (R.places.length - R.f - 1) * (6 * ndeal (R.cntP true) R.wd + 3 * ndeal (R.cntQ true) R.wd))
abbrev HdrK (i : Place) (hd px sx : Vec) : Prop := Hdr R i 384 (esK R) (mxK R) hd px sx
end
/-- The streams of the two deals of place i in the modulus p. -/
def Lanes {p : Nat} [FermatPrime p] (o : Ops) (R : Par) (i : Place) (ks : Vec) (st : E2E.Lab → Place → Place → Nat → Zp p) : Prop :=
  ∀ j ∈ partners R i, ∀ l ∈ laneLabels, Src o (rkAt ks j) (.strm l i j (decide (p = 8380417))) (st l i j) ∧
    Src o (rkAt ks j) (.strm l j i (decide (p = 8380417))) (st l j i)
structure Shares (R : Par) (i : Place) (s : Val → FP) (u : Val → Fq) (sx : Vec) : Prop where
  a : i ∈ R.recv false → W8 sx (oA R) (R.cntP false) (fun n => s (.inl n)) ∧ W4 sx (oQ0 R) (R.cntQ false) fun n => u (.inl n)
  b : i ∈ R.recv true → W8 sx (oB R) (R.cntP true) (fun n => s (.inr n)) ∧ W4 sx (oQ1 R) (R.cntQ true) fun n => u (.inr n)
/-- The string r starts with the roots of the first n values z, which are squares other than zero. -/
def Roots (r : Vec) (n : Nat) (z : Nat → FP) : Prop := r.toList <+: encP (tab n fun k => LK.lowRoot (z k)) ∧ r.size = lenP n ∧
  ∀ k, k < n → LK.NzSquare (z k)
/-- m comparisons with n i segments each, in the arrays lt and eq of c words, and in memory. -/
def SegF (f g : Nat → FP) (m : Nat) (n : Nat → Nat) (S : Nat → SV) : Prop :=
  ∀ i, i < m → ∀ k, k < n i → f (24 * i + k) = (S i).1 k ∧ g (24 * i + k) = (S i).2 k
def IsSeg (lt eq : Vec) (c m : Nat) (n : Nat → Nat) (S : Nat → SV) : Prop := ∃ f g, IsP lt c f ∧ IsP eq c g ∧ SegF f g m n S
def SegMem (a : Vec) (o c m : Nat) (n : Nat → Nat) (S : Nat → SV) : Prop := ∃ f g, W8 a o c f ∧ W8 a (o + 8 * c) c g ∧ SegF f g m n S
/-- The number of products after the squares up to the message on r replies. -/
def pEnd (_ : Par) (r : Nat) : Nat := [0, 0, 8064, 16686, 17677, 18045, 18229, 18321, 18321, 18321, 20657, 21825, 22409, 22701].getD r 22847
/-- The log after the message on r replies: factors so far, z - x_0 for the rounds that have opened, and x_0 for the last round. -/
structure LogTo (R : Par) (cs : List Common) (s : Val → FP) (r : Nat) (sx : Vec) : Prop where
  x : W8 sx (oX R) (pEnd R r) fun n => (prodNo s R cs n).1
  y : W8 sx (oY R) (pEnd R r) fun n => (prodNo s R cs n).2
  z : W8 sx (oZ R) (rel0 R r) (zOf (R.log cs) s)
  lin : 2 ≤ r → W8 sx (oZ R + 8 * rel0 R r) (R.lens.getD (r - 1) 0) fun j => linAt s R cs (rel0 R r + j)
/-- A key generation after r replies. -/
structure InvG (R : Par) (i : Place) (s : Val → FP) (u : Val → Fq) (cs : List Common) (r : Nat) (px sx : Vec) : Prop where
  log : i ∈ R.D → r ≤ 15 → LogTo R cs s r sx
  bits : i ∈ R.D → 2 ≤ r → r ≤ 9 → W8 sx (oN R) 3128 fun t => bitV s (R.zp cs) (19500 + t)
  one : i ∈ R.D → 3 ≤ r → r ≤ 7 → SegMem sx (oN R + 25024) 3504 92 (fun _ => segs 17 (r - 3)) fun c => less1 s (R.zp cs) c (r - 3)
  gam : i ∈ R.D → 4 ≤ r → r ≤ 8 → W8 sx (oZ R + 306096) 1 fun _ => gamW s (R.zp cs) 0
  pick : 9 ≤ r → r ≤ 13 → ∀ n, n < 73 → rd px (292896 + n) = pickK (R.zp cs) n
  two : i ∈ R.D → 10 ≤ r → r ≤ 13 → SegMem sx (oN R + 25024) 3504 146 (fun _ => segs 17 (r - 10)) fun c => less2 s (R.zp cs) c (r - 10)
  con : i ∈ R.D → 10 ≤ r → r ≤ 13 → W8 sx (oZ R + 341152) 2 (indK (R.zp cs))
  key : 4 ≤ r → W8 sx 8192 5504 (R.outK cs s u).p
  out : 15 ≤ r → OutAt R (R.outK cs s u) sx
  tri : i ∈ R.D → r = 2 → W8 sx (oN R + 25024) 6500 (tritV s (R.zp cs))
def InvK (_ : Ops) (R : Par) (i : Place) (_ : Key) (s : Val → FP) (u : Val → Fq) (cs : List Common) (r : Nat) (px sx : Vec) : Prop :=
  InvG R i s u cs r px sx
/-- A resharing after r replies. -/
structure InvR (R : Par) (cs : List Common) (r : Nat) (px : Vec) : Prop where
  d : 3 ≤ r → W8 px 32 3984 (cs.getD 2 .nil).sum.sec.p ∧ W4 px 31904 1824 (cs.getD 2 .nil).sum.sec.q
  coin : 4 ≤ r → W8 px 292896 16 (XP'.coord (R.coinP' (cs.getD 3 .nil))) ∧ Wd 8 px 293024 32 (MM.XQ'.coord (R.coinQ' (cs.getD 3 .nil)))
/-- The text t stands from s on, and e is its end. -/
def Text (a : Vec) (s e : Nat) (t : Bytes) : Prop := Has a s t ∧ e = s + t.length
end
end Threshold.JPf
