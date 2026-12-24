import Faest.Spec.Prob
import Faest.Spec.Alg
/-!
# FAEST v3.0 (spec §3.3, §4.2, §5, §6.3, Fig. 7.19, §8)

The scheme is written over a record `Ctx` of parameters, tables, block cipher, one-way function
and constraint program. `Faest/Spec/Instances.lean` fills it in for the twelve parameter sets.
`d_zk = 7` and `n_mask = 10` throughout.
-/
namespace Faest
open Prog hiding pure bind

/-- Tables 3.1, 3.2 and 5.1. -/
structure Params where
  lam : Nat
  em : Bool
  ell : Nat
  tau : Nat
  w : Nat
  Topen : Nat
  nmult : Nat
  /-- bit lengths of `x` and `y` in the public key -/
  nx : Nat
  ny : Nat

namespace Params
variable (P : Params)
def nD : Nat := P.lam - P.w
def tau1 : Nat := P.nD % P.tau
def k : Nat := P.nD / P.tau + 1
def d (i : Nat) : Nat := if i < P.tau1 then P.k else P.k - 1
def N (i : Nat) : Nat := 2 ^ P.d i
def L : Nat := P.tau1 * 2 ^ P.k + (P.tau - P.tau1) * 2 ^ (P.k - 1)
def lhat : Nat := P.ell + 10 * P.d 0
/-- bit length of a leaf commitment, `n_leafcom · λ` -/
def ncom : Nat := (if P.em then 2 else 3) * P.lam
/-- output length of the random oracle (the longest hash output used) -/
def M : Nat := 8 * P.lam + 64
/-- first challenge bit of block `i` (Fig. 5.7) -/
def lo (i : Nat) : Nat := if i < P.tau1 then i * P.k else P.tau1 * P.k + (i - P.tau1) * (P.k - 1)
/-- the block that challenge bit `j` belongs to -/
def blk (j : Nat) : Nat := if j < P.tau1 * P.k then j / P.k else P.tau1 + (j - P.tau1 * P.k) / (P.k - 1)
/-- `PosInTree` (Fig. 5.2) -/
def pos (i j : Nat) : Nat :=
  if j < 2 ^ (P.k - 1) then P.L - 1 + P.tau * j + i
  else P.L - 1 + P.tau * 2 ^ (P.k - 1) + P.tau1 * (j % 2 ^ (P.k - 1)) + i
end Params

/-- The CRT tables of §6.2. `W`-matrices are given by columns, `F` and `G` by rows. -/
structure Tables (P : Params) where
  Mi : Nat → Nat
  Mtree : Nat
  Wcrt : Vector (BitVec P.lam) P.nD
  Wtree : Vector (BitVec P.lam) P.nD
  Wgate : Vector (BitVec P.lam) P.nmult
  F : Vector (BitVec P.lam) P.nmult
  G : Vector (BitVec P.nD) P.nmult

structure PK (P : Params) where
  x : BitVec P.nx
  y : BitVec P.ny

structure Ctx where
  P : Params
  T : Tables P
  /-- AES-λ -/
  E : BitVec P.lam → BitVec 128 → BitVec 128
  /-- the one-way function, `owf x k` -/
  owf : BitVec P.nx → BitVec P.lam → BitVec P.ny
  /-- `ExtendWitness` -/
  ext : BitVec P.nx → BitVec P.lam → BitVec P.ell
  /-- the constraints of Fig. 7.19, lines 9 and 11 -/
  cons : {Z : Type} → Alg (GF P.lam) Z → PK P → Vector Z P.ell → List Z
  /-- whether `sk` is hashed as `x ‖ k` (§8.1, representation of keys) or as `k` (Fig. 8.1) -/
  skWithX : Bool

/-- A signature, field by field (§8.2). `Signature.toBits` is its encoding. -/
structure Signature (P : Params) where
  c : Vector (BitVec P.ell) (P.tau - 1)
  cmult : Vector (BitVec P.nmult) 10
  ut : Vector (GF P.lam) 4
  d : BitVec P.ell
  /-- `ã₁ … ã₆` -/
  a : Vector (GF P.lam) 6
  coms : Vector (BitVec P.ncom) P.tau
  nodes : Vector (BitVec P.lam) P.Topen
  ch3 : BitVec P.lam
  ivpre : BitVec 128
  ctr : BitVec 32

def bitsL {n : Nat} (l : List (BitVec n)) : Bits := l.flatMap toBits
def bitsK {n : Nat} (l : List (GF n)) : Bits := l.flatMap fun a => toBits a.val

def Signature.toBits {P : Params} (s : Signature P) : Bits :=
  bitsL s.c.toList ++ bitsL s.cmult.toList ++ bitsK s.ut.toList ++ Faest.toBits s.d ++ bitsK s.a.toList
    ++ bitsL s.coms.toList ++ bitsL s.nodes.toList ++ Faest.toBits s.ch3 ++ Faest.toBits s.ivpre
    ++ Faest.toBits s.ctr

namespace Ctx
variable (C : Ctx)

abbrev K := GF C.P.lam
abbrev Key := BitVec C.P.lam
abbrev Com := BitVec C.P.ncom
abbrev Stream := BitVec C.P.lhat
abbrev Cols := Vector C.Stream C.P.nD
abbrev Mu := BitVec (2 * C.P.lam)
abbrev Ch1 := BitVec (8 * C.P.lam + 64)
abbrev Ch2 := BitVec (3 * C.P.lam + 64)
abbrev Chal := BitVec C.P.nD
abbrev Ans := BitVec C.P.M
abbrev O := RO C.P.M

/-- A hash call: the first `n` bits of the oracle's answer. -/
def hash (tag : Tag) (inp : Bits) (n : Nat) : Prog C.O (BitVec n) :=
  (ask (S := C.O) ⟨tag, inp⟩).bind fun a => .pure (a.setWidth n)

/-! ## PRG (Fig. 3.6) -/

/-- Add `t` to the upper and `j` to the lower 32-bit word of `iv`. -/
def ivAdd (iv : BitVec 128) (t j : Nat) : BitVec 128 :=
  (iv.extractLsb' 96 32 + BitVec.ofNat 32 t) ++ iv.extractLsb' 32 64 ++
    (iv.extractLsb' 0 32 + BitVec.ofNat 32 j)

/-- The first `m` bits of a sequence of 128-bit blocks. -/
def joinBlocks (m : Nat) (blk : Nat → BitVec 128) : BitVec m :=
  BitVec.ofNat m (xorNat ((m + 127) / 128) fun j => (blk j).toNat <<< (128 * j))

def prg (sd : C.Key) (iv : BitVec 128) (t m : Nat) : BitVec m :=
  joinBlocks m fun j => C.E sd (ivAdd iv t j)

/-! ## Vector commitment (Figs. 5.3–5.5) -/

/-- `uhash` (unused by FAEST-EM, which does not call `H₀`). -/
def uhash (iv : BitVec 128) : Prog C.O (BitVec (3 * C.P.lam)) :=
  if C.P.em then .pure 0 else C.hash .H0 (toBits iv) _

def leafHash (uh : BitVec (3 * C.P.lam)) (x0 : C.Key) (x1 : BitVec (3 * C.P.lam)) :
    BitVec (3 * C.P.lam) :=
  ((⟨x0.setWidth _⟩ : GF (3 * C.P.lam)) * ⟨uh⟩ + ⟨x1⟩).val

/-- `LeafCommit` for a leaf of vector `i`: the seed and the commitment. -/
def leafCommit (uh : BitVec (3 * C.P.lam)) (iv : BitVec 128) (i : Nat) (r : C.Key) : C.Key × C.Com :=
  if C.P.em then (r, C.prg r iv (i + C.P.L - 1) _)
  else
    let s := C.prg r iv (i + C.P.L - 1) (4 * C.P.lam)
    let sd := s.extractLsb' 0 C.P.lam
    (sd, (C.leafHash uh sd (s.extractLsb' C.P.lam _)).setWidth _)

/-- Expand every internal node not marked in `S`, from the root down. -/
def expandTree (iv : BitVec 128) (S : Nat → Bool) (k : Array C.Key) : Array C.Key :=
  (List.range (C.P.L - 1)).foldl (init := k) fun k α =>
    if S α then k else
      let s := C.prg (k.getD α 0) iv α (2 * C.P.lam)
      (k.setIfInBounds (2 * α + 1) (s.extractLsb' 0 _)).setIfInBounds (2 * α + 2)
        (s.extractLsb' C.P.lam _)

def noKeys : Array C.Key := Array.replicate (2 * C.P.L - 1) 0

/-- `a` is `b` or an ancestor of `b`. -/
def isAnc (a b : Nat) : Bool :=
  if b = a then true else if b < a then false else isAnc a ((b - 1) / 2)
termination_by b
decreasing_by omega

/-- `Δ_i` (Fig. 5.7), from the first `n_Δ` bits of `chall₃`. -/
def idx (δ : C.Chal) (i : Nat) : Nat := (δ.extractLsb' (C.P.lo i) (C.P.d i)).toNat

/-- The marked nodes: the leaves `(i, Δ_i)` and their ancestors. -/
def hidden (δ : C.Chal) (α : Nat) : Bool :=
  (List.range C.P.tau).any fun i => isAnc α (C.P.pos i (C.idx δ i))

/-- The unmarked children of marked nodes, in the order of the opening. -/
def revealed (δ : C.Chal) : List Nat :=
  (List.range (C.P.L - 1)).reverse.filterMap fun i =>
    if C.hidden δ (2 * i + 1) != C.hidden δ (2 * i + 2) then
      some (2 * i + 1 + (C.hidden δ (2 * i + 1)).toNat)
    else none

/-- `chall₃` ends in `w_grind` zero bits. -/
def grindOk (ch3 : C.Key) : Bool := ch3.extractLsb' C.P.nD C.P.w == 0

/-- The signer accepts `chall₃` (Fig. 8.2 line 26; Fig. 5.4 line 16: `n_h − 2τ + 1 ≤ T_open`). -/
def admissible (ch3 : C.Key) : Bool :=
  C.grindOk ch3 &&
    ((List.range (2 * C.P.L - 1)).countP (C.hidden (ch3.setWidth _)) + 1 ≤ C.P.Topen + 2 * C.P.tau)

/-- `com = H₁(h₀ ‖ … ‖ h_{τ-1})`, `h_i = H₁(com_{i,0} ‖ …)`. -/
def hashComs (coms : List (List C.Com)) : Prog C.O C.Mu :=
  (mapList (fun l => C.hash .H1 (bitsL l) (2 * C.P.lam)) coms).bind fun hs => C.hash .H1 (bitsL hs) _

/-- Seeds and commitments of all leaves, vector by vector, from the node keys. -/
def leaves (uh : BitVec (3 * C.P.lam)) (iv : BitVec 128) (k : Array C.Key) : List (List (C.Key × C.Com)) :=
  (List.range C.P.tau).map fun i =>
    (List.range (C.P.N i)).map fun j => C.leafCommit uh iv i (k.getD (C.P.pos i j) 0)

/-- The node keys known from an opening; keys of marked nodes are junk and never used. -/
def openedKeys (iv : BitVec 128) (δ : C.Chal) (nodes : List C.Key) : Array C.Key :=
  C.expandTree iv (C.hidden δ)
    (((C.revealed δ).zip nodes).foldl (init := C.noKeys) fun k an => k.setIfInBounds an.1 an.2)

/-- The leaf commitments, with the hidden ones taken from the opening. -/
def openedComs (δ : C.Chal) (hid : Vector C.Com C.P.tau) (lv : List (List (C.Key × C.Com))) :
    List (List C.Com) :=
  lv.zipIdx.map fun (l, i) => (l.map (·.2)).set (C.idx δ i) (hid.getD i 0)

/-! ## VOLE (Figs. 5.6, 6.2, 6.3) -/

def stream (iv : BitVec 128) (i : Nat) (sd : C.Key) : C.Stream := C.prg sd iv (i + 2 ^ 31) _

def streams (iv : BitVec 128) (lv : List (List (C.Key × C.Com))) : List (List C.Stream) :=
  lv.zipIdx.map fun (l, i) => l.map fun sc => C.stream iv i sc.1

/-- One level of `ConvertToVOLE`: sums of pairs, and the sum of the odd entries. -/
def halve {n : Nat} : List (BitVec n) → List (BitVec n) × BitVec n
  | a :: b :: r => let h := halve r; ((a ^^^ b) :: h.1, b ^^^ h.2)
  | _ => ([], 0)

/-- `ConvertToVOLE` on expanded seeds: `(u, [v₀, …, v_{d-1}])`. -/
def convert {n : Nat} : Nat → List (BitVec n) → BitVec n × List (BitVec n)
  | 0, r => (r.headD 0, [])
  | d + 1, r => let h := halve r; let c := convert d h.1; (c.1, h.2 :: c.2)

def toCols (l : List C.Stream) : C.Cols := let a := l.toArray; Vector.ofFn fun j => a.getD j 0

/-- Concatenate one `d_i`-bit value per block. -/
def concatBlocks (f : Nat → Nat) : C.Chal :=
  bvOfFn _ fun j => (f (C.P.blk j)).testBit (j - C.P.lo (C.P.blk j))

/-- Row `r` of the matrix with the given columns. -/
def row (Y : C.Cols) (r : Nat) : C.Chal := bvOfFn _ fun j => (Y.getD j 0).getLsbD r

/-- `r̃_{m,0} ‖ … ‖ r̃_{m,τ-1}` -/
def treeShare (Y : C.Cols) (m : Nat) : C.Chal :=
  let r := (List.range C.P.tau).map fun i =>
    pmod (xorNat (C.P.d i) fun t => C.idx (C.row Y (C.P.ell + m * C.P.d 0 + t)) i <<< t) (C.T.Mi i)
  C.concatBlocks fun i => r.getD i 0

/-- Witness rows lifted to the field. -/
def liftRows (Y : C.Cols) : Vector C.K C.P.ell := Vector.ofFn fun j => ⟨matVec C.T.Wcrt (C.row Y j)⟩

/-- Mask shares from the tree shares and the gate shares `g m`. -/
def maskShares (Y : C.Cols) (g : Nat → BitVec C.P.nmult) : Vector C.K 10 :=
  Vector.ofFn fun m => ⟨matVec C.T.Wtree (C.treeShare Y m) ^^^ matVec C.T.Wgate (g m)⟩

/-- The gate labels `L_e`. -/
def labels (Y : C.Cols) : List C.Key :=
  let a := Y.map (·.setWidth C.P.lam)
  C.T.G.toList.map (matVec a)

def h5Input (iv : BitVec 128) (e : Nat) (lab : C.Key) : Bits :=
  toBits iv ++ toBits (BitVec.ofNat 32 e) ++ toBits lab

def h5 (iv : BitVec 128) (e : Nat) (lab : C.Key) : Prog C.O (BitVec 10) :=
  C.hash .H5 (C.h5Input iv e lab) 10

/-- Bit `m` of each of the gate hashes. -/
def gateRow (h : List (BitVec 10)) (m : Nat) : BitVec C.P.nmult :=
  let a := h.toArray; bvOfFn _ fun e => (a.getD e 0).getLsbD m

/-- The signer's values that do not depend on `H₅` (Fig. 6.2 lines 2–14). -/
structure Pre (C : Ctx) where
  u : BitVec C.P.ell
  c : Vector (BitVec C.P.ell) (C.P.tau - 1)
  ubar : Vector C.K 10
  Y : C.Cols

def signerPre (R : List (List C.Stream)) (uhi : BitVec (10 * C.P.w)) : Pre C :=
  let cv := R.zipIdx.map fun (l, i) => convert (C.P.d i) l
  let us := cv.map (·.1)
  let u : BitVec C.P.ell := (us.getD 0 0).setWidth _
  { u := u
    c := Vector.ofFn fun i => u ^^^ (us.getD (i + 1) 0).setWidth _
    ubar := Vector.ofFn fun m =>
      let ulow := C.concatBlocks fun i =>
        ((us.getD i 0).extractLsb' (C.P.ell + m * C.P.d 0) (C.P.d i)).toNat
      ⟨matVec C.T.Wcrt ulow ^^^
        BitVec.ofNat _ (clmul C.T.Mtree (uhi.extractLsb' (m * C.P.w) C.P.w).toNat)⟩
    Y := C.toCols (cv.flatMap (·.2)) }

/-- `c_mult` from the two gate hashes (Fig. 6.2 line 26). -/
def cmultOf (ubar : Vector C.K 10) (h0 h1 : List (BitVec 10)) : Vector (BitVec C.P.nmult) 10 :=
  Vector.ofFn fun m => C.gateRow h0 m ^^^ C.gateRow h1 m ^^^
    bvOfFn _ fun e => dot (C.T.F.getD e 0) (ubar[m]).val

/-- The verifier's corrected columns (Fig. 6.3 lines 6–12). Entry `Δ_i` of `R_i` is not used. -/
def verifierCols (δ : C.Chal) (c : Vector (BitVec C.P.ell) (C.P.tau - 1)) (R : List (List C.Stream)) :
    C.Cols :=
  C.toCols <| (R.zipIdx.map fun (l, i) =>
    let a := l.toArray
    let q := (convert (C.P.d i) ((List.range (C.P.N i)).map fun j =>
      if j = 0 then 0 else a.getD (j ^^^ C.idx δ i) 0)).2
    q.zipIdx.map fun (qb, b) =>
      if 1 ≤ i ∧ (C.idx δ i).testBit b then qb ^^^ (c.getD (i - 1) 0).setWidth _ else qb).flatten

/-- `γ = (G[e] · Δ')_e` -/
def gamma (δ : C.Chal) : BitVec C.P.nmult := bvOfFn _ fun e => dot (C.T.G.getD e 0) δ

def delta (δ : C.Chal) : C.K := ⟨matVec C.T.Wcrt δ⟩

/-- The verifier's mask shares `q̄` (Fig. 6.3 lines 27–30). -/
def verifierMasks (δ : C.Chal) (cmult : Vector (BitVec C.P.nmult) 10) (Y : C.Cols)
    (h : List (BitVec 10)) : Vector C.K 10 :=
  C.maskShares Y fun m => C.gateRow h m ^^^ (C.gamma δ &&& cmult.getD m 0)

/-! ## Universal hashes (Fig. 4.4) -/

/-- `Σ s^{n-1-i} x[i]` -/
def horner {n : Nat} (s : GF n) (x : List (GF n)) : GF n := x.foldl (fun acc a => acc * s + a) 0

def voleHash (ch : C.Ch1) (x : Vector C.K C.P.ell) (m : Vector C.K 10) : Vector C.K 4 :=
  let f (i : Nat) : C.K := ⟨ch.extractLsb' (i * C.P.lam) _⟩
  let s (j : Nat) : C.K :=
    if j < 4 then f (4 + j) else ⟨(ch.extractLsb' (8 * C.P.lam) 64).setWidth _⟩
  let x0 := x.toList ++ m.toList.take 6
  let y0 := horner (s 0) x0
  Vector.ofFn fun j => f j * y0 + horner (s (j + 1)) x0 + m.getD (6 + j) 0

def zkHash (ch : C.Ch2) (x0 : List C.K) (x1 : C.K) : C.K :=
  let f (i : Nat) : C.K := ⟨ch.extractLsb' (i * C.P.lam) _⟩
  let t : C.K := ⟨(ch.extractLsb' (3 * C.P.lam) 64).setWidth _⟩
  f 0 * horner (f 2) x0 + f 1 * horner t x0 + x1

/-! ## QuickSilver (Fig. 7.19) -/

def bitsToField (u : BitVec C.P.ell) : Vector C.K C.P.ell := Vector.ofFn fun i => .ofBool (u.getLsbD i)

/-- `(ã₀, …, ã₆)` -/
def owfProve (pk : PK C.P) (w : BitVec C.P.ell) (V : Vector C.K C.P.ell) (ubar vbar : Vector C.K 10)
    (ch2 : C.Ch2) : Vector C.K 7 :=
  let z := C.cons (signerAlg _) pk (Vector.ofFn fun i => [V[i], .ofBool (w.getLsbD i)])
  Vector.ofFn fun j => C.zkHash ch2 (z.map (·.getD j 0))
    ((if j.val = 0 then 0 else ubar.getD (j - 1) 0) + (if j.val = 6 then 0 else vbar.getD j 0))

/-- `ã₀` -/
def owfVerify (pk : PK C.P) (d : BitVec C.P.ell) (Q : Vector C.K C.P.ell) (qbar : Vector C.K 10)
    (ch2 : C.Ch2) (Δ : C.K) (a : Vector C.K 6) : C.K :=
  let z := C.cons (verifierAlg Δ) pk (Vector.ofFn fun i => (Q[i] + .ofBool (d.getLsbD i) * Δ, 1))
  let qstar := (List.range 6).foldl (fun acc j => acc + qbar.getD j 0 * Δ ^ j) 0
  (List.range 6).foldl (fun acc j => acc + a.getD j 0 * Δ ^ (j + 1)) (C.zkHash ch2 (z.map (·.1)) qstar)

/-! ## Hash inputs -/

def z0 (pk : PK C.P) (msg : Bits) : Bits := toBits pk.x ++ toBits pk.y ++ msg
def skPrefix (x : BitVec C.P.nx) : Bits := if C.skWithX then toBits x else []
def zH3 (x : BitVec C.P.nx) (k : C.Key) (mu : C.Mu) (rho : C.Key) : Bits :=
  C.skPrefix x ++ toBits k ++ toBits mu ++ toBits rho
def zH4 (ivpre : BitVec 128) (mu : C.Mu) : Bits := toBits ivpre ++ toBits mu
def z1 (mu com : C.Mu) (c : Vector (BitVec C.P.ell) (C.P.tau - 1))
    (cmult : Vector (BitVec C.P.nmult) 10) (ivpre : BitVec 128) : Bits :=
  toBits mu ++ toBits com ++ bitsL c.toList ++ bitsL cmult.toList ++ toBits ivpre
def z2 (ch1 : C.Ch1) (ut vt : Vector C.K 4) (d : BitVec C.P.ell) : Bits :=
  toBits ch1 ++ bitsK ut.toList ++ bitsK vt.toList ++ toBits d
def z3 (ch2 : C.Ch2) (a : List C.K) (ctr : BitVec 32) : Bits := toBits ch2 ++ bitsK a ++ toBits ctr

/-! ## KeyGen, Sign, Verify (Figs. 8.1–8.3) -/

/-- `k[0] ∧ k[1] = 0` and `F_x(k) = y`. -/
def validKey (pk : PK C.P) (k : C.Key) : Bool :=
  !(k.getLsbD 0 && k.getLsbD 1) && C.owf pk.x k == pk.y

/-- `k` is uniform among the keys whose two low bits are not both 1. -/
def keyGen {S : Sig} : Prog S (C.Key × PK C.P) :=
  .unif 2 fun t => (bits (C.P.lam - 2)).bind fun hi => (bits C.P.nx).bind fun x =>
    let k : C.Key := BitVec.ofNat _ (4 * hi.toNat + t.val)
    .pure (k, ⟨x, C.owf x k⟩)

/-- The grinding loop: `fuel` counters are left, `ctr` is the next one. -/
def grind (ch2 : C.Ch2) (a : List C.K) : (fuel ctr : Nat) → Prog C.O (Option (C.Key × BitVec 32))
  | 0, _ => .pure none
  | fuel + 1, ctr =>
    (C.hash .H23 (C.z3 ch2 a (BitVec.ofNat 32 ctr)) C.P.lam).bind fun ch3 =>
      if C.admissible ch3 then .pure (some (ch3, BitVec.ofNat 32 ctr)) else grind ch2 a fuel (ctr + 1)

def sign (k : C.Key) (pk : PK C.P) (msg : Bits) (rho : C.Key) : Prog C.O (Option (Signature C.P)) := do
  let mu ← C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)
  let t ← C.hash .H3 (C.zH3 pk.x k mu rho) (C.P.lam + 128)
  let r : C.Key := t.extractLsb' 0 _
  let ivpre : BitVec 128 := t.extractLsb' C.P.lam _
  let iv ← C.hash .H4 (C.zH4 ivpre mu) 128
  let uh ← C.uhash iv
  let keys := C.expandTree iv (fun _ => false) (C.noKeys.setIfInBounds 0 r)
  let lv := C.leaves uh iv keys
  let com ← C.hashComs (lv.map (·.map (·.2)))
  let pre := C.signerPre (C.streams iv lv) (C.prg r iv (2 ^ 31 - 1) _)
  let hs ← mapList (fun (le : C.Key × Nat) => do
      let h0 ← C.h5 iv le.2 le.1
      let h1 ← C.h5 iv le.2 (le.1 ^^^ pre.u.setWidth _)
      pure (h0, h1)) (C.labels pre.Y).zipIdx
  let cmult := C.cmultOf pre.ubar (hs.map (·.1)) (hs.map (·.2))
  let vbar := C.maskShares pre.Y (C.gateRow (hs.map (·.1)))
  let V := C.liftRows pre.Y
  let ch1 ← C.hash .H21 (C.z1 mu com pre.c cmult ivpre) _
  let ut := C.voleHash ch1 (C.bitsToField pre.u) pre.ubar
  let vt := C.voleHash ch1 V vbar
  let w := C.ext pk.x k
  let d := w ^^^ pre.u
  let ch2 ← C.hash .H22 (C.z2 ch1 ut vt d) _
  let a := C.owfProve pk w V pre.ubar vbar ch2
  match ← C.grind ch2 a.toList (2 ^ 32) 0 with
  | none => pure none
  | some (ch3, ctr) =>
    let δ : C.Chal := ch3.setWidth _
    let opened := (C.revealed δ).map fun α => keys.getD α 0
    pure (some
      { c := pre.c, cmult := cmult, ut := ut, d := d
        a := Vector.ofFn fun j => a.getD (j + 1) 0
        coms := Vector.ofFn fun i => ((lv.getD i []).getD (C.idx δ i) (0, 0)).2
        nodes := Vector.ofFn fun t => opened.getD t 0
        ch3 := ch3, ivpre := ivpre, ctr := ctr })

/-- The opening has enough keys, and zeros after them (Fig. 5.5 lines 15–21). -/
def openingOk (δ : C.Chal) (nodes : List C.Key) : Bool :=
  (C.revealed δ).length ≤ nodes.length && (nodes.drop (C.revealed δ).length).all (· == 0)

/-- What the verifier reconstructs from an opening. -/
structure Recon (C : Ctx) where
  com : C.Mu
  Q : Vector C.K C.P.ell
  qbar : Vector C.K 10
  labels : List C.Key

/-- `VOLEReconstruct` after its checks (Fig. 5.5 lines 22–37, Fig. 6.3 lines 6–32). -/
def reconstruct (iv : BitVec 128) (uh : BitVec (3 * C.P.lam)) (δ : C.Chal)
    (coms : Vector C.Com C.P.tau) (nodes : List C.Key) (c : Vector (BitVec C.P.ell) (C.P.tau - 1))
    (cmult : Vector (BitVec C.P.nmult) 10) : Prog C.O (Recon C) := do
  let lv := C.leaves uh iv (C.openedKeys iv δ nodes)
  let com ← C.hashComs (C.openedComs δ coms lv)
  let Y := C.verifierCols δ c (C.streams iv lv)
  let h ← mapList (fun (le : C.Key × Nat) => C.h5 iv le.2 le.1) (C.labels Y).zipIdx
  pure ⟨com, C.liftRows Y, C.verifierMasks δ cmult Y h, C.labels Y⟩

/-- `D = Q̃ + Δ · ũ` -/
def dTilde (ch1 : C.Ch1) (rc : Recon C) (Δ : C.K) (ut : Vector C.K 4) : Vector C.K 4 :=
  let qt := C.voleHash ch1 rc.Q rc.qbar
  Vector.ofFn fun j => qt[j] + Δ * ut[j]

def verify (pk : PK C.P) (msg : Bits) (σ : Signature C.P) : Prog C.O Bool := do
  let mu ← C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)
  let iv ← C.hash .H4 (C.zH4 σ.ivpre mu) 128
  let δ : C.Chal := σ.ch3.setWidth _
  if !C.grindOk σ.ch3 then pure false else
  let uh ← C.uhash iv
  if !C.openingOk δ σ.nodes.toList then pure false else
  let rc ← C.reconstruct iv uh δ σ.coms σ.nodes.toList σ.c σ.cmult
  let ch1 ← C.hash .H21 (C.z1 mu rc.com σ.c σ.cmult σ.ivpre) _
  let ch2 ← C.hash .H22 (C.z2 ch1 σ.ut (C.dTilde ch1 rc (C.delta δ) σ.ut) σ.d) _
  let a0 := C.owfVerify pk σ.d rc.Q rc.qbar ch2 (C.delta δ) σ.a
  let ch3 ← C.hash .H23 (C.z3 ch2 (a0 :: σ.a.toList) σ.ctr) C.P.lam
  pure (ch3 == σ.ch3)

end Ctx
end Faest
