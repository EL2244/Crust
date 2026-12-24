import FaestRefine.Spec.Statement
import TfCore.Basic
import Faest.Proof.Params
/-! The four parameter sets in one form, in which `λ` is the numeral 128, and how the crate holds each value. -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits

def domain : Tag → Nat
  | .H0 => 0 | .H1 => 1 | .H3 => 3 | .H4 => 4 | .H5 => 5 | .H7 => 7
  | .H20 => 8 | .H21 => 9 | .H22 => 10 | .H23 => 11 | .Hlbl => 12

/-- The first `n` bits of SHAKE128 of the input and the domain byte. -/
def xof (tag : Tag) (input : Bits) (n : Nat) : BitVec n :=
  ofBits n (Standards.Fips202.SHAKE128 (input ++ toBits (BitVec.ofNat 8 (domain tag))) n).toList

theorem shakeHash_eq (t x n) : Rep3.shakeHash n ⟨t, x⟩ = xof t x n := by cases t <;> rfl

abbrev K := GF 128
abbrev Bytes (n : Usize) := Std.Array U8 n

/-- `M` has these dimensions and entries. -/
structure Is (M : BitMatrix) (a b : Nat) (f : Nat → Nat → Bool) : Prop where
  rows : M.rows = a
  lanes : M.lanes = b
  entry : ∀ r < a, ∀ l < b, M.entry r l = f r l

/-- The rows of `M` are those of `v`. -/
abbrev Rows (M : BitMatrix) {n m : Nat} (v : Vector (BitVec n) m) : Prop := Is M m n fun r => (v.getD r 0).getLsbD
/-- The lanes of `M` are those of `v`. -/
abbrev Lanes (M : BitMatrix) {n m : Nat} (v : Vector (BitVec n) m) : Prop := Is M n m fun r l => (v.getD l 0).getLsbD r

abbrev shape (em : Bool) (ell tau w Topen : Nat) : Params := ⟨128, em, ell, tau, w, Topen, 312, 128, 128⟩

structure Env where
  em : Bool
  (ell tau w Topen : Nat)
  T : Tables (shape em ell tau w Topen)
  skWithX : Bool
  p : params.Params
  t : tables.Tables
  p_em : p.even_mansour = em
  p_ell : p.ell.val = ell
  p_tau : p.tau.val = tau
  p_w : p.w_grind.val = w
  p_open : p.t_open.val = Topen
  p_id : p.id.val = (if em then 6 else 0) + if tau = 17 then 2 else 1
  ell_eq : ell = if em then 640 else 960
  speed : tau = 11 ∧ w = 7 ∨ tau = 17 ∧ w = 8
  open_le : Topen ≤ 108
  tables : p.tables = ok t
  moduli : t.moduli.val.map (·.val) = tab tau T.Mi
  w_crt : Lanes t.w_crt T.Wcrt
  w_tree : Lanes t.w_tree T.Wtree
  w_gate : Lanes t.w_gate T.Wgate
  g : Rows t.g T.G
  w_mask : let nD := (shape em ell tau w Topen).nD
    Is t.w_mask 128 128 fun r l => (if l < nD then T.Wcrt.getD l 0 else .ofNat 128 (T.Mtree <<< (l - nD))).getLsbD r
  f : Rows t.f T.F
  deg : ∀ i < tau, 2 ^ (shape em ell tau w Topen).d i ≤ T.Mi i ∧ T.Mi i < 2 ^ ((shape em ell tau w Topen).d i + 1)

namespace Env
variable (E : Env)
abbrev P : Params := shape E.em E.ell E.tau E.w E.Topen
abbrev owf : OWF := ⟨128, E.em⟩
abbrev C : Ctx where
  P := E.P
  T := E.T
  E := aes _
  owf x k := ofBytes _ (E.owf.eval (bytesOf x) (bytesOf k))
  ext x k := ofBytes _ (E.owf.extend (bytesOf x) (bytesOf k))
  cons A pk w := (mkZK A).allConstraints E.owf w (bytesOf pk.x) (bytesOf pk.y)
  skWithX := E.skWithX
/-- The place of the first leaf of vector `i` when leaves are listed vector by vector. -/
def first (i : Nat) : Nat := (i + min i E.P.tau1) * 2 ^ (E.P.k - 1)
/-- The number of blocks in a stream. -/
def blocks : Nat := if E.em then 6 else 9
end Env
variable (E : Env)

/-- The bytes encode `x`. -/
abbrev Enc {n : Nat} (a : List U8) (x : BitVec n) : Prop := bits a = toBits x

structure KeyOf (k : keys.PublicKey) (pk : PK E.P) : Prop where
  params : k.scheme.params = E.p
  x : Enc k.x.val pk.x
  y : Enc k.y.val pk.y

/-- `δ` is the challenge without its grinding bits, which are zero. -/
structure ChalOf (c : challenge.Chall3) (δ : E.C.Chal) : Prop where
  params : c.params = E.p
  bits : c.bits.bv = δ.setWidth 128

structure OpeningOf (o : tree.Opening) (δ : E.C.Chal) (cs : Vector E.C.Com E.tau) (ns : List E.C.Key) : Prop where
  coms : bits o.hidden_commitments.val = bitsL cs.toList
  enough : (E.C.revealed δ).length ≤ ns.length
  nodes : o.nodes.val.map (·.val) = ns.take (E.C.revealed δ).length

/-- The coefficients `a₁ … a₆` that the verifier uses. -/
def unmask : params.Variant → E.C.Mu → Vector K 6 → Vector K 6
  | .V3, _, a => a
  | .Prime, mu, a => E.C.addMu mu a

structure SignatureOf (s : signature.Signature) (v : params.Variant) (mu : E.C.Mu) (σ : Signature E.P) : Prop where
  c : Rows s.c σ.c
  c_mult : Rows s.c_mult σ.cmult
  u_tilde : s.u_tilde.val = σ.ut.toList
  d : Rows s.d #v[σ.d]
  a : s.a.val = (unmask E v mu σ.a).toList
  opening : OpeningOf E s.opening (σ.ch3.setWidth _) σ.coms σ.nodes.toList
  chall3 : ChalOf E s.chall3 (σ.ch3.setWidth _)
  iv_pre : Enc s.iv_pre.val σ.ivpre
  ctr : s.ctr.bv = σ.ctr

/-- What `Ctx.uhash` gives. -/
def uhash (iv : BitVec 128) : BitVec (3 * 128) := if E.em then 0 else xof .H0 (toBits iv) _
/-- What `Ctx.hashComs` gives. -/
def hashComs (coms : List (List E.C.Com)) : E.C.Mu := xof .H1 (bitsL (coms.map fun l => xof .H1 (bitsL l) (2 * 128))) _
/-- What the calls of `H₅` give. -/
def gateHashes (iv : BitVec 128) (labels : List E.C.Key) : List (BitVec 10) :=
  labels.zipIdx.map fun le => xof .H5 (E.C.h5Input iv le.2 le.1) 10

/-- The seeds of the leaves `lv`, with zero at the hidden ones. -/
def SeedsOf (seeds : List K) (δ : E.C.Chal) (lv : List (List (E.C.Key × E.C.Com))) : Prop :=
  seeds.length = E.P.L ∧ ∀ i < E.tau, ∀ j < E.P.N i,
    (seeds.getD (E.first i + j) 0).val = if j = E.C.idx δ i then 0 else ((lv.getD i []).getD j (0, 0)).1

/-- The rows of `M` start with the columns `Y`. -/
structure ColsOf (M : BitMatrix) (Y : E.C.Cols) : Prop where
  rows : M.rows = E.P.nD
  lanes : M.lanes = 128 * E.blocks
  entry : ∀ j < E.P.nD, ∀ r < E.P.lhat, M.entry j r = (Y.getD j 0).getLsbD r

structure KeysOf (k : vole.Keys) (Δ : K) (Q : Vector K E.ell) (qbar : Vector K 10) : Prop where
  delta : k.delta = Δ
  q : k.q.val = Q.toList
  q_bar : k.q_bar.val = qbar.toList

end FaestRefine
