import FaestRefine.Proof.Gives
import FaestRefine.Proof.TreeComplete
import Faest.Proof.TreeOpen
/-! What the Spec's signer gives with SHAKE128, and how the crate holds it. -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)

/-- The tree of the signer. -/
structure TreeOf (t : tree.Tree) (iv : BitVec 128) (r : E.C.Key) : Prop where
  nodes : nodeKeys t.nodes = E.C.fullKeys iv r
  size : t.nodes.val.length = 2 * E.P.L - 1
  leaves : LeavesOf E t.seeds t.leaf_commitments (E.flat (E.C.leafAt (uhash E iv) iv (E.C.fullKeys iv r)) E.tau)

structure CorrelationOf (c : vole.Correlation) (u : BitVec E.ell) (V : Vector K E.ell) (ubar vbar : Vector K 10) : Prop where
  u : Rows c.u #v[u]
  v : c.v.val = V.toList
  u_bar : c.u_bar.val = ubar.toList
  v_bar : c.v_bar.val = vbar.toList

def leavesOf (iv : BitVec 128) (r : E.C.Key) : List (List (E.C.Key × E.C.Com)) :=
  E.C.leaves (uhash E iv) iv (E.C.fullKeys iv r)
def preOf (iv : BitVec 128) (r : E.C.Key) (uhi : BitVec (10 * E.w)) : Pre E.C :=
  E.C.signerPre (E.C.streams iv (leavesOf E iv r)) uhi
/-- The hashes of the labels, and of the labels plus `u`. -/
def pads (iv : BitVec 128) (pre : Pre E.C) : List (BitVec 10) := gateHashes E iv (E.C.labels pre.Y)
def otherPads (iv : BitVec 128) (pre : Pre E.C) : List (BitVec 10) :=
  gateHashes E iv ((E.C.labels pre.Y).map (· ^^^ pre.u.setWidth 128))

/-- What `Ctx.preSign` gives, with the label `lbl`. -/
def presig (k : E.C.Key) (pk : PK E.P) (lbl : E.C.Mu) (r : E.C.Key) (ivpre : BitVec 128) : Presig E.C :=
  let iv := xof .H4 (E.C.zH4 ivpre lbl) 128
  let coms := (leavesOf E iv r).map (·.map (·.2))
  let pre := preOf E iv r (E.C.prg r iv (2 ^ 31 - 1) _)
  let cmult := E.C.cmultOf pre.ubar (pads E iv pre) (otherPads E iv pre)
  let vbar := E.C.maskShares pre.Y (E.C.gateRow (pads E iv pre))
  let V := E.C.liftRows pre.Y
  let ch1 := xof .H21 (E.C.z1 lbl (hashComs E coms) pre.c cmult ivpre) (8 * 128 + 64)
  let ut := E.C.voleHash ch1 (E.C.bitsToField pre.u) pre.ubar
  let vt := E.C.voleHash ch1 V vbar
  let w := E.C.ext pk.x k
  let d := w ^^^ pre.u
  let ch2 := xof .H22 (E.C.z2 ch1 ut vt d) (3 * 128 + 64)
  { pub := ⟨ivpre, coms, pre.c, cmult, d, ut, vt, ch2⟩, a := E.C.owfProve pk w V pre.ubar vbar ch2,
    keys := E.C.fullKeys iv r }

/-- The first admissible output among the `left` counters from `ctr` on. -/
def search (f : BitVec 32 → E.C.Key) : (left ctr : Nat) → Option (E.C.Key × BitVec 32)
  | 0, _ => none
  | left + 1, ctr => if E.C.admissible (f (.ofNat 32 ctr)) then some (f (.ofNat 32 ctr), .ofNat 32 ctr) else search f left (ctr + 1)

def lastHash (ch2 : E.C.Ch2) (a : List K) (mu : E.C.Mu) (v : params.Variant) (ctr : BitVec 32) : E.C.Key :=
  xof .H23 (lastInput E ch2 a mu ctr v) 128

def assemble (p : Presig E.C) (mu : E.C.Mu) (v : params.Variant) (ch3 : E.C.Key) (ctr : BitVec 32) : Signature E.P :=
  let opened := (E.C.revealed (ch3.setWidth _)).map fun α => p.keys.getD α 0
  { c := p.pub.c, cmult := p.pub.cmult, ut := p.pub.ut, d := p.pub.d
    a := unmask E v mu (Vector.ofFn fun j => p.a.getD (j + 1) 0)
    coms := Vector.ofFn fun i => (p.pub.coms.getD i []).getD (E.C.idx (ch3.setWidth _) i) 0
    nodes := Vector.ofFn fun t => opened.getD t 0
    ch3 := ch3, ivpre := p.pub.ivpre, ctr := ctr }

/-- The signature on the digest `mu` from the coins `r` and `ivpre`. -/
def signedWith (k : E.C.Key) (pk : PK E.P) (mu : E.C.Mu) (v : params.Variant) (r : E.C.Key) (ivpre : BitVec 128) :
    Option (Signature E.P) :=
  let p := presig E k pk (labelFor E pk mu v) r ivpre
  (search E (lastHash E p.pub.ch2 p.a.toList mu v) (2 ^ 32) 0).map fun x => assemble E p mu v x.1 x.2

/-- The root and `iv_pre`. -/
def coins (k : E.C.Key) (mu : E.C.Mu) (rho : E.C.Key) : params.Variant → E.C.Key × BitVec 128
  | .V3 => let t := xof .H3 (toBits k ++ toBits mu ++ toBits rho) (128 + 128); (t.extractLsb' 0 _, t.extractLsb' 128 _)
  | .Prime =>
    let t := xof .H3 (toBits E.C.vid ++ (toBits k ++ toBits mu ++ toBits rho)) (3 * 128)
    (t.extractLsb' 0 _, xof .H7 (toBits (t.extractLsb' 128 (2 * 128)) ++ toBits mu) 128)

def signed (k : E.C.Key) (pk : PK E.P) (msg : Bits) (rho : E.C.Key) (v : params.Variant) : Option (Signature E.P) :=
  let mu := xof .H20 (E.C.z0 pk msg) (2 * 128)
  signedWith E k pk mu v (coins E k mu rho v).1 (coins E k mu rho v).2

end FaestRefine
