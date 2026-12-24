import Faest.QProof.Defs
import Faest.Proof.CtxOK
import Faest.Proof.Events
/-! The intermediate games of the QROM proof. All are for a fixed key pair. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable (C : Ctx)

/-- `sign` after `μ` and `t = (r, iv_pre)` are known; it also returns `chall₁`, `chall₂`. -/
def signRest (k : C.Key) (pk : PK C.P) (mu : C.Mu) (t : BitVec (C.P.lam + 128)) :
    Prog C.O (Option Bits × C.Ch1 × C.Ch2) := do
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
  | none => pure (none, ch1, ch2)
  | some (ch3, ctr) =>
    let δ : C.Chal := ch3.setWidth _
    let opened := (C.revealed δ).map fun α => keys.getD α 0
    pure (some (Signature.toBits
      { c := pre.c, cmult := cmult, ut := ut, d := d
        a := Vector.ofFn fun j => a.getD (j + 1) 0
        coms := Vector.ofFn fun i => ((lv.getD i []).getD (C.idx δ i) (0, 0)).2
        nodes := Vector.ofFn fun t => opened.getD t 0
        ch3 := ch3, ivpre := ivpre, ctr := ctr }), ch1, ch2)

/-- Query bounds for one adversary program. -/
def QBnd {d : Nat} {α : Type} (B : QProg C.WSig C.P.M d α) (q : Tag → Nat) (qs : Nat) : Prop :=
  (∀ t, B.AtMost (WQ.isRO t) (·.tag = t) (q t)) ∧ B.AtMost WQ.isSign (fun _ => false) qs

/-- Signed message, `μ`, `chall₁`, `chall₂`, output. -/
abbrev Log := List (Bits × C.Mu × C.Ch1 × C.Ch2 × Option Bits)

/-- The honest signer, with `t` taken from `getT μ`, logging its challenges. -/
def logOracles (getT : C.Mu → Prog C.O (BitVec (C.P.lam + 128))) (k : C.Key) (pk : PK C.P) :
    (q : WQ) → C.Log → Prog C.O (C.WSig.R q × C.Log)
  | .ro q, s => (ask (S := C.O) q).bind fun a => .pure (a, s)
  | .sign msg, s => (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)).bind fun mu => (getT mu).bind fun t =>
      (C.signRest k pk mu t).bind fun r => .pure (r.1, (msg, mu, r.2.1, r.2.2, r.1) :: s)

/-- No two different signed messages share `μ`. -/
def noClash (s : C.Log) : Bool := s.all fun r => s.all fun r' => r.1 == r'.1 || r.2.1 != r'.2.1

variable {d : Nat} {α : Type}

def logGame (getT : C.Mu → Prog C.O (BitVec (C.P.lam + 128))) (strict : Bool) (k : C.Key) (pk : PK C.P)
    (B : QProg C.WSig C.P.M d α) (fin : α → C.View → Prog C.O Bool) : QProg C.O C.P.M d Bool :=
  (B.simulate (C.logOracles getT k pk) (fun _ _ => none) []).bind fun r => .ofProg
    ((fin r.1 (r.2.map (·.2))).bind fun ok => .pure (ok && (!strict || C.noClash r.2)))

def realT (rho : Prog C.O C.Key) (k : C.Key) (pk : PK C.P) (mu : C.Mu) :
    Prog C.O (BitVec (C.P.lam + 128)) :=
  rho.bind fun ρ => C.hash .H3 (C.zH3 pk.x k mu ρ) _

/-- G0c: the real signer, with the final test `fin` and no clash of `μ`. -/
def G0c (rho : Prog C.O C.Key) (k : C.Key) (pk : PK C.P) (B : QProg C.WSig C.P.M d α) (fin) :=
  C.logGame (C.realT rho k pk) true k pk B fin

/-- G1: fresh `(r, iv_pre)`. -/
def G1 (k : C.Key) (pk : PK C.P) (B : QProg C.WSig C.P.M d α) (fin) :=
  C.logGame (fun _ => bits _) false k pk B fin

/-- The tree distinguisher for a fixed key. -/
def treeGame (k : C.Key) (pk : PK C.P) (B : QProg C.WSig C.P.M d α) (fin : α → C.View → Prog C.O Bool) :
    QProg C.TreeSig C.P.M d Bool :=
  C.qSimRun (fun q => ask (S := C.TreeSig) (.ro q)) (C.override fun _ => false) pk
    (fun mu δ ch1 ch2 => (ask (S := C.TreeSig) (.tree mu δ)).bind fun o =>
      .pure (C.qTreeBody k pk mu δ ch1 ch2 o)) B fin

/-- G2: programmed challenges. -/
def G2 (k : C.Key) (pk : PK C.P) (B : QProg C.WSig C.P.M d α) (fin) := (C.treeGame k pk B fin).lift C.treeReal
/-- G3: random hidden expansions. -/
def G3 (k : C.Key) (pk : PK C.P) (B : QProg C.WSig C.P.M d α) (fin) := (C.treeGame k pk B fin).lift C.treeIdeal

/-- As `qTreeBody` on an ideal tree, with fresh answers programmed at the hidden labels. -/
def body4 (k : C.Key) (pk : PK C.P) (mu : C.Mu) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) :
    Prog C.O (Transcript C × C.Gate) := do
  let ivpre ← bits 128
  let nodes ← vec (bits C.P.lam) (C.revealed δ).length
  let uhi ← bits (10 * C.P.w)
  let coms ← vec (bits C.P.ncom) C.P.tau
  let hid ← vec (bits C.P.lhat) C.P.tau
  let tail ← vec (bits C.P.M) C.P.nmult
  let iv ← C.hash .H4 (C.zH4 ivpre mu) 128
  let uh ← C.uhash iv
  let lv := C.leaves uh iv (C.openedKeys iv δ nodes.toList)
  let com ← C.hashComs (C.openedComs δ coms lv)
  let R := (C.streams iv lv).zipIdx.map fun (l, i) => l.set (C.idx δ i) (hid.getD i 0)
  let pre := C.signerPre R uhi
  let known := (C.labels pre.Y).zipIdx.map fun (l, e) =>
    if (C.gamma δ).getLsbD e then l ^^^ pre.u.setWidth _ else l
  let hs ← mapList (fun (le : C.Key × Nat) => do
      let h ← C.h5 iv le.2 le.1
      let ζ : BitVec 10 := (tail.getD le.2 0).setWidth 10
      pure (if (C.gamma δ).getLsbD le.2 then (ζ, h) else (h, ζ))) known.zipIdx
  let vbar := C.maskShares pre.Y (C.gateRow (hs.map (·.1)))
  let V := C.liftRows pre.Y
  let w := C.ext pk.x k
  let a := C.owfProve pk w V pre.ubar vbar ch2
  pure ({ ivpre := ivpre, iv := iv, com := com, c := pre.c
          cmult := C.cmultOf pre.ubar (hs.map (·.1)) (hs.map (·.2))
          ut := C.voleHash ch1 (C.bitsToField pre.u) pre.ubar, vt := C.voleHash ch1 V vbar
          d := w ^^^ pre.u, a0 := a[0], a := Vector.ofFn fun j => a.getD (j + 1) 0
          coms := coms, nodes := nodes.toList, labels := known },
        fun e _ => tail.getD e 0)

/-- G4: programmed hidden labels. -/
def G4 (k : C.Key) (pk : PK C.P) (B : QProg C.WSig C.P.M d α) (fin : α → C.View → Prog C.O Bool) :
    QProg C.O C.P.M d Bool :=
  C.qSimRun (ask (S := C.O)) (C.override (· == k)) pk
    (fun mu δ ch1 ch2 => .pure (C.body4 k pk mu δ ch1 ch2)) B fin

open Classical in
/-- `fin` accepts and the forgery opens an ambiguous leaf. -/
noncomputable def finAmb (fin : C.Final (Bits × Bits)) (pk : PK C.P) (r : Bits × Bits) (v : C.View) :
    Prog C.O Bool := do
  let ok ← fin pk r v
  let σ := Signature.read C.P r.2
  let mu ← C.hash .H20 (C.z0 pk r.1) (2 * C.P.lam)
  let iv ← C.hash .H4 (C.zH4 σ.ivpre mu) 128
  let uh ← C.uhash iv
  pure (ok && decide (∃ i j, i < C.P.tau ∧ j < C.P.N i ∧ j ≠ C.idx (σ.ch3.setWidth _) i ∧ ∃ r' : C.Key,
    let r := (C.openedKeys iv (σ.ch3.setWidth _) σ.nodes.toList).getD (C.P.pos i j) 0
    (C.leafCommit uh iv i r').2 = (C.leafCommit uh iv i r).2 ∧
      (C.leafCommit uh iv i r').1 ≠ (C.leafCommit uh iv i r).1))

/-- The simulated game without key tests. -/
abbrev G6 (pk : PK C.P) (B : QProg C.WSig C.P.M d α) (fin : α → C.View → Prog C.O Bool) :=
  C.qSimGame (C.override fun _ => false) pk B fin

end Ctx
end Faest
