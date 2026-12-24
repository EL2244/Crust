import Faest.Spec.Wire
/-!
# FAEST′ (`fig:scheme` of the paper)

Throughout `Potluck/`, the paper is *Potluck: Threshold Signatures from FAEST*, and the specification is that of FAEST v3.0.

Every component is that of FAEST v3 in `Faest/Spec/Scheme.lean`. A name with a prime replaces the v3
definition of the same name. The changes are marked C1, C2, C3.
-/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable (C : Ctx)

/-- Two bytes: 1, then the row (1 to 12) of the parameter set in Table 3.2 of the specification. -/
def vid : BitVec 16 :=
  BitVec.ofNat 16 (1 + 256 * ((if C.P.em then 6 else 0) + (C.P.lam - 128) / 32 + if C.P.k ≤ 8 then 2 else 1))

/-- `lbl = H_lbl(vid ‖ pk)` -/
def label (pk : PK C.P) : Prog C.O C.Mu :=
  C.hash .Hlbl (toBits C.vid ++ toBits pk.x ++ toBits pk.y) (2 * C.P.lam)

/-- `μ = H₂⁰(pk ‖ msg)`, as in v3. -/
def digest (pk : PK C.P) (msg : Bits) : Prog C.O C.Mu := C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)

/-- The two halves of `μ`, as field elements. -/
def mu0 (mu : C.Mu) : C.K := ⟨mu.extractLsb' 0 _⟩
def mu1 (mu : C.Mu) : C.K := ⟨mu.extractLsb' C.P.lam _⟩

/-- C2: the input of the last hash contains `μ`. -/
def z3' (ch2 : C.Ch2) (a : List C.K) (mu : C.Mu) (ctr : BitVec 32) : Bits :=
  toBits ch2 ++ bitsK a ++ toBits mu ++ toBits ctr

/-- C3: add `μ` to `a₁ ‖ a₂` in `(a₁, …, a₆)`. -/
def addMu (mu : C.Mu) (a : Vector C.K 6) : Vector C.K 6 :=
  #v[a[0] + C.mu0 mu, a[1] + C.mu1 mu, a[2], a[3], a[4], a[5]]

/-- The public part of a presignature. `ch2` is a hash of the other fields. -/
structure Pub (C : Ctx) where
  ivpre : BitVec 128
  /-- the commitments of all leaves -/
  coms : List (List C.Com)
  c : Vector (BitVec C.P.ell) (C.P.tau - 1)
  cmult : Vector (BitVec C.P.nmult) 10
  d : BitVec C.P.ell
  ut : Vector C.K 4
  vt : Vector C.K 4
  ch2 : C.Ch2

structure Presig (C : Ctx) where
  pub : Pub C
  /-- `a₀ … a₆` -/
  a : Vector C.K 7
  /-- the keys of the tree nodes -/
  keys : Array C.Key

/-- The part of v3's `sign` between `H₃` and the grinding loop, with `lbl` in the place of `μ` (C1). -/
def preSign (k : C.Key) (pk : PK C.P) (r : C.Key) (ivpre : BitVec 128) : Prog C.O (Presig C) := do
  let lbl ← C.label pk
  let iv ← C.hash .H4 (C.zH4 ivpre lbl) 128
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
  let ch1 ← C.hash .H21 (C.z1 lbl com pre.c cmult ivpre) _
  let ut := C.voleHash ch1 (C.bitsToField pre.u) pre.ubar
  let vt := C.voleHash ch1 V vbar
  let w := C.ext pk.x k
  let d := w ^^^ pre.u
  let ch2 ← C.hash .H22 (C.z2 ch1 ut vt d) _
  pure { pub := ⟨ivpre, lv.map (·.map (·.2)), pre.c, cmult, d, ut, vt, ch2⟩
         a := C.owfProve pk w V pre.ubar vbar ch2, keys := keys }

/-- `preSign` on uniform coins. -/
def freshPresig (k : C.Key) (pk : PK C.P) : Prog C.O (Presig C) := do
  let r ← bits C.P.lam
  let ivpre ← bits 128
  C.preSign k pk r ivpre

def grind' (ch2 : C.Ch2) (a : List C.K) (mu : C.Mu) :
    (fuel ctr : Nat) → Prog C.O (Option (C.Key × BitVec 32))
  | 0, _ => .pure none
  | fuel + 1, ctr =>
    (C.hash .H23 (C.z3' ch2 a mu (BitVec.ofNat 32 ctr)) C.P.lam).bind fun ch3 =>
      if C.admissible ch3 then .pure (some (ch3, BitVec.ofNat 32 ctr)) else grind' ch2 a mu fuel (ctr + 1)

/-- The first admissible challenge and its counter, if there is one. -/
def challenge (ch2 : C.Ch2) (a : Vector C.K 7) (mu : C.Mu) : Prog C.O (Option (C.Key × BitVec 32)) :=
  C.grind' ch2 a.toList mu (2 ^ 32) 0

/-- The signature, given the keys `opened` of the revealed nodes. -/
def assemble (pub : Pub C) (a : Vector C.K 7) (mu : C.Mu) (ch3 : C.Key) (ctr : BitVec 32)
    (opened : List C.Key) : Signature C.P :=
  { c := pub.c, cmult := pub.cmult, ut := pub.ut, d := pub.d
    a := C.addMu mu (Vector.ofFn fun j => a.getD (j + 1) 0)
    coms := Vector.ofFn fun i => (pub.coms.getD i []).getD (C.idx (ch3.setWidth _) i) 0
    nodes := Vector.ofFn fun t => opened.getD t 0
    ch3 := ch3, ivpre := pub.ivpre, ctr := ctr }

def finish (p : Presig C) (mu : C.Mu) : Prog C.O (Option (Signature C.P)) := do
  let found ← C.challenge p.pub.ch2 p.a mu
  pure (found.map fun (ch3, ctr) =>
    C.assemble p.pub p.a mu ch3 ctr ((C.revealed (ch3.setWidth _)).map fun α => p.keys.getD α 0))

def sign' (k : C.Key) (pk : PK C.P) (msg : Bits) (rho : C.Key) : Prog C.O (Option (Signature C.P)) := do
  let mu ← C.digest pk msg
  let rs ← C.hash .H3 (toBits C.vid ++ C.zH3 pk.x k mu rho) (3 * C.P.lam)
  let ivpre ← C.hash .H7 (toBits (rs.extractLsb' C.P.lam (2 * C.P.lam)) ++ toBits mu) 128
  let p ← C.preSign k pk (rs.extractLsb' 0 _) ivpre
  C.finish p mu

def verify' (pk : PK C.P) (msg : Bits) (σ : Signature C.P) : Prog C.O Bool := do
  let mu ← C.digest pk msg
  let lbl ← C.label pk
  let iv ← C.hash .H4 (C.zH4 σ.ivpre lbl) 128
  let δ : C.Chal := σ.ch3.setWidth _
  if !C.grindOk σ.ch3 then pure false else
  let uh ← C.uhash iv
  if !C.openingOk δ σ.nodes.toList then pure false else
  let rc ← C.reconstruct iv uh δ σ.coms σ.nodes.toList σ.c σ.cmult
  let ch1 ← C.hash .H21 (C.z1 lbl rc.com σ.c σ.cmult σ.ivpre) _
  let ch2 ← C.hash .H22 (C.z2 ch1 σ.ut (C.dTilde ch1 rc (C.delta δ) σ.ut) σ.d) _
  let a := C.addMu mu σ.a
  let a0 := C.owfVerify pk σ.d rc.Q rc.qbar ch2 (C.delta δ) a
  let ch3 ← C.hash .H23 (C.z3' ch2 (a0 :: a.toList) mu σ.ctr) C.P.lam
  pure (ch3 == σ.ch3)

def verifyBits' (pk : PK C.P) (msg s : Bits) : Prog C.O Bool :=
  match Signature.parse C.P s with
  | none => .pure false
  | some σ => C.verify' pk msg σ

end Ctx
end Faest
