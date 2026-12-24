import Potluck.Spec.PreGame
import Faest.Spec.QPRP
/-!
# A presignature in which part of the tree is random

This is the hybrid that shows, from PRP security of AES alone, that `a` cannot be predicted from `pub`. The
*marked* keys are those of the first two leaves of each group, their ancestors and (except in FAEST-EM) the
seeds of these leaves. A reader need only check that `markedPresig` is efficient.
-/
namespace Faest
open Prog hiding pure bind

/-! Each key has a *place*: tree node `α` has place `α`, and the seed of leaf `α` has place `α + L`. -/
namespace Params
variable (P : Params)

def placeParent (p : Nat) : Nat := if p < 2 * P.L - 1 then (p - 1) / 2 else p - P.L

/-- The group of a leaf or of its seed. -/
def placeGroup (p : Nat) : Nat :=
  let x := (if p < 2 * P.L - 1 then p else p - P.L) - (P.L - 1)
  if x < P.tau * 2 ^ (P.k - 1) then x % P.tau else (x - P.tau * 2 ^ (P.k - 1)) % P.tau1

/-- The tweak for the children of a node, or for the seed and commitment of a leaf. -/
def mainTweak (p : Nat) : Nat := if p < P.L - 1 then p else P.placeGroup p + P.L - 1
/-- The tweak for the root's `u_hi`, or for the stream of a leaf. -/
def sideTweak (p : Nat) : Nat := if p < P.L - 1 then 2 ^ 31 - 1 else P.placeGroup p + 2 ^ 31

/-- The place of the key that gives the stream of leaf `(i, j)`. -/
def streamPlace (i j : Nat) : Nat := if P.em then P.pos i j else P.pos i j + P.L

/-- The marked places, level by level from the root. -/
def marked : List Nat :=
  ((List.range (P.L.log2 + 1)).reverse.flatMap fun h =>
    List.range' (P.L / 2 ^ h - 1) ((P.L + 2 * P.tau - 1) / 2 ^ h - P.L / 2 ^ h + 1))
  ++ if P.em then [] else List.range' (2 * P.L - 1) (2 * P.tau)

end Params

namespace Ctx
variable (C : Ctx)

/-- A property of the CRT tables that is assumed beside `TablesOK`. The regenerated tables have it (`Tables.lean`). -/
def WtreeInjective : Prop := ∀ x y : C.Chal, matVec C.T.Wtree x = matVec C.T.Wtree y → x = y

def nMarked : Nat := C.P.marked.length

/-- What a key expands to: `λ + 3λ` bits under its main tweak, and a stream under its side tweak. -/
abbrev KeyOut := C.Key × BitVec (3 * C.P.lam) × C.Stream

/-- For a leaf of FAEST (not FAEST-EM) the first part is the seed, and the second becomes the commitment. -/
def keyOut (uh : BitVec (3 * C.P.lam)) (p : Nat) (s : BitVec (4 * C.P.lam)) (side : C.Stream) : C.KeyOut :=
  let x := s.extractLsb' 0 C.P.lam
  let y := s.extractLsb' C.P.lam (3 * C.P.lam)
  (x, if C.P.em ∨ p < C.P.L - 1 then y else C.leafHash uh x y, side)

def expandKey (iv : BitVec 128) (uh : BitVec (3 * C.P.lam)) (p : Nat) (key : C.Key) : C.KeyOut :=
  C.keyOut uh p (C.prg key iv (C.P.mainTweak p) _) (C.prg key iv (C.P.sideTweak p) _)

/-- The key at place `p`, from the expansion of its parent. -/
def keyFrom (p : Nat) (o : C.KeyOut) : C.Key := if p < 2 * C.P.L - 1 ∧ p % 2 = 0 then o.2.1.setWidth _ else o.1

/-- The expansion at place `p` of the tree with root `r`, when those at the places `R` are taken from `f`. It walks
up one path of the tree; a table would compute each expansion once. -/
def outAt (iv : BitVec 128) (uh : BitVec (3 * C.P.lam)) (r : C.Key) (R : List Nat) (f : Nat → C.KeyOut) (p : Nat) :
    C.KeyOut :=
  if p ∈ R then f p else C.expandKey iv uh p
    (if C.P.placeParent p < p then C.keyFrom p (outAt iv uh r R f (C.P.placeParent p)) else r)

/-- The leaf commitments, the streams and `u_hi`. -/
abbrev LeafData := List (List C.Com) × List (List C.Stream) × BitVec (10 * C.P.w)

def leafData (out : Nat → C.KeyOut) : C.LeafData :=
  ((List.range C.P.tau).map fun i => (List.range (C.P.N i)).map fun j =>
      let o := out (C.P.pos i j)
      if C.P.em then (o.2.1 ++ o.1).setWidth _ else o.2.1.setWidth _,
   (List.range C.P.tau).map fun i => (List.range (C.P.N i)).map fun j => (out (C.P.streamPlace i j)).2.2,
   (out 0).2.2.setWidth _)

/-- `preSign` after the tree. -/
def presigFrom (k : C.Key) (pk : PK C.P) (lbl : C.Mu) (ivpre iv : BitVec 128) (x : C.LeafData) :
    Prog C.O (C.Pub × Vector C.K 7) := do
  let com ← C.hashComs x.1
  let pre := C.signerPre x.2.1 x.2.2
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
  pure (⟨ivpre, x.1, pre.c, cmult, d, ut, vt, ch2⟩, C.owfProve pk w V pre.ubar vbar ch2)

def prpRO (q : Query) : Prog C.QPrpSig C.Ans := ask (S := C.QPrpSig) (.ro q)

def randomKeyOut {S : Sig} : Prog S C.KeyOut := do pure (← bits _, ← bits _, ← bits _)

/-- The marked keys before number `J` have uniform expansions, and key number `J` is that of the PRP oracle. -/
def markedPresig (J : Nat) (k : C.Key) (pk : PK C.P) : Prog C.QPrpSig (C.Pub × Vector C.K 7) := do
  let ivpre ← bits 128
  let lbl ← (C.label pk).lift C.prpRO
  let iv ← (C.hash .H4 (C.zH4 ivpre lbl) 128).lift C.prpRO
  let uh ← (C.uhash iv).lift C.prpRO
  let p := C.P.marked.getD J 0
  let blocks ← mapList (fun tj => ask (S := C.QPrpSig) (.prp (ivAdd iv tj.1 tj.2)))
    (prgSet (C.P.mainTweak p) (4 * C.P.lam) ++ prgSet (C.P.sideTweak p) C.P.lhat)
  Prog.lift C.prpRO do
    let r ← bits C.P.lam
    let f ← vec C.randomKeyOut (3 * C.P.L)
    C.presigFrom k pk lbl ivpre iv <| C.leafData <| C.outAt iv uh r (C.P.marked.take (J + 1)) fun q =>
      if q = p then C.keyOut uh p (join _ 0 blocks) (join _ (nblk (4 * C.P.lam)) blocks) else f.getD q (0, 0, 0)

end Ctx
end Faest
