import MoulinProg.OTags
import MoulinProg.OPick
import MoulinProg.OPhaseCode
import MoulinProg.OJudge
import Prog.Proof.Expand
/-! What a phase reads and writes. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
/-- What the procedures of a phase read of pub: hd is its copy of the parameters, k is the key, and w gives the commitments. -/
structure PCtx (U : Setup) (P : SP) (k : Key) (w : Nat → Fq) (pub hd : Vec) : Prop where
  par : Params (U.par P.hd) P.i hd
  ok : (U.par P.hd).Ok
  sorted : (U.par P.hd).places.Pairwise (· < ·)
  batch : P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).S
  copy : ∀ n, n < 11 → rd pub (6560 + n) = rd hd n
  size : 104704 + 219168 + 320000 ≤ pub.size ∧ pub.size < 2 ^ 41
  bnd : Bnd pub 256
  rho : Has pub 1 (rhoBytes k.ρ)
  wpub : W4 pub (104704 + 22560) (1536 * P.hd.K) w
/-- The challenges L stand at d, and nothing else has changed but their room. -/
structure Picked (d : Nat) (L : Option (List (Sig.NP Int))) (pub pub' : Vec) : Prop where
  size : pub'.size = pub.size ∧ Bnd pub' 256
  picks : ∀ l, L = some l → Has pub' d (l.flatMap encChal) ∧ ∀ c ∈ l, Tern c.coeff
  keep : ∀ z, z < d ∨ d + 1536 ≤ z → rd pub' z = rd pub z
noncomputable section
variable (o : Ops) (U : Setup)
/-- A phase on the reply x: the name of the tags, the opened values, the picks, and the step after the tests. -/
def phName (φ : RPhase) : Tn := if φ.r = 1 then .wListed else .gv φ.picks
def phLen (φ : RPhase) : Nat := if φ.r = 1 then 10 else φ.picks.length
def phOpen (P : SP) (φ : RPhase) (x : RReply) : List FP := (valV (P.at U).G x.x.com.ents (phLen φ, 0)).p
def seedOf (P : SP) (n : Nat) : E2E.Vec := ⟨tab 10 fun e => P.out.p (xb + 8192 * n + e), []⟩
def Mine (P : SP) (t : Nat) (φ : RPhase) (y : Got) : Prop :=
  if φ.r = 1 then y.1.x.com.ents P.i = seedOf P (phNo φ.I) ∧ y.2.1 = P.psk.getD t [] else y.1.x.com.ents P.i = φ.sent
def picksW (k : Key) (w : Nat → Fq) (μ : Y) (ψ : List FP) (I : List Nat) : Option (List (Sig.NP Int)) :=
  ((evalH o.H (pickSeed o.E (o.E.xa k.ρ) μ ψ ((nonces I).map fun a m => w (1536 * a + m)).zipIdx)).mapM id).map flatP
def phPicks (P : SP) (k : Key) (w : Nat → Fq) (φ : RPhase) (x : RReply) : Option (List (Sig.NP Int)) := picksW o k w φ.μ (phOpen U P φ x) φ.I
def phEnds (P : SP) (k : Key) (w : Nat → Fq) (φ : RPhase) (x : RReply) : Prop := φ.r = 1 ∧ phPicks o U P k w φ x = none
def phTh (φ : RPhase) (x : RReply) : Y := pubH o (.view φ.th (bare x.x.com))
def vOf (P : SP) (V I : List Nat) (L : List (Sig.NP Int)) : E2E.Vec := form o.E P.out P.share.sec (.v P.st I (withKits I (kitsOf V I) L))
def chalIxOf (P : SP) (V I : List Nat) (vs : List FP) : E2E.Vec :=
  form o.E P.out P.share.sec (.gate I (lag ptP (P.at U).G P.i 0) ((P.at U).G.idxOf P.i) (P.at U).G.length ((sides (kitsOf V I)).zip vs))
def encRespsOf (P : SP) (I : List Nat) (L : List (Sig.NP Int)) : List Bytes :=
  (locked (P.at U).f ((P.at U).G.idxOf P.i) (P.at U).G.length I L).map fun y =>
    evalH o.H (encRespProg (keyOf P.out (phNo I) y.2) (zShare P.out P.share.sec ((nonces I).getD (y.2 / 2) 0) y.1))
def phMsg (P : SP) (V : List Nat) (k : Key) (w : Nat → Fq) (φ : RPhase) (x : RReply) : RAns K :=
  let L := (phPicks o U P k w φ x).getD []
  if φ.r = 1 then .msg { ent := vOf o P V φ.I L } (tagsFor o U P (phTh o φ x) (.gv L) fun _ => vOf o P V φ.I L) []
  else .msg { sum := chalIxOf o U P V φ.I (phOpen U P φ x), encResps := encRespsOf o U P φ.I φ.picks } [] []
def phAfter (P : SP) (V : List Nat) (k : Key) (w : Nat → Fq) (φ : RPhase) (x : RReply) : RPhase :=
  let L := (phPicks o U P k w φ x).getD []
  if φ.r = 1 then { φ with th := phTh o φ x, r := φ.r + 1, sent := vOf o P V φ.I L, picks := L } else { φ with r := 3, sent := .nil }
def phNext (P : SP) (V : List Nat) (k : Key) (w : Nat → Fq) (t : Nat) (φ : RPhase) (x : RReply) : Spec.Res :=
  if phEnds o U P k w φ x then Spec.still { P with phases := P.phases.set t { φ with over := true } }
  else (phMsg o U P V k w φ x, { P with phases := P.phases.set t (phAfter o U P V k w φ x) }, none)
def phBad (P : SP) (φ : RPhase) (x : RReply) : List Place :=
  (P.at U).G.filter fun j => j ≠ P.i ∧ x.tags j ≠ tag o P φ.th (phName φ) j P.i j (x.x.com.ents j)
end
end Threshold.JPf
