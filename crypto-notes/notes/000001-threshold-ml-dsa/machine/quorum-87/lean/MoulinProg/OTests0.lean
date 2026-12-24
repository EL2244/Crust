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
  copy : ∀ n, n < 11 → rd pub (8736 + n) = rd hd n
  size : 108800 + 292896 + 420000 ≤ pub.size ∧ pub.size < 2 ^ 41
  bnd : Bnd pub 256
  rho : Has pub 1 (rhoBytes k.ρ)
  wpub : W4 pub (108800 + 30752) (2048 * P.hd.K) w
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
  ((evalH o.H (pickSeed o.E (o.E.xa k.ρ) μ ψ ((nonces I).map fun a m => w (2048 * a + m)).zipIdx)).mapM id).map flatP
def phPicks (P : SP) (k : Key) (w : Nat → Fq) (φ : RPhase) (x : RReply) : Option (List (Sig.NP Int)) := picksW o k w φ.μ (phOpen U P φ x) φ.I
def phEnds (P : SP) (k : Key) (w : Nat → Fq) (φ : RPhase) (x : RReply) : Prop := φ.r = 1 ∧ phPicks o U P k w φ x = none
def phTh (φ : RPhase) (x : RReply) : Y := pubH o (.view φ.th (bare x.x.com))
def vOf (P : SP) (V I : List Nat) (L : List (Sig.NP Int)) : E2E.Vec := form o.E P.out P.share.sec (.v P.st I (withKits I (kitsOf V I) L))
def opensOf (V I : List Nat) (vs : List FP) : List (Nat × FP) := (sides (kitsOf V I)).zip vs
def partySlotOf (P : SP) : PartySlot := (U.par P.hd).partySlot P.i
def shutOf (P : SP) (I : List Nat) (y : Shut) : Bytes := evalH o.H (shut P.out P.share.sec I y)
/-- The parts, the later ones under their keys; the encrypted responses, whole or cut to n bytes. -/
def partsOf (P : SP) (I : List Nat) (L : List (Nat × FP)) : Bytes :=
  encP (partOf (partySlotOf U P) P.out I L 0) ++ (tab ((nonces I).length - 1) fun j => shutOf o P I (.part (partySlotOf U P) L (j + 1))).flatten
def encRespsOf (P : SP) (I : List Nat) (L : List (Sig.NP Int)) (lk n : Nat) : Bytes :=
  L.zipIdx.flatMap fun y => if lk.testBit y.2 then shutOf o P I (.encResp y.2 y.1) else (shutOf o P I (.encResp y.2 y.1)).take n
def phMsg (P : SP) (V : List Nat) (k : Key) (w : Nat → Fq) (φ : RPhase) (x : RReply) (lk : Nat) : RAns K :=
  let L := (phPicks o U P k w φ x).getD []; let Z := opensOf V φ.I (phOpen U P φ x)
  if φ.r = 1 then .msg { ent := vOf o P V φ.I L } (tagsFor o U P (phTh o φ x) (.gv L) fun _ => vOf o P V φ.I L) []
  else .msg { ent := ⟨partOf (partySlotOf U P) P.out φ.I Z 0, []⟩ } [] ((shuts (partySlotOf U P) φ.I Z φ.picks).map fun y => RO.sent lk y (shutOf o P φ.I y))
def phAfter (P : SP) (V : List Nat) (k : Key) (w : Nat → Fq) (φ : RPhase) (x : RReply) : RPhase :=
  let L := (phPicks o U P k w φ x).getD []
  if φ.r = 1 then { φ with th := phTh o φ x, r := 2, sent := vOf o P V φ.I L, picks := L } else { φ with r := 3 }
def phNext (P : SP) (V : List Nat) (k : Key) (w : Nat → Fq) (t : Nat) (φ : RPhase) (x : RReply) (lk : Nat) : Spec.Res :=
  if phEnds o U P k w φ x then (.msg {} [] [], P, none)
  else (phMsg o U P V k w φ x lk, { P with phases := P.phases.set t (phAfter o U P V k w φ x) }, none)
/-- The verdict on a reply of the awaited form. -/
def PhGood (P : SP) (t : Nat) (φ : RPhase) (y : Got) : Prop :=
  Mine P t φ y ∧ FitV (P.at U).f (P.at U).G y.1.x.com.ents (phLen φ, 0) ∧
    2 * (P.at U).f ≤ ((P.at U).G.filter (checks o P φ.th (phName φ) (P.at U).G y.1.x.com.ents y.1.tags)).length
end
end Threshold.JPf
