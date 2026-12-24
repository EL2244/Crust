import Honest.Stmt
import Honest.KBase
/-! The lockstep of the specification with the coordinator: parts of the coordinator, and the invariants. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable (o : Ops) (U : Setup)

section Parts
variable (hd : E2E.Head) (salt : Nat → Bytes) (n : Nat) (s : RS)
def formAt (R : Par) (n : Nat) (i : Place) : Form :=
  if n - 2 < inner R then runForm R (n - 2) i else postForm (grp R) (post R (n - 2 - inner R)) i
/-- The sums and the texts that the coordinator reads in round n. -/
def sumsOf (b : Place → Bytes) (j : Place) : Bytes :=
  if n = 2 then [] else if Speaks (U.par hd) n j then sumFor (fun i => peers U hd i n) b j else List.replicate 48 0
def textsOf (b : Place → Bytes) (i : Place) : Text :=
  if ¬ Speaks (U.par hd) n i then {} else (formAt (U.par hd) n i).read (if n = 2 then b i else
    inside o (fun i => peers U hd i n) b s.th false (if Goes (U.par hd) n i then 64 * (peers U hd i n).length else 0) i)
variable (t : Place → Text) (sum : Place → Bytes)
def histOf : List Msgs := if n - 2 < inner (U.par hd) then s.h ++ [fun i => (t i).m] else s.h
/-- The common part with the Word as the parties keep it, and as it is sent. -/
def comIn : Common := let R := U.par hd
  if n - 2 < inner R then com R (o.E.xa (rhoAt hd.kh)) s.cs (histOf U hd n s t) (side o U hd salt s.rid)
  else postCom (grp R) (post R (n - 2 - inner R)) fun i => (t i).m
def comOut : Common := if n - 2 < inner (U.par hd) ∧ (U.par hd).pk ∧ n - 2 = 1 then { comIn o U hd salt n s t with word := .salt (salt 1) }
  else comIn o U hd salt n s t
def prvOf (j : Place) : Priv := let R := U.par hd
  if ¬ Hears R n j then noPriv else if n - 2 < inner R then prv R s.cs (histOf U hd n s t) (side o U hd salt s.rid) j
  else postPrv (grp R) (dg R) (post R (n - 2 - inner R)) (fun i => (t i).m) j
def tagsOf (j i : Place) : Bytes := if Hears (U.par hd) n j then (t i).tag j else []
def listOf : List Y := (listed U hd n).map fun j => (o.ro (.key [] (.rcpt (.later (prvOf o U hd salt n s t j) (tagsOf U hd n t j)) (sum j)))).y
def gotOf (j : Place) : Got := (⟨⟨comOut o U hd salt n s t, prvOf o U hd salt n s t j⟩, tagsOf U hd n t j⟩, sum j, listOf o U hd salt n s t sum)
def nextRS : RS := let R := U.par hd; let rc := listOf o U hd salt n s t sum
  { s with th := pubH o (.view s.th { comOut o U hd salt n s t with aux := [rc] }), h := histOf U hd n s t
           cs := if n - 2 < inner R then s.cs ++ [{ comIn o U hd salt n s t with
             aux := if n - 2 = 0 then [s.rc, rc] else if R.kind = .reshare ∧ n - 2 = 4 then [] else [rc] }] else s.cs }
theorem coordinatorLater_eq (b : Place → Bytes) : coordinatorLater o U hd salt n s b =
    (nextRS o U hd salt n s (textsOf o U hd n s b) (sumsOf U hd n b), fun j =>
      ({ roots := decide (n - 2 = 1 ∧ (U.par hd).kind = .keygen), rc := 0 } : Plan).wire
        (gotOf o U hd salt n s (textsOf o U hd n s b) (sumsOf U hd n b) j)) := rfl
end Parts

variable (C : Crew)
/-- The premises on the parties: sound, two descriptions in a resharing, equal old keys at both ends of a pair, no error of the KEM. -/
structure Crew.Good : Prop where
  sound : C.Sound U
  apart : C.hd.kind = .reshare → C.hd.desc ≠ C.hd.newDesc
  paired : ∀ i ∈ (U.par C.hd).places, ∀ j ∈ (U.par C.hd).places, j ≠ i → j ∉ keyPlaces (U.par C.hd) i →
    (C.start o U i).2.pk j = (C.start o U j).2.pk i
  kem : ¬ KemErr o U C
/-- What round 1 fixes. -/
def Crew.seeds (i : Place) : List Bytes := ((session o U C 1).P i).seeds
def Crew.key (i : Place) : Vec := (C.start o U i).2.share
def Crew.rk (i : Place) : List (Place × Bytes) :=
  (partners (U.par C.hd) i).map fun j => (j, derive o (C.pk o U i j) (.run (C.rid o U) (lo i j) (hi i j)))
def Crew.strm (i : Place) : Strm := Spec.fetch o (U.par C.hd) i (C.rid o U) (C.pk o U i) (C.rk o U i)
def Crew.join (i : Place) : Join := ⟨fun _ => true, C.strm o U i, C.key o U i⟩
/-- The blocks for Gauss of place i, once they are drawn. -/
def Crew.blocks (i : Place) : Om := match C.hd.kind with
  | .keygen => omOf [o.ro (.key (derive o (C.start o U i).2.sv (.seed (session o U C 23).rs.th i 0)) .wide)]
  | .batch => omOf ((C.seeds o U i).zipIdx.map fun c => o.ro (.key c.1 (.dither (C.rid o U) (C.salt 0) i c.2)))
  | .reshare => zeroOm
/-- The randomness, the matrix and the side values of the run of the engine that the session follows. -/
def Crew.om : Om := let pl := (U.par C.hd).places
  (C.lanes o U,
   fun x => if x.2.2.1 ∈ pl then (C.strm o U x.2.2.1).q x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 else 0,
   fun y => (C.blocks o U y.1).2.2 y)
def Crew.mat : Mat := o.E.xa (rhoAt C.hd.kh)
def okAt (R : Par) (r : Nat) (j i : Place) : Bool := match R.lst r with
  | some ⟨some _, snd, rcv, _⟩ => decide (j ∈ rcv ∧ i ∈ snd ∧ i ≠ j)
  | _ => false
def Crew.side : Side :=
  ⟨(Hon.side o U C.hd C.salt (C.rid o U)).wd, fun r => ((session o U C (r + 2)).rs.cs.getD r .nil).aux, okAt (U.par C.hd)⟩
def Crew.play (r : Nat) : Play := E2E.Hon.play (U.par C.hd) (C.mat o) (C.om o U) (C.key o U) (C.side o U) r
def Crew.msg (r : Nat) : Msgs := E2E.Hon.msg (U.par C.hd) (C.mat o) (C.om o U) (C.key o U) (C.side o U) r
def Crew.Passes : Prop := E2E.Hon.Passes (U.par C.hd) (C.mat o) (C.om o U) (C.key o U) (C.side o U)
/-- Reply number r passes at each place that takes it. -/
def Crew.PassAt (r : Nat) : Prop := let R := U.par C.hd; ∀ i, i ∈ R.places → r < R.stop i →
  let x := ((C.play o U (r + 1)).tr i).getD r .nil
  R.Form i r x ∧ (∀ L, R.lst r = some L → i ∈ L.snd → x.com.ents i = (R.send (vw (C.om o U) i) (C.key o U i) i ((C.play o U r).tr i)).ent) ∧
    R.test (C.play o U r).cs x.com
def strip (m : Msg) : Msg := { m with seeds := [] }
def strips (h : List Msgs) : List Msgs := h.map fun m i => strip (m i)

/-- The process at place i has sent its message of round n on th. -/
structure PartySlot (n : Nat) (th : Y) (i : Place) (P : SP) : Prop where
  hd : P.hd = C.hd
  name : P.name = C.name
  me : P.i = i
  party : P.p = partyAt C.hd i
  rid : P.rid = some (C.rid o U)
  pk : P.pk = C.pk o U i
  sv : P.sv = (C.start o U i).2.sv
  share : P.share = C.key o U i
  alive : P.dead = false
  round : P.round = n
  th : P.th = th
  phases : P.phases = []
/-- The answer a holds the text t, in the clear in round 2 and later under the seal. -/
def Sent (n : Nat) (a : RAns K) (P : SP) (t : Text) : Prop :=
  if n = 2 then ∃ rest, outOf a = t.enc ++ rest else let G := peers U P.hd P.i n
    a = sealed o P P.th false G (if Goes (U.par P.hd) n P.i then G else []) (t.m, t.tags) t.keys ∧ P.sk = sumKey o P P.th false G
/-- **The invariant** after m ≥ 1 replies: the messages of round m + 1 hold the texts T. -/
structure Step (m : Nat) (T : Place → Text) : Prop where
  pos : 1 ≤ m
  rid : (session o U C m).rs.rid = C.rid o U
  mute : ∀ i, ¬ Speaks (U.par C.hd) (m + 1) i → T i = {}
  partySlot : ∀ i, Speaks (U.par C.hd) (m + 1) i → PartySlot o U C (m + 1) (session o U C m).rs.th i ((session o U C m).P i) ∧
    Sent o U (m + 1) ((session o U C m).out i) ((session o U C m).P i) (T i) ∧ (formAt (U.par C.hd) (m + 1) i).Fits (T i)
/-- The sums that the coordinator hands on after m replies, the reply for j, and the coordinator after it. -/
def Crew.sums (m : Nat) (j : Place) : Bytes :=
  if m = 1 then [] else if Speaks (U.par C.hd) (m + 1) j then ((session o U C m).P j).sk else List.replicate 48 0
def Crew.got (m : Nat) (T : Place → Text) (j : Place) : Got := gotOf o U C.hd C.salt (m + 1) (session o U C m).rs T (C.sums o U m) j
def Crew.next (m : Nat) (T : Place → Text) : RS := nextRS o U C.hd C.salt (m + 1) (session o U C m).rs T (C.sums o U m)

/-- The text of the message that place i forms on r replies, at th. -/
def Crew.text (r : Nat) (P : SP) (i : Place) : Text := let R := U.par C.hd; let m := C.msg o U r i
  if ¬ Sends R r i then {} else
  { keys := if m.seeds = [] then [] else (audOf R (C.play o U r).cs).map fun c => (C.seeds o U i).getD c []
    m := strip m
    tags := match R.lst r with
      | some ⟨some nm, _, _, _⟩ => mkTags o P P.th ((runForm R r i).to.map fun j => (nm, j, m.ent))
      | _ => [] }
/-- After r + 1 replies the session follows the engine after r replies. -/
structure Follows (r : Nat) : Prop where
  step : Step o U C (r + 1) fun i => C.text o U r ((session o U C (r + 1)).P i) i
  cs : (session o U C (r + 1)).rs.cs = (C.play o U r).cs
  h : (session o U C (r + 1)).rs.h = strips (C.play o U r).h
  rc : (session o U C (r + 1)).rs.rc = (session o U C 1).rs.rc
  file : ∀ i, (session o U C (r + 1)).file i = none
  eng : ∀ i, Sends (U.par C.hd) r i → let P := (session o U C (r + 1)).P i
    P.cs = none ∧ P.t.join i = some (C.join o U i) ∧ P.t.tr i = (C.play o U r).tr i ∧ P.t.dead i = false ∧ P.rc = (session o U C 1).rs.rc ∧
    P.seeds = C.seeds o U i ∧ P.ω = if C.hd.kind = .batch ∧ r ≠ 0 then C.blocks o U i else zeroOm
/-- After the last reply of the engine each keeper has passed. -/
structure Done : Prop where
  rid : (session o U C (inner (U.par C.hd) + 1)).rs.rid = C.rid o U
  cs : (session o U C (inner (U.par C.hd) + 1)).rs.cs = (C.play o U (inner (U.par C.hd))).cs
  h : (session o U C (inner (U.par C.hd) + 1)).rs.h = strips (C.play o U (inner (U.par C.hd))).h
  pass : ∀ i ∈ grp (U.par C.hd), let R := U.par C.hd; let s := session o U C (inner R + 1); ∃ P : SP,
    PartySlot o U C (inner R + 1) s.rs.th i P ∧ P.cs = some s.rs.cs ∧ P.out = R.out (vw (C.om o U) i) i ((C.play o U (inner R)).tr i) ∧
    (C.hd.kind = .batch → P.ω = C.blocks o U i) ∧ (s.out i, s.P i, s.file i) = passed o U P s.rs.cs (R.conv (vw (C.om o U) i) i P.out)
end
end Threshold.Moulin.Hon
