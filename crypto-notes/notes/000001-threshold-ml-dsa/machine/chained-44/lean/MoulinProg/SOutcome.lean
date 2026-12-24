import MoulinProg.SCases
import MoulinProg.SSend
import MoulinProg.OPost
import MoulinProg.OReady
/-! What the tests on a reply leave for the rest of the step. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (W : Num → Com) (U : Setup) (o : Ops)
noncomputable section

/-- The form that P awaits, the name of the tags, and the flags. -/
def Awaits (P : SP) (st : Nat) (p : Plan) (pl nm fl hd : Vec) : Prop :=
  stepPlan U P = some p ∧ IsPlan p pl ∧ nm.size = 1 ∧ Bnd nm 256 ∧ fl.size = 2 ∧ p.rc = (listed U P.hd P.round).length ∧
  p.key = (if P.round = 2 then 0 else 48) ∧
  if st = 2 then rd fl 0 = 0 ∧ (sendersOf U P ≠ [] → nm.toList = encTn (nameOf U P) ∧ TnOk (nameOf U P)) ∧ (∀ j, p.tag j ↔ j ∈ sendersOf U P) ∧
    rd fl 1 = bit (∀ L, (U.par P.hd).lst (P.t.tr P.i).length = some L → P.i ∈ L.snd → (word hd 304, word hd 312) = p.ent P.i)
  else ∃ cs, P.cs = some cs ∧ rd fl 0 = bit (Spreads U P cs.length) ∧ rd fl 1 = 1 ∧ nm.toList = encTn (postName U P cs.length) ∧ p.roots = false ∧
    p.ent P.i = (if Spreads U P cs.length ∨ (P.hd.kind = .keygen ∧ cs.length = 22) then (0, 0) else postLen U P cs.length) ∧
    ∀ j, p.tag j ↔ ¬ (P.hd.kind = .keygen ∧ cs.length = 22) ∧ j ∈ (P.at U).G ∧ j ≠ P.i
/-- The step after which the batch is ready; the step that reports; the step that passes the commit point; the steps that write a stored share. -/
def Quiet (P : SP) (st : Nat) : Prop := st = 3 ∧ P.hd.kind = .batch ∧ P.round = (U.par P.hd).k + 10
def Reports (P : SP) (st : Nat) : Prop := st = 3 ∧ (P.hd.kind = .reshare ∨ P.round = 28)
def Passes (P : SP) (st : Nat) : Prop := st = 2 ∧ P.round = (U.par P.hd).stop P.i + 1 ∧ ¬ Spec.Leaves U P
def Files (P : SP) (st : Nat) : Prop := P.round = 27 ∨ (Passes U P st ∧ P.hd.kind = .reshare)
/-- Q is the process after a message in a run before its outputs. -/
def RunPart (Q : SP) (rid : Y) (hd ks px sx res : Vec) : Prop :=
  let R := U.par Q.hd; let tr := Q.t.tr Q.i
  ∃ J : Join, (Q.cs = none ∧ Q.t.dead Q.i = false ∧ Q.t.join Q.i = some J ∧ J.link = (fun _ => true) ∧ J.key = Q.share ∧ Q.phases = [] ∧ Q.key = none) ∧
    (Q.round = tr.length + 2 ∧ tr.length < R.stop Q.i) ∧ (Q.ω.1 = zeroOm.1 ∧ Q.ω.2.1 = zeroOm.2.1) ∧ Keys o R Q.i rid (view (alone R Q.i).C Q.ω Q.i J).s Q.share hd ks ∧
    eng.St o R Q.i (view (alone R Q.i).C Q.ω Q.i J).s Q.share (keyOr Q) tr px sx ∧
    let v := (R.send (view (alone R Q.i).C Q.ω Q.i J) Q.share Q.i tr).ent
    Has sx 0 (body v) ∧ (body v).length ≤ 8192 ∧ rd res 2 = v.p.length ∧ rd res 3 = v.q.length
/-- Q is the process after a message of a run that keeps its outputs. -/
def PostPart (Q : SP) (rid : Y) (file : Option File) (hd px sx kt : Vec) : Prop :=
  ∃ cs, Post o U Q rid cs px sx kt ∧ (Q.round = cs.length + 2 ∧ (Q.hd.kind = .reshare → cs.length = 5) ∧ Q.phases = []) ∧
    ((U.par Q.hd).keeps Q.i ∧ Q.t.dead Q.i = false ∧ (Q.t.tr Q.i).length = (U.par Q.hd).stop Q.i) ∧
    (Has sx (holdAt hd) (body (ownOf U Q cs.length)) ∧ (body (ownOf U Q cs.length)).length ≤ holdLen hd) ∧
    ∀ x, file = some x → kt.toList = keyBytes x.key ∧ x.name = Q.th ∧ FileOk W Q.p x ∧ Has sx (word hd 288 + 200000) (fileSec W Q.p x)
/-- Only these fields differ. -/
def Kin (P P' : SP) : Prop := P' = { P with
  cs := P'.cs, th := P'.th, sent := P'.sent, key := P'.key, st := P'.st, wh := P'.wh, unused := P'.unused, psk := P'.psk,
  ω := P'.ω, t := P'.t, out := P'.out }
/-- The step sends a sealed message. -/
def Seals (P : SP) (rid : Y) (st : Nat) (r : Res) (hd ks px sx kt res to : Vec) : Prop :=
  ∃ P' m keys file, r = emit o U P' m keys file ∧ Kin P P' ∧ Has hd 544 (bytesOf P'.th) ∧ (file.isSome ↔ Files U P st) ∧
    (res.size = 4 ∧ rd res 1 = (plain m keys).length ∧ rd res 2 < 2 ^ 32 ∧ rd res 3 < 2 ^ 32) ∧
    (Has sx (word hd 288 + (48 + 64 * rd to 3) * rd to 2) (plain m keys) ∧ (plain m keys).length ≤ eng.mx (U.par P.hd) + 170000 ∧
      (plain m keys).length ≤ 2 ^ 25 ∧ (file.isSome → (plain m keys).length ≤ 40000) ∧ (st = 3 → (plain m keys).length ≤ 170000)) ∧
    if Spec.Leaves U P then Over U r.2.1 ∧ file = none
    else if st = 3 ∨ Passes U P st then PostPart W U o r.2.1 rid file hd px sx kt else RunPart U o r.2.1 rid hd ks px sx res ∧ file = none
/-- v is the verdict on the reply whose result is r; pub, sec and hd held pub₀, sec₀ and hd₀ before. -/
structure Outcome (P : SP) (rid : Y) (st : Nat) (r : Res) (v : Nat) (pub₀ sec₀ pub sec hd kt res to : Vec) : Prop where
  size : pub.size = pub₀.size ∧ sec.size = sec₀.size
  bnd : Bnd pub 256 ∧ Bnd sec 256
  low : (∀ n, n < 100992 → rd pub n = rd pub₀ n) ∧ ∀ n, n < 67872 → rd sec n = rd sec₀ n
  hdr : Hdr (U.par P.hd) P.i (eng.ep (U.par P.hd)) (eng.es (U.par P.hd)) (eng.mx (U.par P.hd)) hd (pxOf pub) (sxOf sec)
  same : ∀ n, n < 544 → rd hd n = rd pub₀ (4384 + n)
  spare : st = 3 → Spares hd (sxOf sec₀) (sxOf sec)
  key : kt.size = 4384 ∧ Bnd kt 256 ∧ (P.hd.kind ≠ .keygen → kt = ktOf pub₀)
  peers : to.size = 4 ∧ rd to 0 + rd to 1 ≤ (U.par P.hd).places.length ∧
    peers U P.hd P.i (P.round + 1) = (span (U.par P.hd) (rd to 0) (rd to 1)).filter (· ≠ P.i) ∧
    rd to 2 = (peers U P.hd P.i (P.round + 1)).length ∧ rd to 2 ≤ 255 ∧ rd to 3 = bit (Spec.Leaves U P)
  complaint : 2 ≤ v → ∃ j : Place, v = 2 + j.val ∧ Stops U r (.complaint j)
  stop : v = 0 → Stops U r .quiet ∧ (Quiet U P st → r.2.1 = { P with dead := true } ∧ ∃ w, W4 (pxOf pub) 16416 (1024 * P.hd.K) w)
  ready : v = 1 → Quiet U P st → ∃ th, Has hd 544 (bytesOf th) ∧ Readies o U P rid th r (pxOf pub) (sxOf sec)
  report : v = 1 → Reports P st → ∃ k, r = (.report P.p.1 P.th k P.name, { P with dead := true }, none) ∧ (ktOf pub₀).toList = keyBytes k
  seals : v = 1 → ¬ Quiet U P st → ¬ Reports P st → Seals W U o P rid st r hd (ksOf sec₀) (pxOf pub) (sxOf sec) kt res to
end
end Threshold.JPf
