import MoulinProg.ODef
import Moulin.Wiped
/-! The store of a process. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Classical
noncomputable section

def hdOf (pub : Vec) : Vec := slice pub 8736 608
def pxOf (pub : Vec) : Vec := slice pub 108800 (pub.size - 108800)
def ktOf (pub : Vec) : Vec := slice pub 1 8736
def ksOf (sec : Vec) : Vec := slice sec 0 85672
def sxOf (sec : Vec) : Vec := slice sec 85672 (sec.size - 85672)
/-- No call changes P or gets an answer. -/
def Over (U : Setup) (P : SP) : Prop := ∀ o e inp msg, call o U P e inp msg = still P

/-- What a start has tested. -/
structure Adm (W : Num → Com) (U : Setup) (P : SP) : Prop where
  com : U.com = fun d => cmtOf (comAt W d) d
  ok : (U.par P.hd).Ok
  me : P.i ∈ (U.par P.hd).places
  task : TaskOk P.hd
  who : P.p.1 < 2 ^ 64 ∧ P.i = (if P.hd.kind = .reshare ∧ P.p.1 = P.hd.newDesc then newId P.p.2 else oldId P.p.2)
  sorted : (U.par P.hd).places.Pairwise (· < ·)
  named : P.hd.kind ≠ .keygen → P.name.isSome ∧ P.hd.kh.isSome
  unnamed : P.hd.kind = .keygen → P.name = none ∧ P.hd.kh = none
  writes : (U.par P.hd).keeps P.i → Writes U W P
  share : P.hd.kind ≠ .keygen → P.i ∈ (U.par P.hd).S → P.share.Len (3968, 1792)
  desc : P.hd.kind = .batch → P.p.1 = P.hd.desc

variable {size plan first next : Lang.Proc} (E : Engine (fun _ => True) size plan first next) (W : Num → Com) (U : Setup) (o : Ops)
/-- Stores with parts of a and b bytes serve the task hd. -/
def room (hd : E2E.Head) (a b : Nat) : Prop :=
  let R := U.par hd
  108800 + 292896 + E.ep R + E.mx R + 420000 ≤ a ∧ a < 2 ^ 40 ∧ 85672 + outEnd R + E.es R + E.mx R + 420000 ≤ b ∧ b < 2 ^ 40
/-- The public part of a process that has not visibly ended. -/
structure Pub (P : SP) (pub sec : Vec) : Prop where
  adm : Adm W U P
  size : 108800 ≤ pub.size ∧ 85672 ≤ sec.size
  bnd : Bnd pub 256 ∧ Bnd sec 256
  hdr : Hdr (U.par P.hd) P.i (E.ep (U.par P.hd)) (E.es (U.par P.hd)) (E.mx (U.par P.hd)) (hdOf pub) (pxOf pub) (sxOf sec)
  task : Has pub 10912 (encTask P.hd P.name) ∧ word pub 9032 = (encTask P.hd P.name).length
  head : Has pub 9072 (head W (Fin.ofNat _ P.p.1) ++ [P.p.2.val])
  nonce : Has pub 9152 (bytesOf P.nonce)
  key : ∀ k, P.hd.kh = some k → (ktOf pub).toList = keyBytes k
/-- A live process: round and share. Keyed, from round 2 on: rid, th, pair keys, and from round 3 on the sum of the expected tags. -/
structure Live (P : SP) (pub sec : Vec) : Prop where
  alive : P.dead = false ∧ rd sec 1568 = 1
  round : rd pub 8745 = P.round
  share : P.hd.kind ≠ .keygen → P.i ∈ (U.par P.hd).S → W8 sec 46760 3968 P.share.sec.p ∧ W4 sec 78504 1792 P.share.sec.q
structure Keyed (P : SP) (rid : Y) (pub sec : Vec) : Prop where
  rid_eq : P.rid = some rid ∧ Has pub 9216 (bytesOf rid)
  th : Has pub 9280 (bytesOf P.th)
  pk : ∀ j ∈ (U.par P.hd).places, j ≠ P.i → pkAt (ksOf sec) j = P.pk j
  sk : 3 ≤ P.round → Has sec 1640 P.sk ∧ P.sk.length = 64
/-- The places from 17376 to 108800 and the counts of phases hold zeros until the batch is ready. -/
def Unready (pub : Vec) : Prop := rd pub 8747 = 0 ∧ rd pub 8748 = 0 ∧ ∀ n, 17376 ≤ n → n < 108800 → rd pub n = 0
/-- State 1: round 1 has left. The own ciphertexts stand in out, after the nonce. -/
structure Hello (P : SP) (pub sec : Vec) : Prop where
  fresh : P.rid = none ∧ P.cs = none ∧ P.t = .init ∧ P.ω = zeroOm ∧ P.round = 1 ∧ P.phases = [] ∧ P.key = none
  dk : ∃ seed, Octs 64 seed ∧ P.dk = (Kem.keyGen seed).2 ∧ Has pub 9344 (Kem.keyGen seed).1 ∧ Has sec 0 (P.dk.take 1536 ++ P.dk.drop 3136)
  sv : Has sec 1576 P.sv ∧ P.sv.length = 64
  cts : P.cts.map (·.1) = keyPlaces (U.par P.hd) P.i ∧ ∀ (n : Nat) x, P.cts[n]? = some x → x.2.1.length = 1568 ∧ x.2.2.length = 32 ∧
    Has pub (108800 + word pub 9008 + 64 + 1568 * n) x.2.1 ∧ Has sec (38568 + 32 * x.1.val) x.2.2
  pk : ∀ j ∈ (U.par P.hd).places, j ≠ P.i → j ∉ keyPlaces (U.par P.hd) P.i → pkAt (ksOf sec) j = P.pk j
  zero : (∀ n, n < word pub 9008 → rd (pxOf pub) n = 0) ∧ ∀ n, n < word pub 9024 → rd (sxOf sec) n = 0
/-- The key of a batch, as the engines take it. -/
def keyOr (P : SP) : Key := P.hd.kh.getD ⟨0, []⟩
/-- State 2: the run before its outputs. -/
structure Running (P : SP) (rid : Y) (J : Join) (pub sec : Vec) : Prop where
  state : P.cs = none ∧ P.t.dead P.i = false ∧ P.t.join P.i = some J ∧ J.link = (fun _ => true) ∧ J.key = P.share ∧ P.phases = [] ∧ P.key = none
  round : P.round = (P.t.tr P.i).length + 2 ∧ (P.t.tr P.i).length < (U.par P.hd).stop P.i
  keys : Keys o (U.par P.hd) P.i rid (view (alone (U.par P.hd) P.i).C P.ω P.i J).s P.share (hdOf pub) (ksOf sec)
  om : P.ω.1 = zeroOm.1 ∧ P.ω.2.1 = zeroOm.2.1
  rk : P.rk = (partners (U.par P.hd) P.i).map fun j => (j, rkAt (ksOf sec) j)
  seeds : P.seeds = (if P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).D then List.range (nPairs (U.par P.hd)) else []).map (seedAt (ksOf sec))
  sv : P.hd.kind = .keygen → Has sec 1576 P.sv ∧ P.sv.length = 64
  st : E.St o (U.par P.hd) P.i (view (alone (U.par P.hd) P.i).C P.ω P.i J).s P.share (keyOr P) (P.t.tr P.i) (pxOf pub) (sxOf sec)
  sent : let v := ((U.par P.hd).send (view (alone (U.par P.hd) P.i).C P.ω P.i J) P.share P.i (P.t.tr P.i)).ent
    Has (sxOf sec) 0 (body v) ∧ (body v).length ≤ 8192 ∧ word pub 9040 = v.p.length ∧ word pub 9048 = v.q.length
/-- State 3: the run keeps its outputs. -/
structure Kept3 (P : SP) (rid : Y) (cs : List Common) (pub sec : Vec) : Prop where
  post : Post o U P rid cs (pxOf pub) (sxOf sec) (ktOf pub)
  round : P.round = cs.length + 2 ∧ (P.hd.kind = .reshare → cs.length = 5) ∧ P.phases = []
  keeps : (U.par P.hd).keeps P.i ∧ P.t.dead P.i = false ∧ (P.t.tr P.i).length = (U.par P.hd).stop P.i
  sent : Has (sxOf sec) (holdAt (hdOf pub)) (body (ownOf U P cs.length)) ∧ (body (ownOf U P cs.length)).length ≤ holdLen (hdOf pub)
def State0 (P : SP) (pub sec : Vec) : Prop :=
  (0 < pub.size ∧ (rd pub 0 = 5 ∨ rd pub 0 = 6) ∧ Over U P) ∨ (Pub E W U P pub sec ∧
    ((rd pub 0 = 1 ∧ Live U P pub sec ∧ Unready pub ∧ Hello U P pub sec) ∨
    (rd pub 0 = 2 ∧ Live U P pub sec ∧ Unready pub ∧ ∃ rid J, Keyed U P rid pub sec ∧ Running E U o P rid J pub sec) ∨
    (rd pub 0 = 3 ∧ Live U P pub sec ∧ Unready pub ∧ ∃ rid cs, Keyed U P rid pub sec ∧ Kept3 U o P rid cs pub sec) ∨
    (rd pub 0 = 4 ∧ P.hd.kind = .batch ∧ (P.i ∈ (U.par P.hd).S ∧ P.round = (U.par P.hd).k + 10) ∧
      ((Live U P pub sec ∧ ∃ rid, Keyed U P rid pub sec ∧ Ready o U P rid pub sec 85672) ∨
        (P.dead = true ∧ rd sec 1568 = 0 ∧ ReadyPub U P pub)))))
def Nil (a : Vec) (x y : Nat) : Prop := ∀ n, x ≤ n → n < y → rd a n = 0
/-- Wiped, on arrays. -/
structure Clean (pub sec : Vec) : Prop where
  kem : rd pub 0 = 2 ∨ rd pub 0 = 3 ∨ rd pub 0 = 4 → Nil sec 0 1568 ∧ Nil sec 38568 46760
  run : rd pub 0 = 3 ∨ rd pub 0 = 4 → Nil sec 1576 1640 ∧ Nil sec 18088 38568 ∧ Nil sec (85672 + word pub 9016) (85672 + word pub 9024) ∧
    ∀ n, 375672 + word pub 9024 ≤ n → rd sec n = 0
  all : rd pub 0 = 5 ∨ rd pub 0 = 6 → ∀ n, rd sec n = 0
def State (P : SP) (pub sec : Vec) : Prop := State0 E W U o P pub sec ∧ Clean pub sec
theorem Clean.ended {pub sec : Vec} (h : rd pub 0 = 5 ∨ rd pub 0 = 6) (z : ∀ n, rd sec n = 0) : Clean pub sec :=
  ⟨fun c => by omega, fun c => by omega, fun _ => z⟩
theorem Clean.one {pub sec : Vec} (h : rd pub 0 = 1) : Clean pub sec := ⟨fun c => by omega, fun c => by omega, fun c => by omega⟩
/-- In state 4: the same words, and the same bytes in the erased ranges. -/
theorem Clean.keep {pub sec pub' sec' : Vec} (h : Clean pub sec) (s : rd pub 0 = 3 ∨ rd pub 0 = 4) (s' : rd pub' 0 = 3 ∨ rd pub' 0 = 4)
    (w : word pub' 9016 = word pub 9016 ∧ word pub' 9024 = word pub 9024)
    (k : ∀ n, n < 1568 ∨ (1576 ≤ n ∧ n < 1640) ∨ (18088 ≤ n ∧ n < 46760) ∨ (85672 + word pub 9016 ≤ n ∧ n < 85672 + word pub 9024) ∨
      375672 + word pub 9024 ≤ n → rd sec' n = rd sec n) : Clean pub' sec' := by
  have a := h.kem (by omega); have b := h.run s
  refine ⟨fun _ => ⟨fun n x y => ?_, fun n x y => ?_⟩, fun _ => ⟨fun n x y => ?_, fun n x y => ?_, fun n x y => ?_, fun n x => ?_⟩, fun c => by omega⟩
  · rw [k n (by omega)]; exact a.1 n x y
  · rw [k n (by omega)]; exact a.2 n x y
  · rw [k n (by omega)]; exact b.1 n x y
  · rw [k n (by omega)]; exact b.2.1 n x y
  · rw [w.1] at x; rw [w.2] at y; rw [k n (by omega)]; exact b.2.2.1 n x y
  · rw [w.2] at x; rw [k n (by omega)]; exact b.2.2.2 n x
def Rep : Option SP → Store → Prop
  | none, s => s.1.headD 0 = 0 ∧ Zero s.2 0 s.2.length
  | some P, s => State E W U o P s.1.toArray s.2.toArray
end
end Threshold.JPf
