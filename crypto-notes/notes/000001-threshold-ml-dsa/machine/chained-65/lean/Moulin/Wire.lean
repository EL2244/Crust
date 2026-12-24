import Moulin.Spec
import Moulin.Game
import Prog.Proof.Rep
/-! Replies, tasks and stored shares as bytes; the calls of a process; what a call reveals; the tie between the three hash functions and the
oracles of the specification. -/
namespace Threshold.Moulin.Spec
open E2E E2E.RO Fields MM Classical
open MM.Share (groups)
noncomputable section

/-- The form of a reply: lengths of all parts, the kind and length of the Word, the senders of tags, the length of the sum of tags and
of the list. If roots is set, the Sum travels as the roots below P/2 of its values. -/
structure Plan where
  sum : Nat × Nat := (0, 0)
  roots : Bool := false
  ent : Place → Nat × Nat := fun _ => (0, 0)
  word : Nat × Nat := (0, 0)
  plain : Place → Nat × Nat := fun _ => (0, 0)
  kept : Place → Nat × Nat := fun _ => (0, 0)
  sym : Place → Nat × Nat := fun _ => (0, 0)
  gS : Nat := 0
  gW : Nat × Nat := (0, 0)
  tag : Place → Prop := fun _ => False
  key : Nat := 48
  rc : Nat
def wordForm : Word → Nat × Nat → Prop
  | .none, n => n = (0, 0)
  | .salt b, n => n = (1, 64) ∧ Octs 64 b
  | .wrnd w, n => n = (2, w.length)
  | .vals o, n => n = (3, o.length)
  | _, _ => False
abbrev Got := RReply × Bytes × List Y
def Plan.Fits (pl : Plan) (y : Got) : Prop :=
  let c := y.1.x.com; let v := y.1.x.prv
  c.sum.Len pl.sum ∧ (pl.roots → ∀ z ∈ c.sum.p, LK.NzSquare z) ∧ wordForm c.word pl.word ∧ c.aux = [] ∧
  (∀ j, (c.ents j).Len (pl.ent j) ∧ (v.plain j).Len (pl.plain j) ∧ (v.kept j).Len (pl.kept j) ∧ (v.sym j).Len (pl.sym j) ∧ v.ok j = false ∧
    if pl.tag j then Octs 32 (y.1.tags j) else y.1.tags j = []) ∧
  v.gS.length = pl.gS ∧ v.gW.Len pl.gW ∧ Octs pl.key y.2.1 ∧ y.2.2.length = pl.rc
def Plan.wire (pl : Plan) (y : Got) : Bytes :=
  let c := y.1.x.com
  encC (if pl.roots then { c with sum := ⟨c.sum.p.map LK.lowRoot, c.sum.q⟩ } else c) ++ encR y.1.x.prv y.1.tags ++ y.2.1 ++ flatY y.2.2
def Plan.read (pl : Plan) (b : Bytes) : Option Got := if h : ∃ y, pl.Fits y ∧ pl.wire y = b then some (choose h) else none

variable (o : Ops) (U : Setup)
def on (G : List Place) (n : Nat × Nat) (j : Place) : Nat × Nat := if j ∈ G then n else (0, 0)
def echoPlan (P : SP) (n : Nat × Nat) (key rc : Nat) : Plan :=
  { ent := on (P.at U).G n, tag := fun j => j ∈ (P.at U).G ∧ j ≠ P.i, key := key, rc := rc }
def spreadPlan (P : SP) (n : Nat × Nat) (key rc : Nat) : Plan :=
  { sym := on ((P.at U).G.filter (· ≠ P.i)) n, tag := fun j => j ∈ (P.at U).G ∧ j ≠ P.i, key := key, rc := rc }
def wordPlan (R : Par) (r : Nat) : Nat × Nat :=
  if R.kind ≠ .batch then (0, 0) else if r ≤ 1 then (1, 64) else if r = 5 then (2, 1536 * R.K)
  else if r = 9 then (3, 248 * R.task.G * R.kap) else (0, 0)
def piecePlan (R : Par) (i : Place) (r : Nat) (kept : Bool) (j : Place) : Nat × Nat :=
  if r = 0 ∧ ¬ R.pk ∧ R.Sends kept j i then (ndeal (R.cntP kept) R.wd, ndeal (R.cntQ kept) R.wd) else (0, 0)
/-- The reply to the message that place i formed on r replies. -/
def runPlan (R : Par) (i : Place) (r rc : Nat) : Plan where
  sum := R.sumLen r
  roots := decide (r = 1 ∧ R.kind ≠ .reshare ∧ ¬ R.pk)
  ent j := match R.lst r with | some L => on L.snd (L.len j) j | none => (0, 0)
  word := wordPlan R r
  plain := piecePlan R i r false
  kept := piecePlan R i r true
  gS := if R.pk then (R.gLen i (r + 2)).1 else 0
  gW := if R.pk then (R.gLen i (r + 2)).2 else (0, 0)
  tag j := ∃ L, R.lst r = some L ∧ L.nm.isSome ∧ i ∈ L.rcv ∧ j ∈ L.snd ∧ j ≠ i
  key := if r = 0 then 0 else 48
  rc := rc
/-- The reply that P waits for, if any. -/
def stepPlan (P : SP) : Option Plan :=
  let R := U.par P.hd; let rc := (listed U P.hd P.round).length; let f := (P.at U).f
  match P.rid, P.cs with
  | none, _ => none
  | some _, none => if P.t.dead P.i ∨ R.stop P.i ≤ (P.t.tr P.i).length then none else some (runPlan R P.i (P.t.tr P.i).length rc)
  | some _, some cs => match P.hd.kind with
    | .keygen => some (if cs.length = 22 then { sum := (2865, 2865), rc := rc } else if cs.length = 23 then echoPlan U P (12, 0) 48 rc
        else if cs.length = 24 then spreadPlan U P (0, groups f 1536) 48 rc
        else if cs.length = 25 then echoPlan U P (51, groups f 1536 + 49) 48 rc else echoPlan U P (0, 0) 48 rc)
    | .batch => if cs.length = R.k + 7 then some (spreadPlan U P (groups f 2816, groups f (1536 * P.hd.K)) 48 rc)
        else if cs.length = R.k + 8 then some (echoPlan U P (groups f 2816, groups f (1536 * P.hd.K)) 48 rc) else none
    | .reshare => some (echoPlan U P (0, 0) 48 rc)
def phasePlan (P : SP) (φ : RPhase) : Plan := if φ.r = 1 then echoPlan U P (10, 0) 48 0 else echoPlan U P (φ.picks.length, 0) 0 0
/-- Items take two bytes, and a key of ten values 45. -/
def codesOf (b : Bytes) : List Nat := tab (b.length / 2) fun k => b.getD (2 * k) 0 + 256 * b.getD (2 * k + 1) 0
def keyRead (b : Bytes) : Option (List FP) := if h : ∃ x : List FP, x.length = 10 ∧ encP x = b then some (choose h) else none

def yAt (b : Bytes) (o : Nat) : Y := fun k => Fin.ofNat 256 (b.getD (o + k) 0)
def cut (b : Bytes) (o n : Nat) : Bytes := (b.drop o).take n
/-- A call on a process. The reply to round 1 holds the nonces, the ciphertexts and the list; any other string ends the process. Other
strings that are not of the awaited form change nothing. The first byte of a reply in a phase is the number of the phase, and the
second byte of a key is its challenge. -/
def call (P : SP) (e : Entry) (inp msg : Bytes) : Res :=
  let pl := (U.par P.hd).places; let n := pl.length; let c := P.cts.length
  if P.dead then still P else match e with
  | .first => if P.rid.isSome then still P else if inp.length ≠ 128 * n + 1088 * c then refuse P else
      first o U P (fun j => yAt inp (64 * pl.idxOf j)) (fun j => cut inp (64 * n + 1088 * (P.cts.map (·.1)).idxOf j) 1088)
        (tab n fun k => yAt inp (64 * n + 1088 * c + 64 * k))
  | .step => match (stepPlan U P).bind (·.read inp) with
    | some y => reply o U P y.1 y.2.1 y.2.2
    | none => still P
  | .begin => match P.rid, P.cs, P.hd.kh, P.name with
    | some _, some cs, some k, some _ => if inp.length % 2 = 0 then begin o U P cs k (codesOf inp) msg else still P
    | _, _, _, _ => still P
  | .phase => match P.cs, P.hd.kh, P.name, P.phases[inp.headD 255]? with
    | some cs, some k, some _, some φ => if φ.over ∨ 3 ≤ φ.r then still P else match (phasePlan U P φ).read inp.tail with
      | some y => online o U P cs k (inp.headD 255) φ y.1 y.2.1
      | none => still P
    | _, _, _, _ => still P
  | .free => match P.phases[inp.headD 255]?, keyRead (inp.drop 2) with
    | some φ, some x => if φ.over then still P else free P (inp.headD 255) φ (inp.getD 1 0) x
    | _, _ => still P
  | .close => match P.rid, P.cs with
    | some rid, none => if inp = [] then close o U P rid else still P
    | _, _ => still P
  | .handed => let G := peers U P.hd P.i P.round
    if inp.length = 48 * G.length then handed o U P fun j => cut inp (48 * G.idxOf j) 48 else still P
  | _ => still P

/-- The public part of the reply. -/
def outOf : RAns K → Bytes
  | .hello nonce cts => bytesOf nonce ++ cts.flatMap (·.2)
  | .msg m tags extra => encM (m, tags) ++ m.encResps.flatten ++ extra.flatten
  | .sealed vt hh c => vt.flatMap (·.2) ++ hh.flatten ++ c
  | .complaint j => [j.val]
  | .report _ name _ _ => bytesOf name
  | _ => []
/-- What a call reveals, at most: the verdict (0 stop or silence, 1 go on, 2 + j complaint), then the message. Round 1, round 2 and the
disclosure follow no secret test. An empty message is not revealed. -/
def shown (e : Entry) (a : RAns K) : List (List Nat) :=
  if e ∈ [Entry.keygen, .batch, .leave, .join, .first, .close] then [outOf a] else match a with
  | .complaint j => [[2 + j.val]]
  | .report .. => [[1]]
  | .quiet => [[0]]
  | a => [[1], outOf a]

/-- The committees, with T = 2f + 1 and the number as order. -/
def cmtOf (c : Com) (d : Nat) : Cmt := ⟨2 * c.f + 1, c.N, d, fun i => decide (i.val ∈ c.bad)⟩
def comAt (W : Num → Com) (d : Nat) : Com := W (Fin.ofNat _ d)
def filePub (W : Num → Com) (p : Party) (x : File) : Bytes :=
  bytesOf x.name ++ x.key.pk ++ encQ x.key.t ++ head W (Fin.ofNat _ p.1) ++ [p.2.val]
def fileSec (W : Num → Com) (p : Party) (x : File) : Bytes :=
  body x.share ++ (List.finRange 128).flatMap fun j => if j.val < (comAt W p.1).N ∧ j ≠ p.2 then x.pk (oldId j) else List.replicate 64 0
def toFin (l : List Nat) : List (Fin 128) := l.map (Fin.ofNat 128)
/-- The key at the end of the task of a resharing: pk and t, which must agree. -/
def keyIn (b : Bytes) : Option Key := if h : ∃ k : Key, k.t.length = 1536 ∧ k.pk ++ encQ k.t = b then some (choose h) else none
/-- The tests on the set of a task for a committee c. -/
def SetOk (c : Com) (inp : Bytes) : Prop :=
  (setOf inp).Pairwise (· < ·) ∧ (∀ i ∈ setOf inp, i < c.N) ∧ c.T ≤ (setOf inp).length ∧ (setOf inp).length = inp.getD 67 0
/-- The task that a start accepts. me is the index, c the own committee with number d, c' the other one with number d', and file the
loaded stored share. In key generation and resharing, w is the hash h of the description of the committee that gets the shares. -/
def taskOf (e : Entry) (me d d' : Nat) (c c' : Com) (file : Option File) (inp : Bytes) (h : Nat) : Option (Head × Option Y) :=
  let S := setOf inp; let n := inp.getD 64 0; let κ := inp.getD 65 0; let w := inp.getD 66 0; let rest := inp.drop (68 + S.length)
  match e with
  | .keygen => if inp = [] then some (⟨.keygen, 0, d, toFin (List.range c.N), d, none, 0, h⟩, none) else none
  | .batch => file.bind fun x => if SetOk c inp ∧ me ∈ S ∧ rest = [] ∧ n = 32 ∧
      2 ≤ κ ∧ 2 * (c.f + κ - 1) + 1 ≤ S.length ∧ c.T ≤ w ∧ w ≤ S.length then
      some (⟨.batch, n, d, toFin S, d, some x.key, κ, w⟩, some x.name) else none
  | .leave => file.bind fun x => if SetOk c inp ∧ me ∈ S ∧ n = 0 ∧ κ = 0 ∧ w = 0 ∧ d < d' ∧ rest = x.key.pk ++ encQ x.key.t then
      some (⟨.reshare, 0, d, toFin S, d', some x.key, 0, h⟩, some x.name) else none
  | .join => (keyIn rest).bind fun k => if SetOk c' inp ∧ n = 0 ∧ κ = 0 ∧ w = 0 ∧ d' < d then
      some (⟨.reshare, 0, d', toFin S, d, some k, 0, h⟩, some (yAt inp 0)) else none
  | _ => none

/-- The oracles of the specification, read from the three hash functions. -/
structure Tied (O : Lang.Oracle) (o : Ops) : Prop where
  H : ∀ x : Bytes, x.length ≠ 48 → O (.shake256, x, 0) = o.H x
  xa : ∀ ρ, Pf.matA O (rhoBytes ρ) = o.E.xa ρ
  sib : ∀ c : Fin 48 → Fin 256, Pf.sib O (bytesOf c) = o.E.sib (bytesOf c)
  bytes : ∀ c b t, Wf c → use c = .bytes → b < 2 ^ 13 → t < 4096 → (O (.cshake, input c b, t / 64) (Fin.ofNat _ t)).val = (o.ro c).byte (4096 * b + t)
  modP : ∀ c (n : Fin (2 ^ 22)), Wf c → use c = .modP →
    digit P (num (Chunk.bytes (O (.cshake, input c (n / 512), n % 512 / 8)))) (n % 8) = ((o.ro c).2.1 n).val
  modQ : ∀ c (n : Fin (2 ^ 22)), Wf c → use c = .modQ →
    digit q (num (Chunk.bytes (O (.cshake, input c (n / 1024), n % 1024 / 16)))) (n % 16) = ((o.ro c).2.2.1 n).val
  gauss : ∀ c (n : Fin 2816) (k : Fin 21), Wf c → use c = .gauss →
    num (cut (Chunk.bytes (O (.cshake, input c (11 * k + n / 256), n % 256 / 4))) (16 * (n % 4)) 16) = ((o.ro c).2.2.2 (n, k)).val
end
end Threshold.Moulin.Spec
