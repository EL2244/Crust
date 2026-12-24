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
  key : Nat := 64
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
  if R.kind ≠ .batch then (0, 0) else if r ≤ 1 then (1, 64) else if r = 5 then (2, 2048 * R.K)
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
  key := if r = 0 then 0 else 64
  rc := rc
/-- The reply that P waits for, if any. -/
def stepPlan (P : SP) : Option Plan :=
  let R := U.par P.hd; let rc := (listed U P.hd P.round).length; let f := (P.at U).f
  match P.rid, P.cs with
  | none, _ => none
  | some _, none => if P.t.dead P.i ∨ R.stop P.i ≤ (P.t.tr P.i).length then none else some (runPlan R P.i (P.t.tr P.i).length rc)
  | some _, some cs => match P.hd.kind with
    | .keygen => some (if cs.length = 22 then { sum := (3926, 3926), rc := rc } else if cs.length = 23 then echoPlan U P (12, 0) 64 rc
        else if cs.length = 24 then spreadPlan U P (0, groups f 2048) 64 rc
        else if cs.length = 25 then echoPlan U P (88, groups f 2048 + 86) 64 rc else echoPlan U P (0, 0) 64 rc)
    | .batch => if cs.length = R.k + 7 then some (spreadPlan U P (groups f 3840, groups f (2048 * P.hd.K)) 64 rc)
        else if cs.length = R.k + 8 then some (echoPlan U P (groups f 3840, groups f (2048 * P.hd.K)) 64 rc) else none
    | .reshare => some (echoPlan U P (0, 0) 64 rc)
def phasePlan (P : SP) (φ : RPhase) : Plan := if φ.r = 1 then echoPlan U P (10, 0) 64 0 else echoPlan U P (2 * (nonces φ.I).length, 0) 0 0
/-- Items take two bytes; n values modulo P; the phase with the number p, if it is open, and its place in the list. -/
def codesOf (b : Bytes) : List Nat := tab (b.length / 2) fun k => b.getD (2 * k) 0 + 256 * b.getD (2 * k + 1) 0
def valsRead (n : Nat) (b : Bytes) : Option (List FP) := if h : ∃ x : List FP, x.length = n ∧ encP x = b then some (choose h) else none
def phaseAt (P : SP) (p : Nat) : Option (RPhase × Nat) := P.phases.zipIdx.find? fun x => phNo x.1.I = p ∧ ¬ x.1.over

def yAt (b : Bytes) (o : Nat) : Y := fun k => Fin.ofNat 256 (b.getD (o + k) 0)
def cut (b : Bytes) (o n : Nat) : Bytes := (b.drop o).take n
/-- Step r of a phase on the rest b of the call: 0 the tags to unseal, 1 and 2 the replies (2 after the choice of the encrypted shares of
the response), 3 the terms to check, after their place. -/
def steps (P : SP) (rid : Y) (cs : List Common) (k : Key) (φ : RPhase) (t r : Nat) (b : Bytes) : Res :=
  let G := mates U P.hd P.i
  if r = 0 then (if b.length = 64 * G.length then opening o U P φ fun j => cut b (64 * G.idxOf j) 64 else still P)
  else if r = 3 then match valsRead (11 * G.length) b.tail with
    | some ys => check o U P rid φ (b.headD 255) ys
    | none => still P
  else if r ≠ φ.r ∨ r = 2 ∧ 4 ^ (nonces φ.I).length ≤ b.headD 255 then still P
  else match (phasePlan U P φ).read (b.drop (r - 1)) with
    | some y => online o U P cs k t φ y.1 y.2.1 (b.headD 255)
    | none => still P
/-- A call on a process. The reply to round 1 holds the nonces, the ciphertexts and the list; any other string ends the process. Other
strings that are not of the awaited form change nothing. A request starts with the two masks. The first byte of a later call is the phase
number; the step follows, or the challenge and the bit of a key. A request on an empty M' changes nothing. -/
def call (P : SP) (e : Entry) (inp msg : Bytes) : Res :=
  let pl := (U.par P.hd).places; let n := pl.length; let c := P.cts.length
  if P.dead then still P else match e with
  | .first => if P.rid.isSome then still P else if inp.length ≠ 128 * n + 1568 * c then refuse P else
      first o U P (fun j => yAt inp (64 * pl.idxOf j)) (fun j => cut inp (64 * n + 1568 * (P.cts.map (·.1)).idxOf j) 1568)
        (tab n fun k => yAt inp (64 * n + 1568 * c + 64 * k))
  | .step => match (stepPlan U P).bind (·.read inp) with
    | some y => reply o U P y.1 y.2.1 y.2.2
    | none => still P
  | .begin | .assist => match P.rid, P.cs, P.hd.kh with
    | some _, some cs, some k => if inp.length % 2 = 0 ∧ msg ≠ [] then begin o U P cs k (e = .begin) (inp.take 32) (codesOf (inp.drop 32)) msg else still P
    | _, _, _ => still P
  | .phase => match P.rid, P.cs, P.hd.kh, phaseAt P (inp.headD 255) with
    | some rid, some cs, some k, some x => steps o U P rid cs k x.1 x.2 (inp.getD 1 255) (inp.drop 2)
    | _, _, _, _ => still P
  | .free => match phaseAt P (inp.headD 255), valsRead 10 (inp.drop 3) with
    | some y, some x => if inp.getD 2 0 ≤ 1 then free o P y.2 y.1 (inp.getD 1 0) (inp.getD 2 0 = 1) x else still P
    | _, _ => still P
  | .close => match P.rid, P.cs with
    | some rid, none => if inp = [] then close o U P rid else still P
    | _, _ => still P
  | .handed => let G := peers U P.hd P.i P.round
    if inp.length = 64 * G.length then handed o U P fun j => cut inp (64 * G.idxOf j) 64 else still P
  | _ => still P

/-- The public part of the reply. -/
def outOf : RAns K → Bytes
  | .hello nonce cts => bytesOf nonce ++ cts.flatMap (·.2)
  | .msg m tags extra => encM (m, tags) ++ extra.flatten
  | .sealed vt hh c => vt.flatMap (·.2) ++ hh.flatten ++ c
  | .complaint j => [j.val]
  | .report _ name _ _ => bytesOf name
  | .said l => l.flatten
  | _ => []
/-- What a call reveals, at most: the verdict (0 stop or silence, 1 go on, 2 + j complaint), then the message. Round 1, round 2 and the
disclosure follow no secret test. An empty message is not revealed. -/
def shown (e : Entry) (a : RAns K) : List (List Nat) :=
  if e ∈ [Entry.keygen, .batch, .leave, .join, .first, .close] then [outOf a] else match a with
  | .complaint j => [[2 + j.val]]
  | .report .. => [[1]]
  | .quiet => [[0]]
  | .said l => l
  | a => [[1], outOf a]

/-- The committees: runs need 2f + 1 parties, the number is the order, and T parties approve. -/
def cmtOf (c : Com) (d : Nat) : Cmt := ⟨2 * c.f + 1, c.N, d, fun i => decide (i.val ∈ c.bad), c.T, c.b⟩
def comAt (W : Num → Com) (d : Nat) : Com := W (Fin.ofNat _ d)
def filePub (W : Num → Com) (p : Party) (x : File) : Bytes :=
  bytesOf x.name ++ x.key.pk ++ encQ x.key.t ++ head W (Fin.ofNat _ p.1) ++ [p.2.val]
def fileSec (W : Num → Com) (p : Party) (x : File) : Bytes :=
  body x.share ++ (List.finRange 128).flatMap fun j => if j.val < (comAt W p.1).N ∧ j ≠ p.2 then x.pk (oldId j) else List.replicate 64 0
def toFin (l : List Nat) : List (Fin 128) := l.map (Fin.ofNat 128)
/-- The key at the end of the task of a resharing: pk and t, which must agree. -/
def keyIn (b : Bytes) : Option Key := if h : ∃ k : Key, k.t.length = 2048 ∧ k.pk ++ encQ k.t = b then some (choose h) else none
/-- The tests on the set of a task for a committee c. -/
def SetOk (c : Com) (inp : Bytes) : Prop :=
  (setOf inp).Pairwise (· < ·) ∧ (∀ i ∈ setOf inp, i < c.N) ∧ c.least ≤ (setOf inp).length ∧ (setOf inp).length = inp.getD 67 0
/-- The task that a start accepts. me is the index, c the own committee with number d, c' the other one with number d', and file the
loaded stored share. In key generation and resharing, w is the hash h of the description of the committee that gets the shares. -/
def taskOf (e : Entry) (me d d' : Nat) (c c' : Com) (file : Option File) (inp : Bytes) (h : Nat) : Option (Head × Option Y) :=
  let S := setOf inp; let n := inp.getD 64 0; let κ := inp.getD 65 0; let w := inp.getD 66 0; let rest := inp.drop (68 + S.length)
  match e with
  | .keygen => if inp = [] then some (⟨.keygen, 0, d, toFin (List.range c.N), d, none, 0, h⟩, none) else none
  | .batch => file.bind fun x => if SetOk c inp ∧ me ∈ S ∧ rest = [] ∧ n = 32 ∧
      1 ≤ κ ∧ 2 * (c.f + κ - 1) + 1 ≤ S.length ∧ c.least ≤ w ∧ w ≤ S.length then
      some (⟨.batch, n, d, toFin S, d, some x.key, κ, w⟩, some x.name) else none
  | .leave => file.bind fun x => if SetOk c inp ∧ me ∈ S ∧ n = 0 ∧ κ = 0 ∧ w = 0 ∧ d < d' ∧ rest = x.key.pk ++ encQ x.key.t then
      some (⟨.reshare, 0, d, toFin S, d', some x.key, 0, h⟩, some x.name) else none
  | .join => (keyIn rest).bind fun k => if SetOk c' inp ∧ n = 0 ∧ κ = 0 ∧ w = 0 ∧ d' < d then
      some (⟨.reshare, 0, d', toFin S, d, some k, 0, h⟩, some (yAt inp 0)) else none
  | _ => none

/-- The oracles of the specification, read from the three hash functions. -/
structure Tied (O : Lang.Oracle) (o : Ops) : Prop where
  H : ∀ x : Bytes, x.length ≠ 64 → O (.shake256, x, 0) = o.H x
  xa : ∀ ρ, Pf.matA O (rhoBytes ρ) = o.E.xa ρ
  sib : ∀ c : Fin 64 → Fin 256, Pf.sib O (bytesOf c) = o.E.sib (bytesOf c)
  bytes : ∀ c b t, Wf c → use c = .bytes → b < 2 ^ 13 → t < 4096 → (O (.cshake, input c b, t / 64) (Fin.ofNat _ t)).val = (o.ro c).byte (4096 * b + t)
  modP : ∀ c (n : Fin (2 ^ 22)), Wf c → use c = .modP →
    digit P (num (Chunk.bytes (O (.cshake, input c (n / 512), n % 512 / 8)))) (n % 8) = ((o.ro c).2.1 n).val
  modQ : ∀ c (n : Fin (2 ^ 22)), Wf c → use c = .modQ →
    digit q (num (Chunk.bytes (O (.cshake, input c (n / 1024), n % 1024 / 16)))) (n % 16) = ((o.ro c).2.2.1 n).val
  gauss : ∀ c (n : Fin 3840) (k : Fin 21), Wf c → use c = .gauss →
    num (cut (Chunk.bytes (O (.cshake, input c (15 * k + n / 256), n % 256 / 4))) (16 * (n % 4)) 16) = ((o.ro c).2.2.2 (n, k)).val
end
end Threshold.Moulin.Spec
