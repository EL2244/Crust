import Model.RO.Box
namespace E2E.RO
open Lean.Grind MM Fields Classical Skel E2E
variable (K : Kem1)

structure RDisk where
  name : Y
  old : Option Y
  key : Key
  share : Vec
  /-- the pairwise keys, by index -/
  pk : Id → Nat
structure RAp where
  name : Y
  M : Bytes
  set : Option (List (Fin 128))
structure RRAp where
  name : Option Y
  old : Nat
  new : Nat
  key : Option Key
/-- ms holds the masks U and A; th1 carries the seal; th, r and sent are those of the last message. -/
structure RPhase where
  I : List Nat
  ms : Bytes
  M : Bytes
  μ : Y
  th1 : Y
  th : Y
  r : Nat := 1
  sent : Vec := .nil
  picks : List (Sig.NP Int) := []
  over : Bool := false
def zeroOm : Om := (fun _ => 0, fun _ => 0, fun _ => 0)
structure RProc where
  p : Party
  hd : Head
  name : Option Y
  i : Id
  nonce : Y
  /-- own ciphertexts with their secrets, and sv -/
  cts : List (Id × K.CT × Nat)
  sv : Nat
  /-- the share, its old name and the pairwise keys that Admit loaded -/
  share : Vec
  old : Option Y
  pk : Id → Nat
  /-- run keys, and the seeds of a rounder -/
  rk : List (Id × Nat) := []
  seeds : List Nat := []
  rid : Option Y := none
  /-- the list that ended the reply to round 1; th and sum of the last message; the number of its round -/
  rc : List Y := []
  th : Y := fun _ => 0
  sk : Nat := 0
  round : Nat := 1
  /-- its own blocks for Gauss, and its state up to the outputs -/
  ω : Om := zeroOm
  t : RunSt := .init
  dead : Bool := false
  cs : Option (List Common) := none
  out : Sec := Vec.nil.sec
  sent : Vec := .nil
  /-- the key under which it has stored -/
  key : Option Key := none
  st : List FP := []
  wh : List Fq := []
  unused : List Nat := []
  phases : List RPhase := []
  /-- the sums of the first messages of the phases -/
  psk : List Nat := []
inductive REv
  | approved (p : Party) (a : RAp)
  | begun (hd : Head) (rid : Y) (i : Id) (th : Y) (I : List Nat) (M : Bytes)
  | wrote (hd : Head) (p : Party) (k : Key)
  /-- a process at place i of the run rid sent view tags on th in this round; sent tags on failed; took the item a on the first th
of a phase -/
  | tagged (hd : Head) (rid : Y) (i : Id) (round : Nat) (th : Y)
  | failed (hd : Head) (rid : Y) (i : Id)
  | started (rid : Y) (i : Id) (a : Nat) (th : Y)
structure RWorld where
  /-- encapsulation keys at corrupt places -/
  eks : Party → Option K.EK := fun _ => none
  /-- all shares that a party has written on any image of its disk, and all marks -/
  disk : Party → List RDisk := fun _ => []
  marks : List (Party × Y) := []
  okRun : List (Party × RRAp) := []
  appr : List (Party × RAp) := []
  procs : List (RProc K) := []
  /-- the entries of procs that are clones which have not resumed -/
  idle : List Nat := []
  rids : List Y := []
  kgs : List Y := []
  bats : List Y := []
  blocks : Nat := 0
  log : List REv := []

/-- An inner reply: the common part (com.aux is not read), pieces and symbols (prv.ok is not read), and the echo tags by sender. -/
structure RReply where
  x : Reply
  tags : Id → Bytes
/-- The calls of a dispute. -/
inductive Hear
  | row
  | accuse (st : Claim) (tk : Bytes)
  | witness (i j : Id) (dg : Y) (t : Bytes)
  | «show» (st : Claim) (slots : Id → Bytes)
  | held (i : Id) (dg : Y) (slots : Id → Bytes)
inductive RCmd
  | hash (x : Bytes)
  | ro (c : Call K)
  | ek (p : Party)
  | setEk (p : Party) (e : K.EK)
  | okRun (p : Party) (a : RRAp)
  | approve (p : Party) (a : RAp)
  | withdraw (p : Party) (a : RAp)
  /-- the period and the source bytes of the draw: the adversary may know, choose and repeat them -/
  | task (p : Party) (hd : Head) (name : Option Y) (per : Nat) (seed : Y)
  /-- Each reply from round 1 on is the inner reply, then sum_j, then a list. In round 1 the sum is empty. -/
  | first (h : Nat) (ns : Id → Y) (cts : Id → K.CT) (rc : List Y)
  | reply (h : Nat) (x : RReply) (sum : Bytes) (rc : List Y)
  | handed (h : Nat) (tags : Id → Bytes)
  | fin (h : Nat)
  /-- a request with the masks ms; a place in A takes it on an approval -/
  | request (h : Nat) (ms : Bytes) (I : List Nat) (M : Bytes)
  | «unseal» (h k : Nat) (tags : Id → Bytes)
  /-- the sum is read in the first reply, and the choice lk of encrypted responses in the second -/
  | phase (h k : Nat) (x : RReply) (sum : Bytes) (lk : Nat)
  | check (h k j : Nat) (ys : List FP)
  /-- the key x for challenge j of phase k returns the later nonces and ends the phase; a challenge beyond the list only ends it -/
  | free (h k j : Nat) (bit : Bool) (x : List FP)
  | hear (p : Party) (name : Y) (x : Hear)
  /-- a reply that no reader takes, a crash, or the end of the lifetime -/
  | drop (h : Nat)
  /-- a clone of the process is taken; it resumes with the first input that it gets -/
  | copy (h : Nat)
inductive RAns
  | quiet
  | y (y : Y)
  | big (b : Big)
  | ek (e : K.EK)
  | hello (nonce : Y) (cts : List (Id × K.CT))
  /-- a message in the clear (round 2, phases): entries, tags by receiver, and the hashes of seeds and run keys, or parts and encrypted responses -/
  | msg (m : Msg) (tags : List (Id × Bytes)) (extra : List Bytes)
  /-- tags by receiver, in a last message the hashes of the expected tags, and the bytes under the stream -/
  | sealed (vt : List (Id × Bytes)) (hashes : List Bytes) (c : Bytes)
  | complaint (j : Id)
  | report (desc : Nat) (name : Y) (k : Key) (old : Option Y)
  /-- strings that are revealed in turn; a key without bytes was to be shown -/
  | said (l : List Bytes)
  | cut

abbrev BP (α : Type) := Prog (BQ K) (BA K) α
variable {K}
def each {α β : Type} (f : α → BP K β) : List α → BP K (List β)
  | [] => .ret []
  | a :: l => (f a).bind fun b => (each f l).map (b :: ·)
def getY (q : BQ K) : BP K Y := .ask q fun a => match a with | .y y => .ret y | _ => Prog.fail
def getBig (q : BQ K) : BP K Big := .ask q fun a => match a with | .big b => .ret b | _ => Prog.fail
def getH (q : BQ K) : BP K Nat := .ask q fun a => match a with | .h h => .ret h | _ => Prog.fail
def getBit (q : BQ K) : BP K Bool := .ask q fun a => match a with | .bit b => .ret b | _ => Prog.fail
def getBytes (q : BQ K) : BP K Bytes := .ask q fun a => match a with | .bytes b => .ret b | _ => Prog.fail
def getEk (p : Party) : BP K K.EK := .ask (.ek p) fun a => match a with | .ek e => .ret e | _ => Prog.fail
def getCt (q : BQ K) : BP K (K.CT × Nat) := .ask q fun a => match a with | .ct c h => .ret (c, h) | _ => Prog.fail
def hashP (c : PCall) : BP K Y := (getBig (.ro (.pub c))).map Big.y
def liftB {α : Type} : Prog Bytes Y α → BP K α
  | .ret x => .ret x
  | .ask x k => (getY (.hash x)).bind fun y => liftB (k y)
  | .coin d k => .coin d fun b => liftB (k b)
def note (y : Y) : BP K Unit := .ask (.mention y) fun _ => .ret ()

/-- The party at place j of a run. -/
def partyAt (hd : Head) (j : Id) : Party :=
  if h : j.val < 128 then (hd.desc, ⟨j.val, h⟩) else (hd.newDesc, ⟨j.val - 128, by omega⟩)
/-- The places toward which place i makes a new pairwise key in round 1 (specs/moulin-majority-bytes.md, sections 5 and 9), and its partners (section 2 there). -/
def keyPlaces (R : Par) (i : Id) : List Id :=
  match R.kind with | .batch => [] | .keygen => R.S.filter (· ≠ i) | .reshare => if i ∈ R.S then R.N else R.places.filter (· ≠ i)
/-- specs/moulin-majority-bytes.md, section 2: the byte of the kind of a task, which the draw reads (section 11 there). -/
def _root_.E2E.Head.byte (hd : Head) : Nat :=
  match hd.kind with | .keygen => 1 | .batch => if hd.kap = 0 then 2 else 4 | .reshare => 3
def partners (R : Par) (i : Id) : List Id := (if i ∈ R.D ∨ R.pk then R.places else R.D).filter (· ≠ i)
/-- The numbers of audited and of all rounding pairs, and the audited pairs. -/
def nAud (R : Par) : Nat := if R.pk then R.task.Ka else R.K
def nPairs (R : Par) : Nat := if R.pk then R.task.Kc else 2 * R.K
noncomputable def audOf (R : Par) (cs : List Common) : List Nat := if R.pk then (R.pDraw cs).1 else (R.draw cs).1
/-- A party reads no corrupt set: it takes each stream from its own keys and each verdict on a tag from its own test. -/
def alone (R : Par) (i : Id) : Par := { R with C := fun j => j ≠ i }
def lo (i j : Id) : Id := if i < j then i else j
def hi (i j : Id) : Id := if i < j then j else i

/-- The draw of the audit from its stream (specs/moulin-majority-bytes.md, section 6.4): strike K_a times from the K_c pairs, then read the rows. none after 1,026 refusals in one strike. -/
def strike (b : Nat → Nat) (n : Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, pos => let v := b pos % 2 ^ Sig.bitlength n
    if v < n then some (v, pos + 1) else strike b n fuel (pos + 1)
def strikes (b : Nat → Nat) : Nat → List Nat → Nat → Option (List Nat × Nat)
  | 0, left, pos => some (left, pos)
  | m + 1, left, pos => (strike b left.length 1026 pos).bind fun x => strikes b m (left.eraseIdx x.1) x.2
def auditOf (K' n : Nat) (salt : Bytes) (b : Nat → Nat) : Word :=
  match strikes b K' (List.range n) 0 with
  | some (left, pos) => .draw salt ((List.range n).filter (· ∉ left))
      (tab 40 fun j => tab (3840 * K') fun n => (b (pos + 480 * K' * j + n / 8)).testBit (n % 8))
  | none => .none

/-- All streams of place i in a run, read when rid stands: under run keys toward partners, and the late pads toward S. -/
def laneLabels : List Lab := [.point false, .point true, .deal false, .deal true]
def padLabels : List Lab := .round :: tab 32 Lab.show
noncomputable def fetch (R : Par) (i : Id) (rid : Y) (pk : Id → Nat) (rk : List (Id × Nat)) : BP K Strm :=
  let calls : List (Nat × Lab × Id × Id) :=
    rk.flatMap (fun x => (laneLabels.flatMap fun l => [(x.2, l, i, x.1), (x.2, l, x.1, i)]) ++
      padLabels.map fun l => (x.2, l, lo i x.1, hi i x.1)) ++
    if i ∈ R.S then (R.S.filter (· ≠ i)).map fun j => (pk j, .late, lo i j, hi i j) else []
  let one := fun (m : Bool) (c : Nat × Lab × Id × Id) => getBig (K := K)
    (.eval c.1 (if c.2.1 = .late then .late rid c.2.2.1 c.2.2.2 m else .strm c.2.1 c.2.2.1 c.2.2.2 m))
  (each (one false) calls).bind fun bp => (each (one true) calls).map fun bq =>
    let find := fun (bs : List Big) (l : Lab) (a b : Id) => ((calls.zip bs).find? fun x => x.1.2 = (l, a, b)).map (·.2)
    ⟨fun l a b n => match find bp l a b with | some x => if h : n < 2 ^ 22 then x.2.1 ⟨n, h⟩ else 0 | none => 0,
     fun l a b n => match find bq l a b with | some x => if h : n < 2 ^ 22 then x.2.2.1 ⟨n, h⟩ else 0 | none => 0⟩
/-- The tags of place i on the th at which its message leaves, and its tests of the tags in a reply. -/
def mkTags (pk : Id → Nat) (i : Id) (th : Y) (l : List (Tn × Id × Vec)) : BP K (List (Id × Bytes)) :=
  each (fun x => (getBig (.eval (pk x.2.1) (.echo x.1 i x.2.1 th x.2.2))).map fun b => (x.2.1, b.take 32)) l
noncomputable def checks (pk : Id → Nat) (i : Id) (th : Y) (nm : Tn) (snd : List Id) (e : Id → Vec) (tags : Id → Bytes) :
    BP K (Id → Bool) :=
  let l := snd.filter (· ≠ i)
  (each (fun j => getBit (.check (pk j) (.echo nm j i th (e j)) 32 (tags j))) l).map fun bs j =>
    (((l.zip bs).find? fun x => x.1 = j).map (·.2)).getD false

end E2E.RO
