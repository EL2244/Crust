import Common.Basic
import Common.MLDSA
import Refine.MoulinMajorityFull.Proof.AbsLine
import Refine.MoulinMajorityFull.Proof.AbsTables
import Refine.MoulinMajorityFull.Proof.ClaimGame
import Refine.MoulinMajorityFull.Proof.CoordinatorCode
import Refine.MoulinMajorityFull.Proof.CoordinatorDrive
import Refine.MoulinMajorityFull.Proof.CoordinatorIs
import Refine.MoulinMajorityFull.Proof.CoordinatorStow
import Refine.MoulinMajorityFull.Proof.SignerProgram
import Refine.MoulinMajorityFull.Proof.StreamXof
import Refine.MoulinMajorityFull.Witness.Top.Spec
import Replay.FipsXof
import Replay.Held
import Rust.MoulinMajorityFull.Funs.KeyShare
import Rust.MoulinMajorityFull.Funs.SignerSession
import Rust.MoulinMajorityFull.Funs.SignerValues
import Rust.MoulinMajorityFull.Types.Participant
import Rust.MoulinMajorityFull.Types.SignerParty
import Rust.MoulinMajorityFull.Types.SignerSession
import Rust.MoulinMajorityFull.Types.SignerValues
import Rust.Std.Bytes
import MoulinMajority.Model.Bytes.Encoding
import MoulinMajority.Model.Bytes.Wire
/-! The plays of tests/support/plays.rs on the translated library, compared with vectors/runs.txt line by line. Each party
is the program signerProgram, and the coordinator's calls are those of Coordinator.code, with the translated calls that open a key
generation and a resharing. The certificate of a key, which the file does not hold, is made on tapes of its own. -/
open Aeneas Aeneas.Std MoulinMajority Refine.MoulinMajorityFull moulin_majority_full Replay.Sha3
open Common Rust
noncomputable section
namespace Replay.Vectors

structure Ctx where
  want : Array String
  next : IO.Ref Nat
  run : IO.Ref String
  /-- No line is compared while a certificate is made. -/
  quiet : Bool := false
abbrev Run := ReaderT Ctx IO
def say (s : String) : IO Unit := do IO.println s; (← IO.getStdout).flush
def halt {α} (s : String) : Run α := throw (IO.userError s)
def hex (b : Bytes) : String := String.ofList (b.flatMap fun x => [(x.val / 16).digitChar, (x.val % 16).digitChar])
def line (title shown : String) : Run Unit := do
  let c ← read
  if c.quiet then return
  let i ← c.next.modifyGet fun i => (i, i + 1)
  let l := s!"{← c.run.get} {title} = {shown}"
  unless c.want[i]? = some l do halt s!"differs: {l.take 120} stands where the file has {(c.want[i]?.getD "nothing").take 120}"
def digest (title : String) (b : Bytes) : Run Unit := line title (hex (toBytes (shake256 (ofBytes b) 32)))
def parts (title : String) (l : List Bytes) : Run Unit :=
  unless l.isEmpty do digest title (l.flatMap fun b => MoulinMajority.le 8 b.length ++ b)
def value {α} (what : String) (r : Result α) : Run α := match r.match with
  | .ok x => pure x
  | .vis (.fail e) _ => halt s!"{what}: the call failed with {repr e}"
  | .div => halt s!"{what}: the call does not return"
def tape (seed : Nat) (title : String) : Xof := shake256Run (.ofNat 256 seed :: text "moulin vectors " ++ text title)

structure Node where
  (number : Nat) (seed : Bytes) (s : signer.party.Signer) (tape : Xof) (disk : Dig → Option Bytes) (count : Nat)
  (run : Handle := (0, 0)) (batch : Handle := (0, 0)) (report : Bytes := [])
structure Group where (t : Nat) (roster : Bytes) (nodes : List Node) (source : Xof)
def three (b : Bytes) (k : Fin 3) : Sixty := fix 64 (b.drop (64 * k.val))
def boxOf (t : Xof) (disk : Dig → Option Bytes) (count : Nat) : Box := ⟨three (t.first 192), ⟨false, false, true, true⟩, disk, count⟩
@[noinline] def Node.call (n : Node) (x : Public) : Result (Refine.MoulinMajorityFull.Shown × Node) :=
  Std.bind (SignerProgram.call (X := ext) x (boxOf n.tape n.disk n.count) n.s) fun (z, s) =>
    let h : Refine.MoulinMajorityFull.Host := s.participant.host
    .ok (z, { n with s, tape := n.tape.past (64 * (3 - h.lasts)), disk := h.files, count := h.calls })
def each (what : String) (l : List (Node × Public)) : Run (List (Refine.MoulinMajorityFull.Shown × Node)) := do
  let tasks := l.map fun (n, x) => (n.number, Task.spawn (prio := .dedicated) fun _ => n.call x)
  tasks.mapM fun (i, t) => value s!"{what}, party {i}" t.get
/-- Whether the run of the node waits for a reply. A step that shows no message has then given the empty one. -/
def Node.waits (n : Node) : Bool := n.s.participant.waiting.items.any fun x => UScalar.val x.1 = n.run.2
def merge (new old : List Node) : List Node := old.map fun n => (new.find? (·.number = n.number)).getD n
def words (what : String) (nodes : List Node) (x : Node → Public) : Run (List Node) := do
  (← each what (nodes.map fun n => (n, x n))).mapM fun (z, n) => match z with
    | .word true => pure n
    | _ => halt s!"{what}: party {n.number} refused"

/-- Carries a run to its outcome, or to the coordinator's finding. One message may have its lowest bit changed. -/
partial def rounds {S O : Type} (C : Coordinator.Calls Result S O) (noted : S → Result Bool) (flip : Nat × Nat) (places : List Nat)
    (s : S) (round : Nat) (nodes : List Node) (said : List (Nat × Option Bytes)) : Run ((O ⊕ Coordinator.Told) × List Node) := do
  let t0 ← IO.monoMsNow
  let owing ← value "owing" (C.owing s)
  let mut s := s
  let mut replies := []
  let mut failed := said.any fun (i, m) => i ∈ owing ∧ m.isNone
  let said := said.filterMap fun (i, m) => m.map (i, ·)
  parts s!"round {round} messages" (said.map (·.2))
  for (i, m) in said do
    let m := if (round, i) = flip then m.modifyHead fun x => .ofNat 256 (x.val ^^^ 1) else m
    let (y, s') ← value s!"take, round {round}" (if i ∈ owing then C.take s i m else C.complaint s i m)
    s := s'
    match y with
    | .waits => pure ()
    | .replies r => replies := replies ++ r
    | .error => failed := true
  if !failed then failed ← value "noted" (noted s)
  let mut outcome := none
  if !failed then
    let (o, s') ← value s!"advance, round {round}" (C.advance s)
    s := s'
    outcome := o
  let some o := outcome | do
    let mut nodes := nodes
    if ← value "asks" (C.asks s) then
      let out ← each "show" ((nodes.filter (·.number ∈ places)).map fun n => (n, .disclose n.run))
      let shown := out.filterMap fun (z, n) => match z with | .sent (some m) => some (n.number, m) | _ => none
      parts s!"round {round + 1} messages" (shown.map (·.2))
      for (i, m) in shown do s := (← value "take a show" (C.disclosure s i m)).2
      nodes := merge (out.map (·.2)) nodes
    return (.inr (← value "finding" (C.finding s true)).1, nodes)
  parts s!"round {round} replies" (replies.flatMap fun (_, c, p, _) => [c, p])
  let t1 ← IO.monoMsNow
  let out ← each s!"step, round {round}"
    (replies.filterMap fun (i, c, p, f) => (nodes.find? (·.number = i)).map fun n => (n, Public.step n.run c p f))
  let said := out.filterMap fun (z, n) => match z with | .sent m => some (n.number, if n.waits then some (m.getD []) else m) | _ => none
  let nodes := merge (out.map fun (z, n) => match z with | .report r => { n with report := r } | _ => n) nodes
  say s!"{← (← read).run.get} round {round}: coordinator {t1 - t0} ms, parties {(← IO.monoMsNow) - t1} ms"
  match o with
  | some o => return (.inl o, nodes)
  | none => rounds C noted flip places s (round + 1) nodes said
def carry {S O : Type} (C : Coordinator.Calls Result S O) (noted : S → Result Bool) (flip : Nat × Nat) (s : S) (first : Bytes)
    (nodes : List Node) (places : List Nat) (opens : Node → Public) : Run ((O ⊕ Coordinator.Told) × List Node) := do
  parts "opening" [first]
  let out ← (← each "start" ((nodes.filter (·.number ∈ places)).map fun n => (n, opens n))).mapM fun (z, n) => match z with
    | .started (some h) m => pure ((n.number, m), { n with run := h })
    | _ => halt s!"party {n.number} did not start"
  rounds C noted flip places s 1 (merge (out.map (·.2)) nodes) (out.map (·.1))
def good {O : Type} (what : String) : (O ⊕ Coordinator.Told) × List Node → Run (O × List Node)
  | (.inl o, n) => pure (o, n)
  | (.inr y, _) => halt s!"{what} failed, with the names {y.blamed}"

/-- New processes on the disks of the group. Its parties count from first on the tapes. -/
def restart (g : Group) (first seed : Nat) (random : String) : Run Group := do
  let nodes ← g.nodes.zipIdx.mapM fun (n, i) => do
    let x := tape seed s!"{random}random {first + i}"
    let some p ← value "spawn" (SignerProgram.start (X := ext) (n.seed.take 64) (n.seed.drop 64) g.roster 0 (boxOf x n.disk 0)) | halt "no process"
    return { n with s := p, tape := x, count := 0 }
  return { g with nodes, source := tape seed s!"{random}random coordinator" }
def committee (t n first : Nat) (keys label random : String) (old : Bytes := []) : Run Group := do
  let label := (tape 0 label).first 32
  let label := if first > 128 then later old label else label
  let seeds := (List.range n).map fun i => (tape 0 s!"{keys}host {first + i}").first 128
  let roster : Bytes := [.ofNat 256 t, .ofNat 256 n, 97] ++ (seeds.flatMap fun s => (ext.K.gen (fix 64 s)).1) ++ label ++ List.replicate 64 6
  let nodes ← seeds.zipIdx.mapM fun (s, i) => do
    let x := tape 0 s!"{random}random {first + i}"
    let some p ← value "spawn" (SignerProgram.start (X := ext) (s.take 64) (s.drop 64) roster 0 (boxOf x (fun _ => none) 0)) | halt "no process"
    return ({ number := i + 1, seed := s, s := p, tape := x, disk := fun _ => none, count := 0 } : Node)
  return ⟨t, roster, nodes, tape 0 s!"{random}random coordinator"⟩
def rosterOf (roster : Bytes) : Run signer.values.Committee := do
  let .Ok c ← value "committee" (Std.bind (SignerProgram.sliceOf roster) (signer.values.Committee.from_bytes (X := ext))) | halt "committee"
  return c
abbrev named := ArrayU864.Insts.Moulin_majority_fullSignerSessionOutcome
def keying := Coordinator.sessionCalls (X := ext) named fun a => bytes a.val
def partyOf (i : Nat) : signer.session.Party := if i > 128 then .New ⟨.ofNat _ (i - 128)⟩ else .Old ⟨.ofNat _ i⟩
def numberOf : signer.session.Party → Nat | .Old x => x.val | .New x => 128 + x.val
def handing : Coordinator.Calls Result (signer.session.Session (Std.Array U8 64#usize)) Bytes :=
  { keying with
    take := fun s i m => do
      let m ← SignerProgram.sliceOf m
      let (y, s) ← signer.session.Session.take_at (X := ext) named s (partyOf i) m
      .ok (match y with
        | .Ok none => .waits
        | .Ok (some v) => .replies (v.val.map fun y => (numberOf y.1, Coordinator.replyOf y.2))
        | .Err _ => .error, s)
    owing := fun s => do
      let v ← signer.session.Session.owing named s
      .ok (v.val.map numberOf) }
def coord := Coordinator.code (G := TopWitness.big) (X := ext) ⟨0, by decide⟩
def batchNoted (s : coord.B) : Result Bool := signer.session.Session.noted signer.session.ReadyBatch.Insts.Moulin_majority_fullSignerSessionOutcome s
def signingNoted (s : coord.W) : Result Bool := signer.session.Session.noted alloc.vec.VecSignature.Insts.Moulin_majority_fullSignerSessionOutcome s

def batch (g : Group) (report : Bytes) (parties : List Nat) (tries k w : Nat) (flip : Nat × Nat) : Run ((coord.R ⊕ Coordinator.Told) × Group) := do
  let some (s, task) ← value "batch" (coord.batch g.roster report parties ⟨tries, k, w⟩ (salts (g.source.first 128))) | halt "no batch"
  let (r, nodes) ← carry coord.run batchNoted flip s task g.nodes parties fun _ => .start task
  return (r, { g with nodes := nodes.map fun n => { n with batch := n.run }, source := g.source.past 128 })
def signOn (g : Group) (r : coord.R) (signers : List Nat) (count : Nat) (message : Bytes) : Run (List Bytes × coord.R × Group) := do
  let (some (s, opening), r) ← value "signing" (coord.opens r count message) | halt "no signing session"
  let (sigs, nodes) ← good "a signing session" (← carry coord.signs signingNoted (0, 0) s opening g.nodes signers fun n => .openSigning n.batch opening)
  return (sigs, r, { g with nodes })
/-- The key file, with a certificate from other processes on the same disks. -/
partial def certify (g : Group) (report : Bytes) : Run Bytes := withReader (fun c : Ctx => { c with quiet := true }) do
  let g ← restart g 1 7 "certify "
  let g := { g with nodes := ← words "vouch" g.nodes fun _ => .vouch report }
  let holding ← value "holding" (do let r ← SignerProgram.sliceOf report; let h ← key_share.holding (X := ext) r; .ok (bytes h.val))
  let rec go (g : Group) (tries : Nat) : Run Bytes := do
    let (.inl r, g) ← batch g report (List.range' 1 g.t) 4 0 0 (0, 0) | halt "the batch for the certificate failed"
    let (sigs, _, g) ← signOn g r (List.range' 1 g.t) 4 holding
    match sigs.getLast? with
    | some x => return encode [g.roster, report, x]
    | none => if tries = 1 then halt "no certificate in 16 batches" else go g (tries - 1)
  go g 16
structure Key where (report file pk : Bytes)
def stored (g : Group) (first : Nat) : Run Key := do
  let report := (g.nodes.head?.map (·.report)).getD []
  unless g.nodes.all (·.report = report) do halt "the reports differ"
  let h ← value "hash" (signer.values.Committee.hash (X := ext) (← rosterOf g.roster))
  for (n, i) in g.nodes.zipIdx do digest s!"share {first + i}" ((n.disk (fixed 64 h.val)).getD [])
  digest "report" report
  let file ← certify g report
  let .Ok key ← value "key file" (SignerProgram.keyOf (X := ext) file) | halt "key file"
  let pk := bytes (show alloc.vec.Vec U8 from key.public).val
  line "public key" (hex pk)
  return ⟨report, file, pk⟩
def generate (play : String) (g : Group) : Run (Key × Group) := do
  (← read).run.set s!"{play}key"
  digest "committee" g.roster
  let nodes ← words "approve key generation" g.nodes fun _ => .approveKey
  let .Ok (s, task) ← value "key generation" (signer.session.SessionArrayU864.key_generation (X := ext) (← rosterOf g.roster)) | halt "no key generation"
  let task := bytes (show alloc.vec.Vec U8 from task).val
  let (_, nodes) ← good "key generation" (← carry keying (signer.session.Session.noted named) (0, 0) s task nodes (nodes.map (·.number)) fun _ => .start task)
  let g := { g with nodes }
  return (← stored g 1, g)
def sign (play : String) (g : Group) (key : Key) (parties : List Nat) (k w tries : Nat) (sessions : List Nat) : Run Group := do
  (← read).run.set s!"{play}batch"
  let (.inl r, g) ← batch g key.report parties tries k w (0, 0) | halt "the batch failed"
  let mut (r, g, used) := (r, g, 0)
  for count in sessions do
    let title := s!"{play}sign {used}"
    g := { g with nodes := ← words "approve" g.nodes fun _ => .approve key.file [] (text title) }
    (← read).run.set title
    let (sigs, r', g') ← signOn g r (if k = 0 then parties else parties.take w) count (0 :: 0 :: text title)
    for x in sigs do
      unless (Fips204.verify Fips204.ml65 fipsXof .least key.pk (text title) x []).join = some true do halt "a signature fails Fips204's verifier"
      digest "signature" x
    (r, g, used) := (r', g', used + count)
  return g
def spoiled (play : String) (g : Group) (key : Key) (parties : List Nat) (k w : Nat) (flip : Nat × Nat) : Run Group := do
  (← read).run.set s!"{play}batch"
  let (.inr y, g) ← batch g key.report parties 4 k w flip | halt "the spoiled batch passed"
  line "found" s!"names {y.blamed}, pairs {y.disputes}"
  return g
def play : String → Run Unit
  | "plain" => do
    let (key, g) ← generate "" (← committee 3 4 1 "" "label" "")
    let g ← sign "" g key [1, 3, 4] 0 0 4 [2, 1, 1]
    let g ← sign "all " (← restart g 1 10 "all ") key [1, 2, 3, 4] 0 0 4 [2, 2]
    let g ← spoiled "spoiled " (← restart g 1 0 "spoiled ") key [1, 2, 3, 4] 0 0 (5, 2)
    let g ← restart g 1 0 "reshare "
    let new ← committee 3 4 129 "" "new label" "reshare " g.roster
    (← read).run.set "reshare"
    digest "committee" new.roster
    let old ← words "approve resharing" (g.nodes.filter (·.number ∈ [1, 2, 4])) fun _ => .approveResharing key.file new.roster 1
    let joining ← words "approve joining" new.nodes fun _ => .approveJoining key.file new.roster 1
    let .Ok file ← value "key file" (SignerProgram.keyOf (X := ext) key.file) | halt "key file"
    let next ← rosterOf new.roster
    let .Ok (s, task) ← value "resharing" (Std.bind (SignerProgram.sliceOf [1, 2, 4]) fun l =>
      signer.session.SessionArrayU864.resharing (X := ext) file.reported l next) | halt "no resharing"
    let task := bytes (show alloc.vec.Vec U8 from task).val
    let nodes := old ++ joining.map fun n => { n with number := n.number + 128 }
    let (_, nodes) ← good "resharing" (← carry handing (signer.session.Session.noted named) (0, 0) s task nodes (nodes.map (·.number))
      fun n => if n.number > 128 then .join task else .start task)
    let new := { new with nodes := (nodes.filter (·.number > 128)).map fun n => { n with number := n.number - 128 } }
    discard <| sign "new " new (← stored new 129) [2, 3, 4] 0 0 4 [4]
  | "seven" => do
    let (key, g) ← generate "seven " (← committee 7 8 1 "seven " "seven label" "seven ")
    discard <| sign "seven " g key [1, 2, 3, 4, 5, 6, 8] 0 0 4 [4]
  | "packed" => do
    let (key, g) ← generate "packed " (← committee 3 5 1 "packed " "packed label" "packed ")
    let g ← sign "packed " g key [1, 2, 3, 4, 5] 2 3 4 [2, 2]
    let g ← spoiled "packed spoiled " g key [1, 2, 3, 4, 5] 2 3 (5, 4)
    discard <| spoiled "packed commit " g key [1, 2, 3, 4, 5] 2 3 (18, 5)
  | "nine" => do
    let (key, g) ← generate "nine " (← committee 5 9 1 "nine " "nine label" "nine ")
    discard <| sign "nine " g key [1, 2, 3, 4, 5, 6, 7, 8, 9] 3 6 8 [3]
  | _ => halt "the plays are plain, seven, packed and nine"
end Replay.Vectors

open Replay.Vectors in
/-- vectors PLAY FILE -/
def main (args : List String) : IO UInt32 := do
  let [title, file] := args | return 2
  let all := (← IO.FS.lines file).toList.drop 1
  let starts (l : String) := (l.splitOn "key committee = ").length > 1
  let first := if title = "plain" then "key committee" else s!"{title} key committee"
  let some (head :: rest) := some (all.dropWhile fun l => !l.startsWith first) | return 2
  let want := (head :: rest.takeWhile fun l => !starts l).toArray
  let c : Ctx := { want, next := ← IO.mkRef 0, run := ← IO.mkRef "" }
  try
    (play title).run c
    let n ← c.next.get
    unless n = want.size do throw (IO.userError s!"{want.size - n} lines are left")
    say s!"pass: {n} lines agree"
    return 0
  catch e => say s!"fail: {e}"; return 1
