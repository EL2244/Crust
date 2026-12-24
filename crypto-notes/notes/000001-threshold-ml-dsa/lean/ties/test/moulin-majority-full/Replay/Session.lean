import Common.Basic
import Common.MLDSA
import Refine.MoulinMajorityFull.Proof.AbsLine
import Refine.MoulinMajorityFull.Proof.AbsTables
import Refine.MoulinMajorityFull.Proof.ClaimGame
import Refine.MoulinMajorityFull.Proof.CoordinatorCode
import Refine.MoulinMajorityFull.Proof.CoordinatorDrive
import Refine.MoulinMajorityFull.Proof.CoordinatorIs
import Refine.MoulinMajorityFull.Proof.SignerProgram
import Refine.MoulinMajorityFull.Proof.StreamXof
import Refine.MoulinMajorityFull.Witness.Top.Spec
import Replay.FipsXof
import Replay.World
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
/-! One whole session of the translated library. Each roster, start and call of a party is a move of the game on code at
the program signerProgram (World.lean). The coordinator's calls are those of Coordinator.code, with the translated calls that open a key
generation and a resharing. Each value is compared with the record of the same session in Rust. -/
open Aeneas Aeneas.Std MoulinMajority Refine.MoulinMajorityFull moulin_majority_full Replay.Sha3
open Common Rust
noncomputable section
namespace Replay

structure Entry where (kind run round party : Nat) (bytes : ByteArray)
partial def entries (b : ByteArray) (i : Nat) (acc : Array Entry) : Array Entry :=
  if i + 9 > b.size then acc else
  let g (k : Nat) := (b.get! (i + k)).toNat
  let n := g 5 + 256 * g 6 + 65536 * g 7 + 16777216 * g 8
  entries b (i + 9 + n) (acc.push ⟨g 0, g 1, g 2 + 256 * g 3, g 4, b.extract (i + 9) (i + 9 + n)⟩)

structure Ctx (a b : Nat) where
  want : Array Entry
  next : IO.Ref Nat
  run : IO.Ref Nat
  /-- Calls of signerProgram, reads of the sources, fresh values of zeros, and the longest string. -/
  counts : IO.Ref (Nat × Nat × Nat × Nat)
  /-- The tape whose first byte is changed, as a control. -/
  spoil : String
  /-- The game as the moves so far have left it. -/
  game : IO.Ref (Game a b)
abbrev Run (a b : Nat) := ReaderT (Ctx a b) IO
variable {a b : Nat}
def say (s : String) : IO Unit := do IO.println s; (← IO.getStdout).flush
def halt {α} (s : String) : Run a b α := throw (IO.userError s)
/-- The value must be the next one of the record. -/
def put (kind round party : Nat) (bytes : Bytes) : Run a b Unit := do
  let c ← read
  let i ← c.next.modifyGet fun i => (i, i + 1)
  let run ← c.run.get
  let some e := c.want[i]? | halt s!"the record has ended before kind {kind}, run {run}, round {round}, party {party}"
  unless e.kind = kind ∧ e.run = run ∧ e.round = round ∧ e.party = party do
    halt s!"kind {kind}, run {run}, round {round}, party {party} stands where the record has {e.kind}, {e.run}, {e.round}, {e.party}"
  unless e.bytes == ofBytes bytes do
    halt s!"differs: kind {kind}, run {run}, round {round}, party {party}, lengths {bytes.length} and {e.bytes.size}"
def begin (title : String) : Run a b Unit := do
  (← read).run.modify (· + 1)
  put 1 0 0 (text title)
def value {α} (what : String) (r : Result α) : Run a b α := match r.match with
  | .ok x => pure x
  | .vis (.fail e) _ => halt s!"{what}: the call failed with {repr e}"
  | .div => halt s!"{what}: the call does not return"
def tapeOf (spoil title : String) : Xof :=
  let x := shake256Run (0 :: text "moulin vectors " ++ text title)
  if title == spoil then fun i => if i = 0 then x i + 1 else x i else x
def tape (title : String) : Run a b Xof := return tapeOf (← read).spoil title

/-- A host's place, its tape from the present place on, the count of its source and the handles of its process. -/
structure Node (a b : Nat) where
  (number : Nat) (place : Fin (a + b)) (tape : Xof) (count : Nat)
  (run : Handle := (0, 0)) (batch : Handle := (0, 0)) (report : Bytes := [])
def three (b : Bytes) (k : Fin 3) : Sixty := fix 64 (b.drop (64 * k.val))
/-- The calls of several processes, side by side. The fresh values of a process's next call start after those that this
call read. -/
def each (what : String) (l : List (Node a b × Public)) : Run a b (List (Refine.MoulinMajorityFull.Shown × Node a b)) := do
  let c ← read
  let asked := l.map fun (n, x) => (n.place, x, three (n.tape.first 192), n.count)
  for (_, x, u, _) in asked do
    let blank := ([0, 1, 2] : List (Fin 3)).countP fun k => (List.ofFn (u k)).all (· = 0)
    c.counts.modify fun (k, r, z, l) => (k + 1, r, z + blank, x.strings.foldl (fun l s => max l s.length) l)
  match askAll (← c.game.get) asked with
  | .error e => halt s!"{what}: the call at place {e} did not return or the game's tests refused it"
  | .ok (zs, g) =>
    c.game.set g
    (zs.zip l).mapM fun (z, n, _) => do
      let some s := g.1.procs[n.place] | halt "no process"
      let h : Refine.MoulinMajorityFull.Host := s.participant.host
      c.counts.modify fun (k, r, z, l) => (k, r + (3 - h.lasts), z, l)
      return (z, { n with tape := n.tape.past (64 * (3 - h.lasts)), count := h.calls })
/-- A new process at the node's host, on its disk, tape and count. It takes the place of the host's earlier process. -/
def Node.spawn (n : Node a b) (data hedge : Bytes) : Run a b Unit := do
  let c ← read
  let g ← c.game.get
  let some y := Replay.spawn g.1 n.place data hedge n.count (three (n.tape.first 192)) | halt s!"the game refused the start of party {n.number}"
  c.game.set ⟨y.1, y.2.reached g.2⟩
def words (what : String) (nodes : List (Node a b)) (x : Node a b → Public) : Run a b (List (Node a b)) := do
  (← each what (nodes.map fun n => (n, x n))).mapM fun (z, n) => match z with
    | .word true => pure n
    | _ => halt s!"{what}: party {n.number} refused"

/-- Carries a run from its first message to its outcome, as carry of the crate's tests does. -/
partial def rounds {S O : Type} (C : Coordinator.Calls Result S O) (s : S) (round : Nat) (nodes : List (Node a b))
    (said : List (Nat × Option Bytes)) : Run a b (O × List (Node a b)) := do
  let t0 ← IO.monoMsNow
  let owing ← value "owing" (C.owing s)
  let mut s := s
  let mut replies := []
  let said := said.filterMap fun (i, m) => if i ∈ owing then some (i, m.getD []) else m.map (i, ·)
  for (i, m) in said do put 5 round i m
  for (i, m) in said do
    let (y, s') ← value s!"take, round {round}" (C.take s i m)
    s := s'
    match y with
    | .waits => pure ()
    | .replies r => replies := replies ++ r
    | .error => halt s!"the coordinator refused the message of party {i} in round {round}"
  let (o, s') ← value s!"advance, round {round}" (C.advance s)
  s := s'
  let some o := o | halt s!"the coordinator ended the run in round {round}"
  for (i, c, p, f) in replies do
    put 6 round i c; put 7 round i p
    unless f = round do halt s!"a reply of round {round} bears the number {f}"
  let t1 ← IO.monoMsNow
  let asked := replies.filterMap fun (i, c, p, f) => (nodes.find? (·.number = i)).map fun n => (n, Public.step n.run c p f)
  let rest := nodes.filter fun n => !replies.any (·.1 = n.number)
  let out ← each s!"step, round {round}" asked
  let said := out.filterMap fun (z, n) => match z with | .sent m => some (n.number, m) | _ => none
  let out := out.map fun (z, n) => match z with | .report r => { n with report := r } | _ => n
  say s!"run {← (← read).run.get} round {round} agrees: coordinator {t1 - t0} ms, parties {(← IO.monoMsNow) - t1} ms"
  let nodes := (out ++ rest).mergeSort (·.number ≤ ·.number)
  match o with
  | some o => return (o, nodes)
  | none => rounds C s (round + 1) nodes said
def carry {S O : Type} (C : Coordinator.Calls Result S O) (s : S) (first : Bytes) (nodes idle : List (Node a b)) (opens : Node a b → Public) :
    Run a b (O × List (Node a b)) := do
  put 4 0 0 first
  let out ← (← each "start" (nodes.map fun n => (n, opens n))).mapM fun (z, n) => match z with
    | .started (some h) m => pure ((n.number, m), { n with run := h })
    | _ => halt s!"party {n.number} did not start"
  rounds C s 1 (out.map (·.2) ++ idle) (out.map (·.1))

def hostSeeds (spoil pre : String) (n : Nat) : List Bytes := (List.range' 1 n).map fun i => (tapeOf spoil s!"{pre}host {i}").first 128
/-- Roster ρ of the game, whose places start at «from», and a process for each place. -/
def committee (t n : Nat) (pre : String) (first ρ «from» : Nat) (old : Bytes := []) : Run a b (Bytes × List (Node a b) × Xof) := do
  let c ← read
  let label := (← tape s!"{pre}label").first 32
  let label := if first > 0 then later old label else label
  let seeds := hostSeeds c.spoil pre n
  let keys := seeds.map fun s => (ext.K.gen (fix 64 s)).1
  let data : Bytes := [.ofNat 256 t, .ofNat 256 n, 97] ++ keys.flatten ++ label ++ List.replicate 64 6
  put 2 0 first data
  put 15 0 first (text s!"{pre}random coordinator")
  for i in List.range' 1 n do put 15 0 (first + i) (text s!"{pre}random {i}")
  for i in List.range' 1 n, s in seeds do put 3 0 (first + i) s
  let g ← c.game.get
  let some y := roster g.1 ρ data | halt "the game refused the roster"
  c.game.set ⟨y.1, y.2.reached g.2⟩
  let nodes ← ((List.range' 1 n).zip seeds).mapM fun (i, s) => do
    if h : «from» + i - 1 < a + b then
      let node : Node a b := { number := first + i, place := ⟨_, h⟩, tape := ← tape s!"{pre}random {i}", count := 0 }
      node.spawn data (s.drop 64)
      return node
    else halt "no such place"
  return (data, nodes, ← tape s!"{pre}random coordinator")
def rosterOf (roster : Bytes) : Run a b signer.values.Committee := do
  let .Ok c ← value "committee" (Std.bind (SignerProgram.sliceOf roster) (signer.values.Committee.from_bytes (X := ext))) | halt "committee"
  return c
def shares (roster : Bytes) (nodes : List (Node a b)) : Run a b Bytes := do
  for n in nodes do put 9 0 n.number n.report
  let h ← value "hash" (signer.values.Committee.hash (X := ext) (← rosterOf roster))
  let g ← (← read).game.get
  for n in nodes do put 8 0 n.number ((g.1.disks[n.place].out (fixed 64 h.val)).getD [])
  return (nodes.head?.map (·.report)).getD []
def keying := Coordinator.sessionCalls (X := ext) ArrayU864.Insts.Moulin_majority_fullSignerSessionOutcome fun a => bytes a.val
/-- The calls of a resharing number new parties from 129 on. -/
def partyOf (i : Nat) : signer.session.Party := if i > 128 then .New ⟨.ofNat _ (i - 128)⟩ else .Old ⟨.ofNat _ i⟩
def numberOf : signer.session.Party → Nat | .Old x => x.val | .New x => 128 + x.val
def handing : Coordinator.Calls Result (signer.session.Session (Std.Array U8 64#usize)) Bytes :=
  { keying with
    take := fun s i m => do
      let m ← SignerProgram.sliceOf m
      let (y, s) ← signer.session.Session.take_at (X := ext) ArrayU864.Insts.Moulin_majority_fullSignerSessionOutcome s (partyOf i) m
      .ok (match y with
        | .Ok none => .waits
        | .Ok (some v) => .replies (v.val.map fun y => (numberOf y.1, Coordinator.replyOf y.2))
        | .Err _ => .error, s)
    owing := fun s => do
      let v ← signer.session.Session.owing ArrayU864.Insts.Moulin_majority_fullSignerSessionOutcome s
      .ok (v.val.map numberOf) }
def coord := Coordinator.code (G := TopWitness.big) (X := ext) ⟨0, by decide⟩
def verified (what : String) (v : Option Bool) : Run a b Unit :=
  if v = some true then say s!"{what} passes Fips204's verifier" else halt s!"{what} fails Fips204's verifier"

def sign (r : coord.R) (nodes : List (Node a b)) (signers : Nat) (message : Bytes) : Run a b (List Bytes × coord.R × List (Node a b)) := do
  let (some (s, opening), r) ← value "signing" (coord.opens r 2 message) | halt "no signing session"
  let (sigs, nodes) ← carry coord.signs s opening (nodes.take signers) (nodes.drop signers) fun n => .openSigning n.batch opening
  for x in sigs do put 11 0 0 x
  if sigs.isEmpty then halt "no signature"
  return (sigs, r, nodes)
def certifyAndSign (roster report : Bytes) (nodes : List (Node a b)) (source : Xof) (k w : Nat) : Run a b (Bytes × List (Node a b)) := do
  begin "batch"
  let nodes ← words "vouch" nodes fun n => .vouch n.report
  let some (s, task) ← value "batch" (coord.batch roster report (nodes.map (·.number)) ⟨4, k, w⟩ (salts (source.first 128))) | halt "no batch"
  let (r, nodes) ← carry coord.run s task nodes [] fun _ => .start task
  unless (← value "attempts" (coord.attempts r)).length = 4 do halt "the batch lost attempts"
  let nodes := nodes.map fun n => { n with batch := n.run }
  let signers := if k = 0 then nodes.length else w
  begin "sign holding"
  let holding ← value "holding" (do let r ← SignerProgram.sliceOf report; let h ← key_share.holding (X := ext) r; .ok (bytes h.val))
  put 10 0 0 holding
  let (certificates, r, nodes) ← sign r nodes signers holding
  let file := encode [roster, report, certificates.headD []]
  put 12 0 0 file
  let .Ok key ← value "key file" (SignerProgram.keyOf (X := ext) file) | halt "key file"
  let pk := bytes (show alloc.vec.Vec U8 from key.public).val
  put 13 0 0 pk
  for x in certificates do verified "a certificate" (Fips204.verifyInternal Fips204.ml65 fipsXof .least pk holding x)
  begin "sign message"
  let (context, message) := (text "replay", text "one whole run")
  put 14 0 0 context
  put 14 1 0 message
  let nodes ← words "approve" nodes fun _ => .approve file context message
  let (sigs, r, nodes) ← sign r nodes signers (0 :: .ofNat 256 context.length :: context ++ message)
  for x in sigs do
    verified "a signature" (Fips204.verify Fips204.ml65 fipsXof .least pk message x context).join
    if (Fips204.verify Fips204.ml65 fipsXof .least pk (0 :: message) x context).join ≠ some false then halt "another message passes"
  unless (← value "attempts" (coord.attempts r)).isEmpty do halt "attempts are left"
  return (file, nodes)
def play (title pre : String) : Run a b Unit := do
  let (n, k, w) := if title = "packed" then (5, 2, 3) else (3, 0, 0)
  let (roster, nodes, source) ← committee 3 n pre 0 0 0
  begin "key"
  let nodes ← words "approve key generation" nodes fun _ => .approveKey
  let .Ok (s, task) ← value "key generation" (signer.session.SessionArrayU864.key_generation (X := ext) (← rosterOf roster)) | halt "no key generation"
  let task := bytes (show alloc.vec.Vec U8 from task).val
  let (_, nodes) ← carry keying s task nodes [] fun _ => .start task
  let report ← shares roster nodes
  say "key generation agrees"
  let (file, nodes) ← certifyAndSign roster report nodes source k w
  if title = "reshare" then
    begin "reshare"
    let (new, joining, source) ← committee 3 3 s!"{pre}new " 128 1 3 roster
    let nodes ← words "approve resharing" nodes fun _ => .approveResharing file new 1
    let joining ← words "approve joining" joining fun _ => .approveJoining file new 1
    let .Ok key ← value "key file" (SignerProgram.keyOf (X := ext) file) | halt "key file"
    let next ← rosterOf new
    let .Ok (s, task) ← value "resharing" (Std.bind (SignerProgram.sliceOf [1, 2, 3]) fun l =>
      signer.session.SessionArrayU864.resharing (X := ext) key.reported l next) | halt "no resharing"
    let task := bytes (show alloc.vec.Vec U8 from task).val
    let (_, nodes) ← carry handing s task (nodes ++ joining) [] fun n => if n.number > 128 then .join task else .start task
    let joining := nodes.filter (·.number > 128)
    let report ← shares new joining
    discard <| certifyAndSign new report (joining.map fun n => { n with number := n.number - 128 }) source 0 0
/-- The play on a parties of a first roster and b of a second one. -/
def session (a b : Nat) (title pre spoil : String) (want : Array Entry) : IO Unit := do
  let seeds := (hostSeeds spoil pre a ++ hostSeeds spoil s!"{pre}new " b).map (·.take 64)
  let c : Ctx a b := ⟨want, ← IO.mkRef 0, ← IO.mkRef 0, ← IO.mkRef (0, 0, 0, 0), spoil, ← IO.mkRef ⟨.first a b seeds, first_reached seeds⟩⟩
  unless keysApart (← c.game.get).1 do throw (IO.userError "two host keys are equal")
  (play title pre).run c
  let n ← c.next.get
  unless n = want.size do throw (IO.userError s!"{want.size - n} values of the record are left")
  let (calls, reads, zeros, longest) ← c.counts.get
  say s!"pass: {n} values agree; {(← c.game.get).1.moves} moves of the game, none refused and none broke the world; {calls} calls of signerProgram, {reads} reads of sources, {zeros} fresh values of zeros, longest string {longest}"
end Replay

open Replay in
/-- session PLAY FILE, or session PLAY FILE TAPE with the first byte of the tape that ends in these words changed. -/
def main (args : List String) : IO UInt32 := do
  let title :: file :: more := args | return 2
  let want := (entries (← IO.FS.readBinFile file) 0 #[]).filter (·.kind ≠ 16)
  let some e := want.find? fun e => e.kind = 15 ∧ e.party = 1 | return 2
  let pre := ((String.fromUTF8! e.bytes).dropEnd 8).toString
  try
    session (if title = "packed" then 5 else 3) (if title = "reshare" then 3 else 0) title pre (pre ++ more.headD "none") want
    return 0
  catch e => say s!"fail: {e}"; return 1
