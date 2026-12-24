import Replay
import Std.Data.HashMap
import Rust.Graupel.Funs
import Rust.GraupelHash.Funs
/-! The translated crates graupel and graupel-fhe on code/graupel/core/vectors/run.txt: a batch of two blocks at 2 of 3
and three sessions, to eight signatures under the vector's key. Parties, coordinator, hashes, the stock call, the ring
and the lock's products are translated code. These come from a record that graupel_record.rs writes to the folder
GRAUPEL_RECORD: the dealer's shares, the table's hash and rows, the seeds, and the ciphertexts, bounds and digests of
the vector's engine, which computes in the clear and is not translated. The record names each answer by a digest of its
input, so a wrong input stops the run. The engine's share of a nonce is written here with the
translated ring, as that engine forms it. The line on the table's bytes is not compared, and the permutation of Keccak
runs in C (fast/keccak.txt). The run is a test and no proof. -/
open Aeneas Aeneas.Std Replay graupel graupel_fhe

instance : graupel.Ext where
  hash_key_id := graupel_hash.hash.key_id
  hash_task := graupel_hash.hash.task
  hash_matrix := graupel_hash.hash.matrix
  hash_h := graupel_hash.hash.h
  hash_coin := graupel_hash.hash.coin
  hash_coin_piece := graupel_hash.hash.coin_piece
  hash_commit_coin := graupel_hash.hash.commit_coin
  hash_view_mask := graupel_hash.hash.view_mask
  hash_opening_view := graupel_hash.hash.opening_view
  hash_view_bodies := graupel_hash.hash.view_bodies
  hash_commit_w := graupel_hash.hash.commit_w
  hash_mask_z := graupel_hash.hash.mask_z
  ext_signature := graupel_hash.ext.signature
  hash_ciphertext := graupel_hash.hash.ciphertext
  hash_ciphertext_half := graupel_hash.hash.ciphertext_half
  hash_lock_ciphertexts := graupel_hash.hash.lock_ciphertexts
  hash_streams := graupel_hash.hash.streams
  hash_session := graupel_hash.hash.session
  hash_batch := graupel_hash.hash.batch
  hash_view_openers := graupel_hash.hash.view_openers
  hash_view_values := graupel_hash.hash.view_values
  hash_block_id := graupel_hash.hash.block_id
  hash_lock_matrix := graupel_hash.hash.lock_matrix
  hash_draw := graupel_hash.hash.draw
  hash_pad := graupel_hash.hash.pad
  hash_view_key := graupel_hash.hash.view_key
  hash_report := graupel_hash.hash.report

def shake (b : ByteArray) : Result ByteArray :=
  ofArray <$> (mldsa.keccak.Xof.shake256 >>= (·.with (slice b)) >>= (·.digest32))
def u32s (b : ByteArray) (start count : Nat) : alloc.vec.Vec U32 :=
  vecOf ((List.range count).map fun i => let j := 4 * (start + i)
    ⟨((b[j]!).toUInt32 ||| (b[j + 1]!).toUInt32 <<< 8 ||| (b[j + 2]!).toUInt32 <<< 16 ||| (b[j + 3]!).toUInt32 <<< 24).toBitVec⟩)
def halves (b : ByteArray) : opening.Ciphertext := ⟨⟨u32s b 0 (b.size / 8)⟩, ⟨u32s b (b.size / 8) (b.size / 8)⟩⟩
/-- Numbers of w bytes each, low byte first. -/
def little (w : Nat) (l : List Nat) : ByteArray :=
  l.foldl (fun out x => (List.range w).foldl (fun out i => out.push (x >>> (8 * i)).toUInt8) out) .empty

structure Recorded where
  files : Std.HashMap String ByteArray
  ring : opening.Ring
  lock : lock.Lock
def Recorded.get (e : Recorded) (item : String) : Result ByteArray :=
  match e.files[item]? with | some b => .ok b | none => .fail .panic
/-- The share of the phase of one recorded ciphertext, as fractions of Q. -/
def Recorded.phase (e : Recorded) (item : String) (share : Slice U32) (first : Bool) : Result (List U128) := do
  let b ← e.get item
  let ct := halves b
  let p ← e.ring.mul ct.c1.val.deref share
  let p ← if first then e.ring.add p.val.deref ct.c0.val.deref else .ok p.val.deref
  let x ← e.ring.fractions p (usize 15360)
  .ok x.val.val
def recorded : engine.Engine Recorded String String where
  evaluate _ v := hex <$> shake (little 2 (v.val.map (·.val)))
  bounds e b := vec <$> e.get s!"{b} bounds"
  digest e b := array _ <$> e.get s!"{b} digest"
  nonce_shares e b share first := do
    let x ← e.phase s!"{b} x0" share first
    let y ← e.phase s!"{b} x1" share first
    .ok ⟨vecOf ((x ++ y).take (7 * 2816))⟩
  attempt _ b k := .ok (s!"{b} {k.val}", b)
  statistic e a c w := do
    let input := little 8 ((c.val ++ w.val).map fun x => (x.val % 2 ^ 64).toNat)
    let d ← shake input
    halves <$> e.get s!"{a} statistic {hex d}"
  reject_bit e a refused := do
    let d ← shake (little 1 (refused.val.map Bool.toNat))
    halves <$> e.get s!"{a} reject {hex d}"
  lock_products e delta reject first := e.lock.products delta reject first

def digest (label : String) (b : ByteArray) : Play Unit := do expect label (← call (shake b))
def show_ (label : String) (replies : List (alloc.vec.Vec U8)) : Play Unit := do
  for (r, k) in replies.zipIdx do digest s!"{label}: signer at place {k}, {r.val.length} bytes" (ofVec r)
  IO.eprintln s!"{label}: agree {(← get).agree} differ {(← get).differ.length}"
def each {σ τ ε} (what : String) (states : List σ) (f : σ → Result (core.result.Result (τ × alloc.vec.Vec U8) ε)) :
    Play (List τ × List (alloc.vec.Vec U8)) := List.unzip <$> states.mapM fun s => must what (f s)

def session : Play Unit := do
  let folder : System.FilePath := (← IO.getEnv "GRAUPEL_RECORD").getD "record"
  let flip := (← get).flip
  let mut files : Std.HashMap String ByteArray := {}
  for entry in ← folder.readDir do
    let b ← IO.FS.readBinFile entry.path
    files := files.insert entry.fileName (if entry.fileName = flip then b.set! 0 (b[0]! ^^^ 1) else b)
  let file (item : String) : Play ByteArray := given item files[item]?
  let rows ← file "lock rows"
  let ring ← call opening.Ring.new
  let engine : Recorded := ⟨files, ring, ← call (lock.Lock.from_rows (u32s rows 0 (rows.size / 4)))⟩
  let row := halves (← file "signing row")
  let table : table.Table Recorded := ⟨array _ (← file "table hash"), engine, ring, row, .repeat _ row⟩
  let shares ← [1, 2, 3].mapM fun i => do must "share" (key.KeyShare.decode (slice (← file s!"share {i}")))
  let group := (← given "group" shares.head?).group
  digest "group key" (ofVec (← call group.encode))
  for (k, i) in shares.zipIdx 1 do digest s!"stored share of party {i}" (ofVec (← call k.encode).val)
  let (started, task) ← must "start" (coordinator.start group (byte 2) (slice ⟨#[1, 3]⟩))
  expect "task" (ofVec task)
  let seeds ← [1, 3].mapM fun i => file s!"seed {i}"
  let (states, replies) ← each "start" ((shares.eraseIdx 1).zip seeds) fun (k, s) => party.start k table task.deref (array _ s)
  show_ "round 1" replies
  let (listed, reply) ← must "list" (started.list_commitments (sliceOf replies))
  let (states, replies) ← each "open coin" states (·.open_coin reply.deref)
  show_ "round 2" replies
  let (listed, reply) ← must "list" (listed.list_openers (sliceOf replies))
  let (states, replies) ← each "commit nonces" states fun s => party.CoinOpened.commit_nonces recorded s table reply.deref
  show_ "round 3" replies
  let (batch, reply) ← must "collect" (listed.collect (sliceOf replies))
  digest "reply of round 3" (ofVec reply)
  let mut parties ← states.mapM fun s => must "finish" (party.NoncesCommitted.finish recorded s reply.deref)
  let mut batch := batch
  let (context, message) := (slice "ctx".toUTF8, slice "a message of the vectors".toUTF8)
  for (attempts, signed) in [([0], 0), ([1, 13], 2), ([2, 3, 4, 5, 6, 7, 8, 9], 6)] do
    let item := s!"attempts {attempts}"
    let (requested, request) ← must "request" (batch.request (slice (little 1 attempts)) context message)
    expect s!"{item}: request" (ofVec request)
    let approved ← parties.mapM fun b => do
      let a := party.Approval.message (← call (party.Batch.key recorded b)) (← call (party.Batch.signers recorded b)) context message
      return (b, ← must "approve" a)
    let (states, replies) ← each "open w" approved fun (b, a) => party.Batch.open_w recorded b request.deref a
    show_ s!"{item}: online round 1" replies
    let (picked, reply) ← must "list" (requested.list_openers (sliceOf replies))
    digest s!"{item}: openers" (ofVec reply)
    let (states, replies) ← each "share" states fun s => party.WOpened.share_statistic recorded s table reply.deref
    show_ s!"{item}: online round 2" replies
    let (returned, reply) ← must "return v" (picked.return_v (sliceOf replies))
    expect s!"{item}: returned values" (ofVec reply)
    let (next, replies) ← each "respond" states fun s => party.StatisticShared.respond recorded s table reply.deref
    show_ s!"{item}: online round 3" replies
    let (after, signatures) ← must "finish" (returned.finish (sliceOf replies))
    unless signatures.val.length = signed do throw s!"{item}: {signatures.val.length} signatures"
    for (s, k) in signatures.val.zipIdx do
      digest s!"{item}: signature {k}" (ofVec s)
      unless ← call (mldsa.verify.verify .MlDsa65 group.public_key.to_slice context message s.deref) do throw "Verify refused"
    parties := next
    batch := after

def main (args : List String) : IO UInt32 := play session args
