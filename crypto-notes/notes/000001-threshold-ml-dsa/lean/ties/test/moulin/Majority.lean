import Session
/-! Majority FILE [PURPOSE]: plays the runs of code/moulin/majority/tests/vectors.rs with the sealed layer off on the translated crate, from
their seeds alone: a key at 3 of 5, a plain and a packed batch with an online phase each, and a resharing. Each value must equal
its line in FILE, and the translated verifier must accept the first signature of each phase. -/
open Aeneas Aeneas.Std moulin_majority Replay

partial def keying (c : committee.Committee) (tries : Nat := 8) : M (committee.Shared × List committee.Share) := do
  begin 0
  let count ← next; let flip := (← get).flip
  let (desk, task) ← done (coordinator.Keying.keygen c)
  let seats := (List.range 5).map fun i => let s k := seedOf flip "keygen" i (3 * count + k)
    (i, opens (keygen.KeyGen.start c (seedOf flip "kem" i 0) · (pair (s 0) (s 1))) <| rounds (keygen.KeyGen.round · · (s 2)) (confirms keygen.KeyGen.confirm))
  match ← session (fun _ => .ok (List.range 5)) coordinator.Keying.round desk task seats with
  | some (on, shares, _) => return (on, shares.filterMap id)
  | none => if tries = 1 then throw (.userError "no key in eight tries") else keying c (tries - 1)
def batch (what : String) (on : committee.Shared) (shares : List committee.Share) (set : List Nat) (k w : Nat) : M Unit := do
  let task ← given' "task" (← done (committee.Task.batch on (octets set) 4#usize (usize k) (usize w)))
  say s!"{what} task" (ofVec (← done task.write))
  begin 1
  let count ← next; let flip := (← get).flip
  let P := prepare.Either.Insts.Moulin_majorityPrepareProgram
  let (desk, bytes) ← done (coordinator.Preparing.start_on P on task (pair (seedOf flip "strings" 0 (2 * count)) (seedOf flip "strings" 0 (2 * count + 1))))
  let seats := shares.zipIdx.map fun (share, i) =>
    (i, opens (prepare.PrepareEither.start share · (seedOf flip "prepare" i count)) <| rounds (prepare.Prepare.round P) fun _ b => .ended (b.map (i, ·)))
  let (made, held, _) ← given' "batch" (← session (fun d => do let g ← coordinator.Preparing.group P d; .ok (points g.old)) (coordinator.Preparing.round P) desk bytes seats)
  transcript what
  begin 2
  let _ ← next
  let held := held.filterMap id
  let m := slice ⟨#[0, 7] ++ "contextmessage".toUTF8.data⟩
  let (r, made) ← done (coordinator.Online.start made (octets set) (← done made.left).deref m)
  let (desk, request) ← passed "online" r
  let seats := held.map fun (i, b) =>
    (i, opens (fun y => do
      let (r, b) ← sign.Batch.sign b y m
      .ok (match r with | .Ok (s, x) => .Ok ((s, b), x) | .Err a => .Err a)) <|
      rounds (fun (s, b) y => do let (r, s) ← sign.Signing.round s b y; .ok (r, s, b)) fun _ _ => Seat.ended ())
  let (signatures, _) ← given' "phase" (← session (fun _ => .ok (held.map (·.1))) (coordinator.Online.round · made) desk request seats)
  transcript s!"{what} online"
  sayText s!"{what} signatures" (toString signatures.val.length)
  let σ := ofVec (← given' "signature" signatures.val.head?)
  say s!"{what} first signature" σ
  verified (ofArray on.key.bytes) "context".toUTF8 "message".toUTF8 σ
def whole : M Unit := do
  let flip := (← get).flip
  let place (first n : Nat) := do
    let keys ← (List.range n).mapM fun i => done (ext.kem_key (seedOf flip "kem" (first + i) 0))
    given' "committee" (← done (committee.Committee.new 3#u8 (sliceOf keys) (array _ ⟨.replicate 96 first.toUInt8⟩)))
  let old ← place 0 5; let new ← place 5 3
  say "committee hash" (ofArray (← done old.hash))
  let (on, shares) ← keying old
  transcript "keygen"
  say "public key" (ofArray on.key.bytes); say "name" (ofArray on.name)
  let digest (s : Option committee.Share) := do return Native.shake256 (ofVec (← done (← given' "share" s).write)) 32
  say "share 1" (← digest shares.head?)
  batch "plain" on shares [1, 3, 4] 0 0
  batch "packed" on shares [1, 2, 3, 4, 5] 2 3
  begin 3
  let count ← next
  let (desk, task) ← given' "resharing" (← done (coordinator.Keying.reshare on (octets [2, 4, 5]) new))
  let own i := pair (seedOf flip "reshare" i (2 * count)) (seedOf flip "reshare" i (2 * count + 1))
  let rest := rounds reshare.Reshare.round fun s x => x.elim (.ended none) (confirms reshare.Reshare.confirm s)
  let seats := (shares.zipIdx.map fun (share, i) => (i, opens (reshare.Reshare.give share new (seedOf flip "kem" i 0) · (own i)) rest)) ++
    [5, 6, 7].map fun i => (i, opens (reshare.Reshare.take on new (seedOf flip "kem" i 0) · (own i)) rest)
  let (moved, made, _) ← given' "resharing" (← session (fun _ => .ok [1, 3, 4, 5, 6, 7]) coordinator.Keying.round desk task seats)
  transcript "reshare"
  say "new name" (ofArray moved.name); say "new share 1" (← digest (made.filterMap id).head?)
def main := playOn whole
