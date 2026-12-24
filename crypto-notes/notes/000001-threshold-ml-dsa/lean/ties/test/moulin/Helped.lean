import Rust.MoulinHelped.Funs
import Session
/-! Helped FILE [PURPOSE]: plays the runs of code/moulin/helped/tests/vectors.rs with the sealed layer off on the translated crates, from
their seeds alone: a key at 2 of 3, a resharing to 4 of 10, and a plain and a packed batch with a phase of four rounds and a phase
of six each. Each value must equal its line in FILE, and the translated verifier must accept the first signature of each phase. -/
open Aeneas Aeneas.Std moulin_helped Replay
open moulin_majority (committee.Committee committee.Shared committee.Share committee.Task Step Abort)

def digest (what : String) : M Unit := do say what (Native.shake256 (← get).seen 32); modify ({ · with seen := .empty })
partial def keying (c : committee.Committee) (tries : Nat := 8) : M (committee.Shared × List committee.Share) := do
  begin 0
  let count ← next; let flip := (← get).flip
  let (desk, task) ← given' "task" (← done (coordinator.Keying.keygen c))
  let seats := (List.range 3).map fun i => let s k := seedOf flip "keygen" i (3 * count + k)
    (i, opens (keygen.KeyGen.start c (seedOf flip "kem" i 0) · (pair (s 0) (s 1))) <| rounds (keygen.KeyGen.round · · (s 2)) (confirms keygen.KeyGen.confirm))
  match ← session (fun _ => .ok (List.range 3)) coordinator.Keying.round desk task seats with
  | some (on, shares, _) => return (on, shares.filterMap id)
  | none => if tries = 1 then throw (.userError "no key in eight tries") else keying c (tries - 1)
/-- A phase: each party that is asked starts on its batch, and all end with the batch that is left. -/
def online {σ τ : Type} (held : List (Nat × deposit.Ready)) (asked : Nat → Bool) (m : Slice U8)
    (start : deposit.Ready → Slice U8 → Slice U8 → Result (core.result.Result (σ × alloc.vec.Vec U8) Abort × deposit.Ready))
    (round : σ → deposit.Ready → Slice U8 → Result (core.result.Result (Step τ) Abort × σ × deposit.Ready)) : List (Nat × Seat (Nat × deposit.Ready)) :=
  held.map fun (i, b) => (i, if ¬ asked i then .ended (i, b) else
    opens (fun y => do
      let (r, b) ← start b y m
      .ok (match r with | .Ok (s, x) => .Ok ((s, b), x) | .Err a => .Err a)) <| rounds (fun (s, b) y => round s b y) fun (_, b) _ => .ended (i, b))
def batch (what : String) (on : committee.Shared) (shares : List committee.Share) (first : Nat) (set signers : List Nat) (k w : Nat) : M Unit := do
  let task ← given' "task" (← done (committee.batch on (octets set) (octets signers) 8#usize (usize k) (usize w)))
  begin 1
  let count ← next; let flip := (← get).flip
  let (desk, bytes) ← given' "start" (← done (moulin_helped.coordinator.Batching.start on task
    (pair (seedOf flip "strings" 0 (2 * count)) (seedOf flip "strings" 0 (2 * count + 1)))))
  let seats := shares.zipIdx first |>.map fun (share, i) =>
    (i, opens (deposit.Prepare.start share · (seedOf flip "prepare" i count)) <| rounds deposit.Prepare.round fun _ b => .ended (b.map (i, ·)))
  let (made, held, terms) ← given' "batch" (← session (fun d => do
    let g ← moulin_helped.coordinator.Batching.group d
    .ok ((points g.old).map (first + ·))) moulin_helped.coordinator.Batching.round desk bytes seats true)
  digest s!"{what} batch"
  let ready ← passed "deposit" (← done (moulin_helped.coordinator.Prepared.collect made (sliceOf terms)))
  let left := ofVec (← done ready.batch.left)
  let places := (points ready.batch.ch.group.old).map (first + ·)
  let m := slice ⟨#[0, 0, 109]⟩
  begin 2; let _ ← next
  let (r, ready) ← done (coordinator.FourRounds.start ready (octets set) (slice (left.extract 0 4)) m)
  let (desk, request) ← passed "four rounds" r
  let (four, held, _) ← given' "four rounds" (← session (fun _ => .ok places) (coordinator.FourRounds.round · ready) desk request
    (online (held.filterMap id) (fun i => signers.contains (i + 1 - first)) m deposit.Ready.sign_short short.Short.round))
  digest s!"{what}, four rounds"
  begin 2; let _ ← next
  let (r, ready) ← done (coordinator.long ready (octets set) (slice (left.extract 4 left.size)) m)
  let (desk, request) ← passed "six rounds" r
  let (six, _) ← given' "six rounds" (← session (fun _ => .ok places) (moulin_majority.coordinator.Online.round · ready.batch) desk request
    (online held (fun _ => true) m (fun b y m => do
      let signer := signers.contains ((points b.batch.ch.group.old)[b.batch.ch.me.val]! + 1)
      let (other, _) ← if signer then b.help_long y m else b.sign_long y m
      if other matches .Ok _ then .fail .panic else if signer then b.sign_long y m else b.help_long y m) deposit.Long.round))
  digest s!"{what}, six rounds"
  for (kind, l) in [("four", four), ("six", six)] do
    let σ := ofVec (← given' "signature" l.val.head?)
    say s!"{what}, signature on m after {kind} rounds" σ
    verified (ofArray on.key.bytes) .empty ⟨#[109]⟩ σ
def whole : M Unit := do
  let flip := (← get).flip
  let place (t f first n : Nat) := do
    let keys ← (List.range n).mapM fun i => done (moulin_majority.ext.kem_key (seedOf flip "kem" (first + i) 0))
    given' "committee" (← done (committee.new ⟨.ofNat 8 t⟩ ⟨.ofNat 8 f⟩ (sliceOf keys) (array _ ⟨.replicate 96 first.toUInt8⟩)))
  let old ← place 2 1 0 3; let new ← place 4 3 3 10
  let (on, shares) ← keying old
  digest "key generation, 2 of 3"
  say "public key" (ofArray on.key.bytes)
  say "share of party 1" (Native.shake256 (ofVec (← done (← given' "share" shares.head?).write)) 32)
  begin 3
  let count ← next
  let (desk, task) ← given' "resharing" (← done (coordinator.Keying.reshare on (octets [1, 3]) new))
  let own i := pair (seedOf flip "reshare" i (2 * count)) (seedOf flip "reshare" i (2 * count + 1))
  let rest := rounds reshare.Reshare.round fun s x => x.elim (.ended none) (confirms reshare.Reshare.confirm s)
  let joining := (List.range 10).map (3 + ·)
  let seats := (shares.zipIdx.map fun (share, i) => (i, opens (reshare.Reshare.give share new (seedOf flip "kem" i 0) · (own i)) rest)) ++
    joining.map fun i => (i, opens (reshare.Reshare.take on new (seedOf flip "kem" i 0) · (own i)) rest)
  let (moved, made, _) ← given' "resharing" (← session (fun _ => .ok (0 :: 2 :: joining)) coordinator.Keying.round desk task seats)
  digest "resharing to 4 of 10"
  batch "plain" on shares 0 [1, 2, 3] [1, 3] 0 0
  batch "packed" moved (made.filterMap id) 3 ((List.range 10).map (· + 1)) [2, 5, 9, 10] 2 7
def main := playOn whole
