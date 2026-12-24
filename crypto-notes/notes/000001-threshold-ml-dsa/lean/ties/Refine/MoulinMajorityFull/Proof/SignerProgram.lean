import Refine.MoulinMajorityFull.Proof.PartyCalls
import Rust.MoulinMajorityFull.Funs.SignerParty
import Rust.Std.DefaultsSpec
/-! # The translated Signer as a program of the game on code

signerProgram E is the program of Proof.ClaimGame whose process is the translated signer::Signer. It runs at the
instance E g of the class of outside functions (MoulinMajority.Rust.Ext) at each table g. The claims take as premises that E
g has the tables g and that its reductions meet HeldLaws.

*Start.* Signer::new is not translated. A start runs Committee::from_bytes and forms the model of a host from the
seed, the hedge, the count and the Box. It then runs Participant::on, Signer::on and counting_from, the inner calls of
Signer::new. The Signer's number is 0, since each start is a new process.

*Calls.* Each call takes its Box into the host, forms the typed values from bytes, and calls the Signer.
Signer::withdraw is not translated, so withdraw and withdrawVouch make its inner call, withdraw_bytes.

*Values that an operator names.* The game's calls do not carry them, so the program forms them. approve_key_generation
gets the Signer's own committee hash and title. approve gets Kept from the key file, and the approvals of resharing
get from it the old committee's hash and the word that operators compare. vouch gets Kept from the party's own stored
share. So the code's tests of these values pass, and no bound rests on them. An attacker who holds the operators can
form each value. Main.Calls shows that the code refuses a wrong one with no change.

*Sizes.* A conversion fails if the value does not fit its word. The claims assume words of 64 bits, and the game gives
numbers below 2^64 and strings below 2^60 bytes. -/
open Common Rust
open MoulinMajority moulin_majority_full.signer.party moulin_majority_full.signer.values
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Classical
namespace SignerProgram

/-- Bytes as a slice. It fails unless the length fits a word. -/
def sliceOf (b : Bytes) : Result (Slice U8) := do let v ← vec b; ok (alloc.vec.Vec.deref v)
/-- A number as a u64. It fails from 2^64 on. -/
def u64Of (n : ℕ) : Result U64 := if _h : n < 2 ^ 64 then ok ⟨BitVec.ofNat 64 n⟩ else fail .panic
/-- A number as a usize. It fails unless the number fits. -/
def usizeOf (n : ℕ) : Result Usize := if _h : n ≤ Usize.max then ok ⟨BitVec.ofNat _ n⟩ else fail .panic
/-- A handle as the Signer's Run. Each pair of 64-bit numbers serves, also one that no call gave. -/
def handleOf (h : ℕ × ℕ) : Result signer.party.Run := do let a ← u64Of h.1; let b ← u64Of h.2; ok (a, b)

/-- An operator's call shows whether it passed. -/
def wordShown (r : core.result.Result Unit error.Error) : Shown := .word (r matches .Ok _)
/-- A start shows its handle and first message, and an error shows neither. -/
def startedShown : core.result.Result (signer.party.Run × alloc.vec.Vec U8) error.Error → Shown
  | .Ok (r, m) => .started (some (r.1.val, UScalar.val (r.2 : U64))) (msgOf (bytes m.val))
  | .Err _ => .started none none
/-- A step shows the message or the report that it gives. Send, Last, Complaint and Reshared show alike, so no claim binds
which of them the code gives. Ready, Missed and each error show as no message. -/
def nextShown : core.result.Result Next error.Error → Shown
  | .Ok (.Send m) | .Ok (.Last m) | .Ok (.Complaint m) | .Ok (.Reshared m) => .sent (msgOf (bytes m.val))
  | .Ok (.Report r) => .report (bytes r.val)
  | _ => .sent none
/-- A disclosure shows its bytes, and an error shows as no message. -/
def shownShown : core.result.Result (alloc.vec.Vec U8) error.Error → Shown
  | .Ok m => .sent (msgOf (bytes m.val))
  | .Err _ => .sent none

/-- The host of a new process, whose source has not failed, with the fresh values, the faults and the disk of the Box. -/
def hostOf (seed hedge : Bytes) (count : ℕ) (box : Box) : participant.host.Host :=
  (⟨fun i => seed.getD i.val 0, hedge, count, box.tape, if box.fault.fails then 0 else 3, true, box.disk, box.faults⟩ :
    Host)

/-- The start of a process. It gives none if the count is 2^64 or more or the committee is refused. It fails unless seed
and hedge have 64 bytes each. -/
def start [X : Rust.Ext] (seed hedge committee : Bytes) (count : ℕ) (box : Box) : Result (Option Signer) := do
  if ¬ count < 2 ^ 64 then ok none else do
  let rs ← sliceOf committee
  let made ← Committee.from_bytes rs
  match (made : core.result.Result Committee error.Error) with
  | .Err _ => ok none
  | .Ok r =>
    if seed.length = 64 ∧ hedge.length = 64 then do
      let rb ← Committee.as_bytes r
      let m ← participant.Participant.on (hostOf seed hedge count box) rb
      match m with
      | none => fail .panic
      | some m => do
        let s ← Signer.on m 0#u64 r
        let c ← u64Of count
        let s ← Signer.counting_from s c
        ok (some s)
    else fail .panic

/-- GroupKey::from_stored on the bytes of a key file. -/
def keyOf [X : Rust.Ext] (file : Bytes) : Result (core.result.Result signer.values.GroupKey error.Error) := do
  let s ← sliceOf file
  signer.values.GroupKey.from_stored s

/-- Kept as formed from the key itself: its committee's hash, its tr and its title. -/
def keptOf [X : Rust.Ext] (k : signer.values.GroupKey) : Result signer.values.Kept := do
  let h ← Committee.hash k.reported.committee
  let t ← Committee.title k.reported.committee
  signer.values.Kept.new h k.hash t

/-- The operators' calls, where a key file or a message that does not read gives a refusal with no change. vouch gets
zeros for Kept if the party holds no share of the report, and is then refused. The names that a withdrawal returns do
not show. The local function reshare is approve_resharing, or approve_joining if joins is set, with the old
committee's hash and resharing_word formed from the key file and the new committee. -/
def word [X : Rust.Ext] (s : Signer) : Public → Result (Shown × Signer)
  | .approveKey => do
    let (r, s) ← Signer.approve_key_generation s s.committee s.title
    ok (wordShown r, s)
  | .approve file c m => do
    let kr ← keyOf file
    match kr with
    | .Err _ => ok (.word false, s)
    | .Ok k => do
      let kept ← keptOf k
      let cs ← sliceOf c; let ms ← sliceOf m
      let mr ← signer.values.Message.new cs ms
      match mr with
      | .Err _ => ok (.word false, s)
      | .Ok msg => do let (r, s) ← Signer.approve s k kept msg; ok (wordShown r, s)
  | .vouch rb => do
    let rep ← vec rb
    let rs ← sliceOf rb
    let own ← Signer.own_kept s rs
    let kept : signer.values.Kept := match own with
      | some (_, _, kept) => kept
      | none => Array.repeat 3#usize (Array.repeat 64#usize 0#u8)
    let (r, s) ← Signer.vouch s rep kept
    ok (.word (r matches .Ok _), s)
  | .withdraw c m => do
    let cs ← sliceOf c; let ms ← sliceOf m
    let mr ← signer.values.Message.new cs ms
    match mr with
    | .Err _ => ok (.word false, s)
    | .Ok msg => do let (_, s) ← Signer.withdraw_bytes s (alloc.vec.Vec.deref msg); ok (.word true, s)
  | .withdrawVouch rb => do
    let rs ← sliceOf rb
    let h ← key_share.holding rs
    let (_, s) ← Signer.withdraw_bytes s (alloc.vec.Vec.deref h)
    ok (.word true, s)
  | .withdrawVouches => do
    let (_, s) ← Signer.withdraw_vouches s
    ok (.word true, s)
  | .approveResharing file new runs => word.reshare s false file new runs
  | .approveJoining file new runs => word.reshare s true file new runs
  | _ => ok (.word false, s)
where
  reshare (s : Signer) (joins : Bool) (file new : Bytes) (runs : ℕ) : Result (Shown × Signer) := do
    if ¬ runs < 2 ^ 64 then ok (.word false, s) else do
    let kr ← keyOf file
    match kr with
    | .Err _ => ok (.word false, s)
    | .Ok k => do
      let ns ← sliceOf new
      let nr ← Committee.from_bytes ns
      match nr with
      | .Err _ => ok (.word false, s)
      | .Ok n => do
        let old ← Committee.hash k.reported.committee
        let t ← Committee.title k.reported.committee
        let nh ← Committee.hash n
        let w ← resharing_word t old nh k.hash
        let u ← u64Of runs
        let (r, s) ← if joins then Signer.approve_joining s k old n w u
          else Signer.approve_resharing s k old n w u
        ok (wordShown r, s)

/-- A call of the Signer, after its Box has entered the host. -/
def call [X : Rust.Ext] (x : Public) (box : Box) (s : Signer) : Result (Shown × Signer) := do
  let s := { s with participant := { s.participant with host := (Host.enter s.participant.host box : Host) } }
  match x with
  | .start d => do let t ← vec d; let (r, s) ← Signer.start s t; ok (startedShown r, s)
  | .join d => do let t ← vec d; let (r, s) ← Signer.join s t; ok (startedShown r, s)
  | .openSigning h o => do
    let b ← handleOf h; let op ← vec o
    let (r, s) ← Signer.open_signing s b op; ok (startedShown r, s)
  | .step h c p f => do
    let r ← handleOf h; let cv ← vec c; let pv ← vec p; let fl ← usizeOf f
    let (n, s) ← Signer.step s r ⟨⟨cv⟩, pv, fl⟩; ok (nextShown n, s)
  | .disclose h => do let r ← handleOf h; let (m, s) ← Signer.disclose s r; ok (shownShown m, s)
  | .abort h => do let r ← handleOf h; let s ← Signer.«end» s r; ok (.sent none, s)
  | w => word s w
end SignerProgram

/-- The translated Signer as a program, at the instance E g at each table g. Its disk is the disk of its host. -/
def signerProgram {G : Setup} (E : Tables → Rust.Ext) : Program G where
  σ _ := Signer
  start g seed hedge committee c box := SignerProgram.start (X := E g) seed hedge committee c box
  call g x box s := SignerProgram.call (X := E g) x box s
  disk _ s := Host.files s.participant.host
end Refine.MoulinMajorityFull
