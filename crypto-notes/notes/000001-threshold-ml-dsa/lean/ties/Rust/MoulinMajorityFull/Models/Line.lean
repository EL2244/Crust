import Rust.MoulinMajorityFull.Funs.EngineMod
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
/-! # The model of link/line.rs

A run reaches its caller and its process through Line alone. A call takes its answer from the answers that the run has
had. Once these are used up, a call on the host is made on the host, and a trade stops the line. The translated code
then gets an error from the trade, and the step of the run reads where the line stopped. On a stopped line each call
on the host gives a fixed value and changes nothing, and the step drops what follows the stop. A call on the host from
a line that has none (the coordinator's replay) panics in Rust, and fails here. The test that 64 fresh bytes are not
all zero lies in signer/values.rs, which wraps the source outside the translation; the model meets it in the host's
own definition of a read that succeeds. -/
open Common Refine.MoulinMajorityFull Rust
open moulin_majority_full.engine
open Aeneas Aeneas.Std Result Refine.MoulinMajorityFull

namespace moulin_majority_full.link.line
/-- A reply as the model takes it. -/
def got (r : Option link.Reply) : Got := r.map fun x => (bytes x.common.val.val, bytes x.private.val, x.round.val)
/-- A reply of the model as Rust's. It fails unless each length and the round number fit a word. -/
def reply : Got → Result (Option link.Reply)
  | none => ok none
  | some (c, p, n) => do
    let common ← vec c
    let priv ← vec p
    if n ≤ Usize.max then ok (some { common := ⟨common⟩, «private» := priv, round := ⟨BitVec.ofNat _ n⟩ }) else fail .panic
/-- An outgoing message as the model takes it. -/
def sent (m : Option (alloc.vec.Vec U8)) : Option Bytes := m.map fun v => bytes v.val

namespace Line
variable [X : MoulinMajority.Rust.Ext]
/-- The line has no process, as in the coordinator's replay. -/
def bare (l : Line) : Bool := l.host.isNone && !l.stopped
/-- Sends a message and takes the answer. A stopped line gives NoRun, which the one caller passes on and the step of the
run drops. -/
def trade (l : Line) (message : Option (alloc.vec.Vec U8)) :
    Result (core.result.Result (Option link.Reply) End × Line) :=
  match Refine.MoulinMajorityFull.Line.trade l (sent message) with
  | (some r, l') => do let r ← reply r; ok (.Ok r, l')
  | (none, l') => ok (.Err .NoRun, l')
/-- Leaves a last message for the caller, a disclosure or a complaint. -/
def leave (l : Line) (word : Option (alloc.vec.Vec U8)) : Result Line := ok (Refine.MoulinMajorityFull.Line.leave l (sent word))
/-- A stream of fresh bytes, G("source", new bytes, hedge, count), at the least unused count that is the purpose modulo 4,
or Source if the read failed. -/
def fresh (l : Line) (purpose : U64) : Result (core.result.Result hash.Stream End × Line) :=
  if bare l then fail .panic else
  match Refine.MoulinMajorityFull.Line.fresh l purpose.val with
  | (some (.fresh (some y)), l') => ok (.Ok (hash.opened 136#usize (X.calls.g (MoulinMajority.label "source") y)), l')
  | (_, l') => ok (.Err .Source, l')
/-- Marks the source as failed if a half of the draws is zero, and gives Source if the source has failed by now. -/
def filled (l : Line) (draws : DrawKey) : Result (core.result.Result DrawKey End × Line) := do
  if bare l then fail .panic else
  let empty ← DrawKey.empty draws
  match Refine.MoulinMajorityFull.Line.filled l empty with
  | (some (.sound true), l') => ok (.Ok draws, l')
  | (_, l') => ok (.Err .Source, l')
/-- Whether the disk is known to hold no stored share under this hash of a committee. -/
def lacks (l : Line) (committee : Std.Array U8 64#usize) : Result (Bool × Line) :=
  if bare l then fail .panic else
  match Refine.MoulinMajorityFull.Line.lacks l (_root_.Rust.fixed 64 committee.val) with
  | (some (.lacks b), l') => ok (b, l')
  | (_, l') => ok (false, l')
/-- Writes a stored share under a new name, and gives true once the bytes last. -/
def create (l : Line) (committee : Std.Array U8 64#usize) (stored : Slice U8) : Result (Bool × Line) :=
  if bare l then fail .panic else
  match Refine.MoulinMajorityFull.Line.create l (_root_.Rust.fixed 64 committee.val) (bytes stored.val) with
  | (some (.create b), l') => ok (b, l')
  | (_, l') => ok (false, l')
/-- The secret that a ciphertext carries under the host key. It fails unless the ciphertext has 1,568 bytes, where Rust
panics. -/
def decapsulate (l : Line) (ciphertext : Slice U8) : Result (secret.Secret (Std.Array U8 32#usize) × Line) :=
  if bare l || ciphertext.val.length != 1568 then fail .panic else
  match Line.dec X.toTables l (bytes ciphertext.val) with
  | (some (.dec k), l') => ok (arr 32#usize k, l')
  | (_, l') => ok (arr 32#usize 0, l')
end Line
end moulin_majority_full.link.line
