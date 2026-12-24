import Refine.MoulinUnaided.Statement.Channel
import Common.Channels.Statement.Wire
import MoulinUnaided.Statement.Scheme
/-! # Coins, commitments, tosses and the MAC check on bytes

Sections 3.1, 3.3 and 5 of specs/moulin-unaided.md. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common _root_.Moulin _root_.MoulinUnaided Classical

/-! ## Coins -/
inductive Key | early | dither | check
  deriving DecidableEq
def Key.title : Key → Bytes | early => ascii "early" | dither => ascii "dither" | check => ascii "check"
/-- The long-term secret hk, the session's string until sid is known, and then three keys, each until it is erased. -/
structure Coins where (hk : Bytes) (st : Option Bytes) (key : Key → Option Bytes)
/-- The coordinator has no coins. -/
def Coins.empty : Coins := ⟨[], none, fun _ => none⟩
/-- A value that an earlier step left. -/
def due {α : Type} : Option α → Except Abort α | some a => .ok a | none => .error .OutOfTurn
variable (O : Calls)
namespace Coins
variable (c : Coins)
def nonce (task : List Bytes) : Except Abort Bytes := do
  pure ((O.prf c.hk (purpose "nonce") ((← due c.st) :: task)).first 64)
def derive (sid : Bytes) : Except Abort Coins := do
  let st ← due c.st
  pure ⟨c.hk, none, fun k => some ((O.prf c.hk (purpose "coins") [st, sid, k.title]).first 64)⟩
def stream (k : Key) (step : String) (n : ℕ) (input : List Bytes) : Except Abort Stream := do
  pure (O.prf (← due (c.key k)) (purpose "draw") (ascii step :: le 2 n :: input))
def bytes (k : Key) (step : String) (n : ℕ) (input : List Bytes) : Except Abort Bytes := (·.first 64) <$> c.stream O k step n input
def erase (k : Key) : Coins := { c with key := Function.update c.key k none }
end Coins

/-! ## Commitments and tosses -/
def xor (a b : Bytes) : Bytes := List.zipWith (fun x y => .ofNat 256 (x.val ^^^ y.val)) a b
/-- The first 64 bytes and the next n bytes of G for the sender's number j, the name of the opening echo and rnd. -/
def veil (sid j title rnd : Bytes) (n : ℕ) : Bytes × Bytes :=
  let y := (O.g (purpose "commit") [sid, j, title, rnd]).first (64 + n); (y.take 64, y.drop 64)
def commit (sid j title x rnd : Bytes) : Bytes := let v := veil O sid j title rnd x.length; v.1 ++ xor v.2 x
/-- The n bytes under the commitment c, if rnd opens it. -/
def uncommit (sid j title c rnd : Bytes) (n : ℕ) : Option Bytes :=
  let v := veil O sid j title rnd n
  if c.length = 64 + n ∧ v.1 = c.take 64 then some (xor v.2 (c.drop 64)) else none
def tossName (ι : ℕ) : Bytes := ascii ("toss-" ++ toString ι)
/-- An opened toss: sid, its number and its total. -/
structure Coin where (sid : Bytes) (number : ℕ) (total : Bytes)
def Coin.stream (c : Coin) (i r : ℕ) : Stream := O.g (purpose "toss") [c.sid, le 2 c.number, c.total, le 2 i, le 2 r]
/-- A party's commitments to its pieces of the tosses ιs, and their openings. -/
def tossing (ch : Chan) (c : Coins) (ιs : List ℕ) : Except Abort (Bytes × List Bytes) := do
  let l ← ιs.mapM fun ι => do
    let piece ← c.bytes O .early "piece" ι []; let rnd ← c.bytes O .early "toss-rnd" ι []
    pure (commit O ch.sid (ch.parties.number ch.place) (tossName ι) piece rnd, rnd)
  pure (l.flatMap (·.1), l.map (·.2))
/-- Toss ι, from commitment k in each sender's entry of field i of the reply l, and the openings in field i' of l' (C5). -/
def toss (sid : Bytes) (l : Landed) (i k : ℕ) (l' : Landed) (i' ι : ℕ) : Except Abort Coin := do
  let senders := (l.fields[i]?.map fun f => l.parties.places f.src).getD []
  let pieces := senders.map fun j =>
    uncommit O sid (l.parties.number j) (tossName ι) (((l.entry i j).drop (128 * k)).take 128) (l'.entry i' j) 64
  check .Opening (∀ x ∈ pieces, x.isSome)
  pure ⟨sid, ι, le 64 (pieces.map fun x => Nat.ofDigits 256 ((x.getD []).map Fin.val)).sum⟩

/-! ## The MAC check -/
def echo (title : String) (entry : List Form) (src dst : Side) : Field := ⟨.echo (ascii title), entry, entry, src, dst⟩
/-- A check after its first round: the name of its opening echo, and at a signer the opening of its commitment. -/
structure Checking where (title : String) (rnd : Option Bytes)
/-- A signer pads its check share δ, and echoes a commitment to it. Others follow in silence. -/
def Checking.start (ch : Chan) (commits opens : String) : Option (Coins × F) → Except Abort (Checking × Round)
  | none => pure (⟨opens, none⟩, ⟨[echo commits [.bytes 81] .signers .signers], [[]]⟩)
  | some (c, δ) => do
    let x := packMod (ch.pad O "check" [ch.dg] (List.ofFn (coords δ)))
    let rnd ← c.bytes O .check "check-rnd" 0 [ch.dg, x]
    pure (⟨opens, some rnd⟩, ⟨[echo commits [.bytes 81] .signers .signers],
      [commit O ch.sid (ch.parties.number ch.place) (ascii opens) x rnd]⟩)
/-- The round of openings, with further fields and this party's entries for them. -/
def Checking.open (k : Checking) (beside : Round) : Round :=
  ⟨echo k.title [.bytes 64] .signers .signers :: beside.fields, k.rnd.getD [] :: beside.data⟩
/-- The share that the opening of the signer at place j gives. -/
def Checking.share (k : Checking) (sid : Bytes) (commits opens : Landed) (j : ℕ) : Option F := do
  let x ← uncommit O sid (opens.parties.number j) (ascii k.title) (commits.entry 0 j) (opens.entry 0 j) 17
  if Fits [.mod P 3] x then some (coords.symm fun a => (readMod P x).getD a 0) else none
/-- At a signer: each opening meets its commitment (C5), and the shares sum to 0 (C6). -/
def Checking.settle (k : Checking) (sid : Bytes) (commits opens : Landed) : Except Abort Unit :=
  if k.rnd = none then pure () else do
    let xs := (opens.parties.places .signers).map (k.share O sid commits opens)
    check .Opening (∀ x ∈ xs, x.isSome)
    check .MacCheck ((xs.map (·.getD 0)).sum = 0)
end Refine.MoulinUnaided.Wire
