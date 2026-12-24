import Graupel.Statement.Reductions.Handed
import Graupel.Statement.Reductions.PadPlaces
import Graupel.Statement.Reductions.Points
/-! # Graupel's reductions: the honest parties' public work

In the game on single attempts the adversary plays the coordinator and the corrupt parties, and an honest party
answers one request for each step of each attempt. The file gives these requests (`Call`), the public state of the
honest parties (`Memory`), and the layer `control`, which does their public work and passes each step on secrets below
as one call (`Op`). In the chain of layers it stands below `toWide` and above `toHanded`.

The code writes `tau` for the coin of a batch, `sid` for the digest of the coin toss, `rid` for the identifier of the
batch, `seals` for commitments, `tries` for attempts, `l` for the value v and `nb` for the number of blocks less one.
The requests follow the steps B1 to B4 and W1 to W3 of Protocol. -/
open Graupel.Proof.Commit Graupel.Proof.Up
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Closed Listed Ls PadName Pads Pick Seeds Stem Table Told Totals hashing joined seals steer streams)
export Graupel (Party)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Whole.Wide
export Graupel.Proof.Whole.Wide (Spot)
end Graupel.Proof.Two.Whole.Wide
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide
open Classical Finset Function Common
open Graupel.Proof.Two.Up
open Common (Layer Nothing)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Held (added)
open Graupel.Proof.Two.Up.Held (Rosters Values Rho)
variable {E : Engine} {S : Up.Setup E}

/-- A batch to prepare: its public data, the number of blocks less one, the number of the committee that signs, and the
number of the record that holds the shares. The last two are 0 in the claims on signing alone. -/
structure Task where (text : Whole.Task) (nb : Fin 8) (target name : ℕ)
/-- The signers of the task. -/
abbrev Task.set (U : Task) : Finset Graupel.Party := U.text.set
/-- What the identifier of a batch is made from: the task, the commitments to the coin, the coin, further bytes of each
block, a number, the attempts of the batch and the blocks in which they lie. The reductions take no further bytes, the
number 0 and all attempts. -/
structure Fixed (S : Up.Setup E) where
  (task : Task) (seals : Listed Dig) (tau : Dig) (parts : Fin 8 → Option (List Bytes)) (number : Fin 256)
  (asked : Finset (Fin 56)) (blocks : Fin 8 → Option S.Block)
/-- What a party has seen at step W1: the batch, the coordinator's reply to B4, the attempts that the request names, and
μ. -/
structure Content (S : Up.Setup E) extends Fixed S where (reply : Totals) (tries : Finset (Fin 56)) (mu : Bytes)
/-- The inputs of the collision-resistant hash: the task, the coin toss (`sid`), the batch (`bind`), the views after B4,
at W1, at W2 and at W3, ciphertexts, one half c1 of a ciphertext (`half`), and the hash of the encryption of v with
the hashes of five halves (`halves`). -/
inductive HashIn (S : Up.Setup E)
  | task (T : Task) | sid (task : Dig) (seals : Listed Dig) (tau : Dig) (parts : Fin 8 → Option (List Bytes))
  | bind (sid : Dig) (number : Fin 256) (set : Finset Graupel.Party) (tries : Finset (Fin 56)) (blocks : Fin 8 → Option S.Block)
  | ready (d : Dig) (r : Totals) | request (d : Dig) (tries : Finset (Fin 56)) (mu : Bytes) | seeds (d : Dig) (r : Seeds)
  | told (d : Dig) (r : Ls) | cts (l : List S.Ct) | half (c : S.R) | halves (d : Dig) (h : Fin 5 → Dig)
/-- The hash on these inputs, the first bytes of the input from which the coin is read, and the further bytes of a block. -/
structure Links (S : Up.Setup E) where (hash : HashIn S → Dig) (head : Dig → Listed Dig → Bytes) (part : S.Block → List Bytes)
/-- All that a padded message depends on in public. For w it is the batch and the attempt. For v it is the W1 data, the
openers, the attempt and a ciphertext, and for the lock and z also the reported values. The input for the lock also
holds the halves c1 of the lock's five ciphertexts. -/
inductive Input (S : Up.Setup E)
  | w (B : Fixed S) (i : Fin 56) | l (W : Content S) (r : Seeds) (i : Fin 56) (ct : S.Ct)
  | lock (W : Content S) (r : Seeds) (ls : Ls) (i : Fin 56) (ct : S.Ct) (c : Fin 5 → S.R)
  | z (W : Content S) (r : Seeds) (ls : Ls) (i : Fin 56) (ct : S.Ct)
variable (R : Rosters S) (N : Links S)
/-- The batch of an input. -/
def Input.batch : Input S → Fixed S | w B _ => B | l W .. | lock W .. | z W .. => W.toFixed
/-- The input for the digest of the coin toss: the digest of the task, the commitments to the coin, the coin and the
further bytes. -/
def Fixed.sidIn (B : Fixed S) : HashIn S := .sid (N.hash (.task B.task)) B.seals B.tau B.parts
/-- The digest of the coin toss. -/
def Fixed.sid (B : Fixed S) : Dig := N.hash (B.sidIn N)
/-- The input for the identifier of the batch. -/
def Fixed.ridIn (B : Fixed S) : HashIn S := .bind (B.sid N) B.number B.task.set B.asked B.blocks
/-- The identifier of the batch. -/
def Fixed.rid (B : Fixed S) : Dig := N.hash (B.ridIn N)
/-- The input for the view after the coordinator's reply to B4. -/
def Content.readyIn (W : Content S) : HashIn S := .ready (W.rid N) W.reply
/-- The input for the view at W1, which adds the attempts and μ. -/
def Content.requestIn (W : Content S) : HashIn S := .request (N.hash (W.readyIn N)) W.tries W.mu
/-- The input for the view at W2, which adds the openers. -/
def Content.seedsIn (W : Content S) (r : Seeds) : HashIn S := .seeds (N.hash (W.requestIn N)) r
/-- The input for the view at W3, which adds the reported values. -/
def Content.toldIn (W : Content S) (r : Seeds) (ls : Ls) : HashIn S := .told (N.hash (W.seedsIn N r)) ls
/-- The inputs for the views up to W2. Used in the proof alone. -/
def Content.chain (W : Content S) (r : Seeds) : List (HashIn S) := [W.readyIn N, W.requestIn N, W.seedsIn N r]
/-- What is hashed last for the lock: the hash of the encryption of v, and the hashes of the five halves. -/
def lockIn (ct : S.Ct) (c : Fin 5 → S.R) : HashIn S := .halves (N.hash (.cts [ct])) fun k => N.hash (.half (c k))
/-- The name of the pad for an input: the masked value, the digest of the view, the attempt, and the hash of the
ciphertext. For w the view is the identifier of the batch, and the last part is 0. For the lock the last part is the
hash of `lockIn`. -/
def Input.name : Input S → PadName
  | w B i => (.w, B.rid N, i, 0)
  | l W r i ct => (.l, N.hash (W.seedsIn N r), i, N.hash (.cts [ct]))
  | lock W r ls i ct c => (.lock, N.hash (W.toldIn N r ls), i, N.hash (lockIn N ct c))
  | z W r ls i ct => (.z, N.hash (W.toldIn N r ls), i, N.hash (.cts [ct]))
/-- Where the pads between honest parties are read for this input. Used in the proof alone. -/
def Input.spot (x : Input S) : Spot := ((x.batch.task.target, x.batch.task.text.record), x.name N)
/-- All inputs of the hash that lead to the name of the pad. Used in the proof alone. -/
def Input.hashed (x : Input S) : List (HashIn S) := .task x.batch.task :: x.batch.sidIn N :: x.batch.ridIn N :: match x with
  | w .. => []
  | l W r _ ct => .cts [ct] :: W.chain N r
  | lock W r ls _ ct c => lockIn N ct c :: .cts [ct] :: W.toldIn N r ls :: W.chain N r ++ (List.finRange 5).map fun k => .half (c k)
  | z W r ls _ ct => .cts [ct] :: W.toldIn N r ls :: W.chain N r
/-- The hash collides on two of the inputs that lead to these names. Used in the proof alone. -/
def Clash (x y : Input S) : Prop := ∃ a ∈ x.hashed N, ∃ b ∈ y.hashed N, a ≠ b ∧ N.hash a = N.hash b
/-- The honest signers of the task. -/
abbrev Task.hon (U : Task) : Finset Graupel.Party := U.set \ R.bad U.target
/-- The honest signers of the input's batch. -/
def Input.hon (x : Input S) : Finset Graupel.Party := x.batch.task.hon R

/-- One attempt at one party: the number of the run, the party, the attempt, its block, and the sum of the party's pads
toward corrupt signers at each name. -/
structure At (S : Up.Setup E) where (run : ℕ) (party : Graupel.Party) (i : Fin 56) (b : S.Block) (toward : PadName → Pads)
/-- The requests that the layers pass below: errors added to the table, a step of resharing, and a list of weighted
values. The reductions add the errors 0, and those for signing alone send no other request of this type. -/
inductive Pass (S : Up.Setup E) | add (e : E.sub.R) | hand (q : Held.Step S) | list (p : ℕ) (ρ : Held.Rho)
/-- The same request as a call of the game `handedWith`. -/
abbrev Pass.ask : Pass S → Held.Ask S | add e => .add e | hand q => .hand q | list p ρ => .list p ρ
/-- The calls that `control` makes: an oracle call, the commitment to a piece of the coin (`coin`) and its opening
(`reveal`), the test of an opener, the commitment to w (`fix`) and its opening (`opens`), the share of v (`tell`), the
lock with the share of z (`close`), and a request that passes. -/
inductive Op (C : Caps) (S : Up.Setup E)
  | ora (z : Ora (seals C E)) | coin (r : ℕ) (j : Graupel.Party) (T : Task) | reveal (r : ℕ) (j : Graupel.Party) (T : Task) (L : Listed Dig)
  | test (st : Stem) (c : Dig) (seed : Seed) | fix (a : At S) (B : Fixed S) | opens (a : At S) (W : Content S) (m : Bytes)
  | tell (a : At S) (W : Content S) (r : Seeds) (o : Pick) | close (a : At S) (W : Content S) (r : Seeds) (o : Pick) (ls : Ls) (l' : Fin P4)
  | pass (x : Pass S)
variable {C : Caps}
/-- A commitment to w comes with its body, an opening gives the opener, and a test that passes gives the stream. -/
abbrev Op.Reply : Op C S → Type
  | ora z => z.Ans | coin .. => Option Dig | reveal .. | opens .. => Option Seed | test .. => Option (Dig × Rounded)
  | fix .. => Option (Dig × Rounded) | tell .. => Told | close .. => Up.Closed | pass x => x.ask.Reply
/-- Marks the oracle calls. The layers of the claims after a tampered or an ideal key generation read it. -/
def Op.isOra : Op C S → Bool | ora _ => true | _ => false

/-- The requests of the game on single attempts. `b1` starts a run at a party and names its pads toward corrupt signers,
`b2` and `b3` bring the lists for the coin, `bind` names the attempts of the batch, `b4` asks for one commitment to w,
and `ready` brings the reply to B4. `w1` names attempts and a message, `opens` asks for one opener, `steer` brings the
openers and picks the challenge, `tell` asks for the share of v, and `close` brings the reported values. Oracle calls
and the requests of `Pass` complete the list. -/
inductive Call (C : Caps) (S : Up.Setup E)
  | ora (z : Ora (seals C E)) | b1 (j : Graupel.Party) (T : Task) (toward : PadName → Pads) | b2 (r : ℕ) (L : Listed Dig)
  | b3 (r : ℕ) (L : Listed Seed) | bind (r : ℕ) (n : Fin 256) (tries : Finset (Fin 56)) | b4 (r : ℕ) (i : Fin 56)
  | ready (r : ℕ) (x : Totals)
  | w1 (r : ℕ) (tries : Finset (Fin 56)) (m : Bytes) | opens (r : ℕ) (i : Fin 56) | steer (r : ℕ) (i : Fin 56) (x : Seeds)
  | tell (r : ℕ) (i : Fin 56) | close (r : ℕ) (i : Fin 56) (x : Ls) | pass (x : Pass S)
/-- `b1` gives the number of the run with the commitment, `b3` the coin, `w1` the identifier of the batch, and `steer` the
pick, if a challenge is good. A refusal is `none` or `false`. -/
abbrev Call.Reply : Call C S → Type
  | ora z => z.Ans | b1 .. => Option (ℕ × Dig) | b3 .. | w1 .. => Option Dig | b2 .. | opens .. => Option Seed
  | bind .. | ready .. => Bool
  | b4 .. => Option (Dig × Rounded) | steer .. => Option (Option Pick) | tell .. => Option Told | close .. => Option Up.Closed
  | pass x => Option x.ask.Reply
/-- Marks the oracle calls. The layers of the claims after a tampered or an ideal key generation read it. -/
def Call.isOra : Call C S → Bool | ora _ => true | _ => false
/-- The state of a run with its party: unused, committed to a piece of the coin, opened on a list of commitments, holding
blocks that pass, bound to its attempts, or ready with the reply to B4. -/
inductive Run (S : Up.Setup E)
  | none | sealed (j : Graupel.Party) (T : Task) (c : Dig) | listed (j : Graupel.Party) (T : Task) (L : Listed Dig)
  | held (j : Graupel.Party) (T : Task) (L : Listed Dig) (tau : Dig) (blocks : Fin 8 → Option S.Block)
  | fixed (j : Graupel.Party) (B : Fixed S) | ready (j : Graupel.Party) (B : Fixed S) (x : Totals)
/-- The task of a run that has started. -/
def Run.task : Run S → Option Task
  | none => .none | sealed _ U _ | listed _ U _ | held _ U .. => some U | fixed _ B | ready _ B _ => some B.task
/-- The state of an attempt in a run: unused, committed to w, named by a W1 request, opened, with a challenge picked, with
the share of v sent, or ended. -/
inductive Try (S : Up.Setup E)
  | new | fixed (a : At S) (c : Dig) | marked (a : At S) (W : Content S) (m : Bytes) | opened (a : At S) (W : Content S)
  | steered (a : At S) (W : Content S) (r : Seeds) (o : Pick) | told (a : At S) (W : Content S) (r : Seeds) (o : Pick) | over
/-- The added errors once they are named, the count of blocks started, which numbers the next run, the state of each run
with its pads toward corrupt signers, the state of each attempt, and the log of W1 steps. -/
structure Memory (S : Up.Setup E) where
  (e : Option E.sub.R) (next : ℕ) (run : ℕ → Run S) (toward : ℕ → PadName → Pads) (tries : ℕ → Fin 56 → Try S)
  (log : List (Graupel.Party × Content S))
/-- Sets the state of attempt `i` in run `r`. -/
def Memory.put (s : Memory S) (r : ℕ) (i : Fin 56) (x : Try S) : Memory S :=
  { s with tries := update s.tries r (update (s.tries r) i x) }

/-- Programs that make calls of `Op`. -/
abbrev Above (C : Caps) (S : Up.Setup E) := Prog (Op C S ⊕ Empty) (Two Op.Reply Nothing)
/-- One call below. -/
def op (x : Op C S) : Above C S x.Reply := call (Sum.inl x)
/-- A call of an oracle other than the commitment oracle. -/
def asking (z : Sign.Top) : Above C S (z.Ans E) := op (.ora (.inl z))
/-- Tests the opener of each party of `P` by one call, and gives all streams if each test passes. -/
def tested (P : Finset Graupel.Party) (st : Graupel.Party → Stem) (L : Listed Dig) (x : Listed Seed) : Above C S (Option (Graupel.Party → Dig × Rounded)) :=
  (fun y => if ∀ k ∈ P, (y k).isSome then some fun k => (y k).getD 0 else none) <$>
    each 128 fun k => if k ∈ P then op (.test (st k) ((L k).getD 0) ((x k).getD 0)) else pure none
/-- The answer to one request, on the table `T` with the added errors. `b1` is refused if the party is not an honest
signer, if the signers are too few or lie outside the committee, past the cap on blocks, and if an earlier run has
another task with the same digest, which takes a search over the runs. `b3` tests the openers, reads the coin and the
streams from the oracles and runs the evaluator on each block. It gives the coin also if a block fails its test, and
the run then stays in its state. `w1` computes μ and writes the log, and `steer` tests the openers, recovers the
rounded w and picks the challenge. -/
def answer (T : Table E) : (x : Call C S) → Memory S → Above C S (x.Reply × Memory S)
  | .ora z, s => (·, s) <$> op (.ora z)
  | .pass (.add e), s => if s.e.isNone ∧ R.spare e then (fun y => (some y, { s with e := some e })) <$> op (.pass (.add e))
      else pure (none, s)
  | .pass x, s => if s.e.isSome then (fun y => (some y, s)) <$> op (.pass x) else pure (none, s)
  | .b1 j U u, s => if s.e.isSome ∧ j ∈ U.hon R ∧ (R.at U.target).Takes U.set ∧ s.next + U.nb < C.blocks ∧
        ∀ r, ∀ U' ∈ (s.run r).task, N.hash (.task U') = N.hash (.task U) → U' = U then
      (fun c => (c.map (s.next, ·), c.elim s fun c => { s with
        next := s.next + U.nb + 1, run := update s.run s.next (.sealed j U c), toward := update s.toward s.next u })) <$>
        op (.coin s.next j U)
    else pure (none, s)
  | .b2 r L, s => match s.run r with
    | .sealed j U c => if L j = some c then (·, { s with run := update s.run r (.listed j U L) }) <$> op (.reveal r j U L)
      else pure (none, s)
    | _ => pure (none, s)
  | .b3 r x, s => match s.run r with
    | .listed j U L => tested U.set (.coin (N.hash (.task U))) L x >>= fun
      | none => pure (none, s)
      | some y => do
        let tau ← asking (.inl (.inr (.tau (N.head (N.hash (.task U)) L ++ joined U.set.sort fun k => (y k).1))))
        let α ← streams asking tau U.nb
        pure (some tau, if ∀ b, S.passes (S.eval T (α b)) then { s with run := update s.run r (.held j U L tau
          fun b => if h : b.val < U.nb + 1 then some (S.eval T (α ⟨b, h⟩)) else none) } else s)
    | _ => pure (none, s)
  | .bind r n I, s => pure <| match s.run r with
    | .held j U L tau v => if I.Nonempty ∧ ∀ i ∈ I, i.val < 7 * (U.nb + 1) then (true, { s with run := update s.run r (.fixed j
        ⟨U, L, tau, fun k => (v k).map N.part, n, I, fun k => if ∃ i ∈ I, i.val / 7 = k then v k else none⟩) }) else (false, s)
    | _ => (false, s)
  | .b4 r i, s => match s.run r, s.tries r i with
    | .fixed j B, .new => match if i ∈ B.asked then B.blocks (.ofNat 8 (i / 7)) else none with
      | some b => let a : At S := ⟨r, j, i, b, s.toward r⟩
          (fun y => (y, y.elim s fun y => s.put r i (.fixed a y.1))) <$> op (.fix a B)
      | none => pure (none, s)
    | _, _ => pure (none, s)
  | .ready r x, s => pure <| match s.run r with
    | .fixed j B => if ∀ i ∈ B.asked, ∃ a c, s.tries r i = .fixed a c ∧ (x i).2 j = some c then
        (true, { s with run := update s.run r (.ready j B x) }) else (false, s)
    | _ => (false, s)
  | .w1 r I m, s => match s.run r with
    | .ready j B x => if I.Nonempty ∧ ∀ i ∈ I, ∃ a c, s.tries r i = .fixed a c then
        (fun mu => let W : Content S := ⟨B, x, I, mu⟩; (some (B.rid N), { s with
          log := (j, W) :: s.log, tries := update s.tries r fun i => match s.tries r i with
            | .fixed a c => if i ∈ I then .marked a W m else .fixed a c
            | y => y })) <$> digest (hashing asking) T.pk m
      else pure (none, s)
    | _ => pure (none, s)
  | .opens r i, s => match s.tries r i with
    | .marked a W m => (·, s.put r i (.opened a W)) <$> op (.opens a W m)
    | _ => pure (none, s)
  | .steer r i x, s => match s.tries r i with
    | .opened a W => tested W.task.set (.w (W.rid N) i) (W.reply i).2 (x i) >>= fun
      | none => pure (none, s)
      | some y => (fun o => (some o, s.put r i (o.elim .over (.steered a W x)))) <$>
          steer asking T.A W.mu ((W.reply i).1 - ∑ k ∈ W.task.set, (y k).2)
    | _ => pure (none, s)
  | .tell r i, s => match s.tries r i with
    | .steered a W x o => (fun y => (some y, s.put r i (.told a W x o))) <$> op (.tell a W x o)
    | _ => pure (none, s)
  | .close r i ls, s => match s.tries r i, ls i with
    | .told a W x o, some l' => (fun y => (some y, s.put r i .over)) <$> op (.close a W x o ls l')
    | _, _ => pure (none, s)
/-- **The honest parties' public work.** The layer gets the table from below and gives the caller its published part with
the corrupt parties' shares. It keeps the state of each run and attempt, checks that a list of commitments holds the
party's own, derives the coin of a batch from the opened pieces, records the attempts that the caller names for a
batch, hashes the message and picks the challenge. It runs the evaluator and its test on each block of each run, so
once for each party and block. The caller must name the errors added to the table, once and among those that `spare`
allows, before any request other than an oracle call. A request that fails a check leaves the layer's state as it was,
so the layer drops no batch. `toWide` does that, and it also checks that each list of commitments or openers has
entries exactly for the signers. Each step that needs a party's share or private randomness goes below as one call:
the commitment to a piece of the coin and its opening, the commitment to w and its opening, the share of v, and the
lock with the share of z. Oracle calls, the added errors, tests of openers (one call for each signer), steps of
resharing and lists go below too. The layer has no private oracle and draws nothing. It returns the caller's output
with the log of W1 steps. -/
def _root_.Graupel.Reductions.control (C : Caps) (α : Type) : Layer (Given S) (Call.Reply (C := C) (S := S)) α (Table E × (Graupel.Party → S.Share))
    (Op.Reply (C := C) (S := S)) (α × List (Graupel.Party × Content S)) where
  σ := Table E × Memory S
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure ((i.1.toPublic, i.2), i.1, ⟨none, 0, fun _ => .none, 0, fun _ _ => .new, []⟩)
  host x s := (fun r => (r.1, s.1, r.2)) <$> answer R N (added s.1 (s.2.e.getD 0)) x s.2
  last o s := pure (o, s.2.log)
end Graupel.Proof.Two.Whole.Wide
