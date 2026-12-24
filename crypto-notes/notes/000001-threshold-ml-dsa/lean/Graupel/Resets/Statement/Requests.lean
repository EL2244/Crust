import Graupel.Adaptive.Whole.Statement.Imitate
import Graupel.Resets.Statement.Game
/-! # Graupel under copies: requests on single attempts

A request names a party and all that its process has seen, and no process. A message is computed when it is first asked
for, and it is repeated later. The file gives the requests and the rules under which they are answered (Code.serve). The
rules hold public data alone, with the keys that corrupt parties share. The games of the proof and the layer imitate
share the rules and differ in a Code. The data of batches, views and padded inputs are those of the adaptive reductions
(Adaptive.Whole.Statement.Requests).

A request is refused, and the flag bad is set, if it would pass a cap, if two data have one digest, if one list gives two
batches, if w would be fixed on a list that no party kept before its own opening, or if a second view would be completed
for one attempt and round. Some tests range over all data. Each is a lookup in a table with finitely many entries, and it
reads no secret. The lists of values μ, the test frees and the flag bad serve the games of the proof: no reply depends on
them. -/
noncomputable section
namespace Graupel.Resets.Wide
export Graupel.Proof.Sign (Name Top Public Output raised)
export Graupel.Proof.Up (Stem Pads Seeds seals handle)
export Graupel.Falls.Sums (Place)
export Graupel.Falls.Wide (Fixed Content Input At Live Handle Edge Toss part lead behind)
open Classical Finset Function Common Graupel.Proof
open Graupel.Falls (Book)
variable {Z σ β : Type} {R : Z → Type} {E : Evaluator}

/-! ## Public data -/
/-- The hash and the PRF, the threshold, the number of parties and the table, with the corrupt parties and the keys of all
pairs. Only the keys of pairs with a corrupt party are read. -/
structure Setting (E : Evaluator) extends Falls.Wide.Setting E where (C : Finset Party) (K : Party × Party → Key)
instance : Coe (Setting E) (Falls.Wide.Setting E) := ⟨(·.toSetting)⟩
/-- What a caller gets at the start: the public data, the shares of the corrupt parties and the keys. -/
abbrev Handed := Public engine × (Party → Option RQ) × (Party × Party → Key)
/-- A pad, in its part of a quadruple. -/
def lift : (k : Masked) → k.Pad → Pads | .w, v => (v, 0) | .value, v => (0, v, 0) | .lock, v => (0, 0, v, 0) | .response, v => (0, 0, 0, v)
namespace Setting
variable (P : Setting E)
/-- The honest signers of a set, and of an input. -/
def honest (S : Finset Party) : Finset Party := S \ P.C
def among (x : Input E) : Finset Party := P.honest x.set
/-- The signed pads of party j with the corrupt signers of the input x. -/
def toward (x : Input E) (j : Party) : Pads := lift x.masked
  (∑ k ∈ x.set ∩ P.C, Up.signed j k (P.F.prf (P.K (min j k, max j k)) (.pad (min j k) (max j k) x.masked (x.context P))))
/-- The gate value of the pair i, k for the key of i on the view d. -/
def value (d : Digest) (i k : Party) : Key := P.F.prf (P.K (min i k, max i k)) (.gate (min i k) (max i k) d i)
/-- The xor of the values of the corrupt signers of S for the key of i. -/
def shift (d : Digest) (S : Finset Party) (i : Party) : Key :=
  ((List.finRange 128).filterMap fun k => if k ∈ S ∩ P.C then some (P.value d i k) else none).foldl xor 0
end Setting

/-! ## The rules' memory -/
/-- A start: its number and its commitment to the coin. -/
structure Slot where (no : ℕ) (c : Digest)
/-- A list that a start keeps: the number of its first block, and what the coin gave. -/
structure Held (E : Evaluator) where (no : ℕ) (B : Option (Fixed E))
/-- One attempt at step W2: the party, the view of step W1, the openers and the attempt. -/
structure Spot (E : Evaluator) where (j : Party) (W : Content E) (o : Seeds) (a : Attempt)
/-- The counts of starts, of blocks on kept lists and of attempts whose w was fixed. The starts, the lists that they keep,
and the string and number of each bound batch. The first answer to each step: the block, commitment and body, the
message, the masked openers with the gate values, the pick, and the shares. The view on which w was fixed. The openers
that are known, the commitments that were opened, the tasks, the lists on which a coin was first opened, the batches
tossed on such lists, the views, the record on pads, the values μ of opened and of released messages, and the flag. -/
structure Memory (E : Evaluator) where
  (starts next count : ℕ) (slot : Start → Option Slot) (kept : Start × ByParty Digest → Option (Held E))
  (bound : Party × Fixed E → Option (Seed × ℕ)) (fixed : Party × Fixed E × Attempt → Option (E.Block × Digest × Rounded))
  (asked : Party × Content E → Option Bytes) (sent : Party × Content E → Option (ByAttempt Opener × ByParty Key))
  (steered : Spot E → Option (Option Pick)) (told : Spot E → Option ValueShare)
  (closed : Spot E × ByAttempt (Fin P4) → Option (LockShare × ResponseShare))
  (settled : Fixed E × Attempt → Option (Content E)) (opener : Handle → Option Opener) (opened : Handle → Bool)
  (tasks : List Task) (listed : List (Task × ByParty Digest)) (born : List (Fixed E)) (views : List (Content E))
  (book : Book (Input E)) (mus freed : List Bytes) (bad : Bool)
/-- The empty memory. -/
def Memory.start : Memory E := ⟨0, 0, 0, fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => none,
  fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => false, [], [], [], [], .start, [], [], false⟩
variable (P : Setting E)
namespace Memory
variable (m : Memory E)
/-- The flag is set. -/
def spoil : Memory E := { m with bad := true }
/-- The data of an attempt on which j has committed, with the handle and the commitment. -/
def at' (j : Party) (B : Fixed E) (a : Attempt) : Option (At E × Handle × Digest) := do
  let b ← m.bound (j, B); let f ← m.fixed (j, B, a); let h ← handle (some a.position) (b.2 + a / 7)
  pure (⟨j, b.1, B, a, f.1⟩, h, f.2.1)
/-- The same once a challenge is picked. -/
def live (z : Spot E) : Option (Live E) := do
  let u ← m.at' z.j z.W.toFixed z.a; let p ← m.steered z; let p ← p
  pure ⟨u.1, z.W, z.o, p⟩
/-- The commitment under the handle h is opened with o. -/
def opens (h : Handle) (o : Opener) : Memory E := { m with opener := update m.opener h (some o), opened := update m.opened h true }
/-- The start x keeps the list L, which takes the next numbers. -/
def keep (x : Start) (L : ByParty Digest) : Memory E :=
  { m with next := m.next + x.task.extra + 1, kept := update m.kept (x, L) (some ⟨m.next, none⟩) }
/-- The list gave another batch before, the party is bound to this batch under another string, or another bound batch has
the same identifier. -/
def Twice (x : Start) (y : Held E) (B : Fixed E) : Prop := (∃ B' ∈ y.B, B' ≠ B) ∨ (∃ b ∈ m.bound (x.party, B), b.1 ≠ x.string) ∨
  ∃ k B', (m.bound (k, B')).isSome ∧ B' ≠ B ∧ B'.rid P = B.rid P
/-- The start x gets the batch B, and is bound to it if all blocks pass. -/
def toss (x : Start) (y : Held E) (B : Fixed E) : Memory E := { m with
  kept := update m.kept (x, B.L) (some ⟨y.no, some B⟩)
  born := if (B.t, B.L) ∈ m.listed then B :: m.born else m.born
  bound := if ∀ b ∈ B.blocks, E.passes b then update m.bound (x.party, B) (some (x.string, y.no)) else m.bound }
/-- On the view W, w is fixed and all honest commitments are opened. -/
def Shown (W : Content E) : Prop := ∀ a ∈ W.I, m.settled (W.toFixed, a) = some W ∧
  ∀ k ∈ P.honest W.t.signers, ∃ u ∈ m.at' k W.toFixed a, m.opened u.2.1
/-- All honest signers of x but j have sent on it. -/
def Last (x : Input E) (j : Party) : Prop := (P.among x).erase j ⊆ m.book.sent x
/-- Another input in use has the name of x. -/
def Clashes (x : Input E) : Prop := ∃ y ∈ m.book.seen, y ≠ x ∧ y.name P = x.name P
/-- The message of j on x may not leave: the name is taken, or it would complete a second input of its kind for the attempt. -/
def Bars (x : Input E) (j : Party) : Prop := m.Clashes P x ∨ m.Last P x j ∧ ∃ y ∈ m.book.seen, y ≠ x ∧ y.batch = x.batch ∧
  y.attempt = x.attempt ∧ y.masked = x.masked ∧ P.among y ⊆ m.book.sent y
/-- The record after j sent on x. -/
def send (x : Input E) (j : Party) : Memory E := { m with book := m.book.send (Falls.Wide.Input.name P) P.among x j }
end Memory

/-! ## Requests and rules -/
/-- The requests. A batch is named by its start and list until it is bound, and then by its data. -/
inductive Call (E : Evaluator)
  | ora (z : Oracle) | coin (x : Start) | reveal (x : Start) (L : ByParty Digest)
  | toss (x : Start) (L : ByParty Digest) (o : ByParty Opener) | fix (j : Party) (B : Fixed E) (a : Attempt)
  | ask (j : Party) (B : Fixed E) (x : Bodies) (I : Finset Attempt) (msg : Bytes) | settle (W : Content E) (a : Attempt)
  | unseal (j : Party) (W : Content E) (a : Attempt) | emit (j : Party) (W : Content E)
  | steer (z : Spot E) | tell (z : Spot E) | close (z : Spot E) (v' : ByAttempt (Fin P4))
/-- The replies, where none is a refusal or a failed test. -/
abbrev Call.Reply : Call E → Type
  | ora z => z.Ans | coin _ => Option Digest | reveal .. => Option Opener | toss .. => Option (Fixed E)
  | fix .. => Option (Digest × Rounded) | ask .. => Option Bytes | settle .. | .unseal .. => Unit
  | emit .. => Option (ByAttempt Opener × ByParty Key) | steer _ => Option (Option Pick) | tell _ => Option ValueShare
  | close .. => Option (LockShare × ResponseShare)
/-- Marks oracle calls. -/
def Call.isOra : Call E → Bool | ora _ => true | _ => false
/-- The parts in which the games and the layer differ, with a state σ of their own. Some read the memory before the step. -/
structure Code (R : Z → Type) (E : Evaluator) (σ : Type) where
  /-- The oracles below, the commitment oracle, the coin's oracle and the gate's oracle. -/
  (up : (z : Top) → Prog Z R (z.Ans engine)) (commit : Stem → Opener → σ → Prog Z R (Digest × Digest × Rounded))
  (coin : Memory E → Digest → ByParty Digest → List Digest → σ → Prog Z R (Digest × σ))
  (gate : Digest → Party → Key → Attempt → σ → Prog Z R Opener)
  /-- Commits to a piece of the coin or to w, opens such a commitment, and tests an opener. -/
  (lot : Handle → Start → Digest → σ → Prog Z R (Digest × σ)) (fix : Handle → At E → σ → Prog Z R ((Digest × Rounded) × σ))
  (bare : Handle → Start → Digest → σ → Prog Z R (Opener × σ)) («unseal» : Handle → At E → σ → Prog Z R (Opener × σ))
  (test : Stem → Digest → Opener → σ → Prog Z R (Option (Digest × Rounded) × σ))
  /-- The steps of signing. emit gives the masked openers and the gate values for the honest signers. -/
  (settle : Memory E → Content E → Attempt → σ → Prog Z R σ) (free : Digest → Party → Attempt → Opener → σ → Prog Z R σ)
  (emit : Party → Seed → Content E → σ → Prog Z R ((ByAttempt Opener × ByParty Key) × σ))
  (tell : Memory E → Live E → σ → Prog Z R (ValueShare × σ))
  (close : Memory E → Live E → ByAttempt (Fin P4) → Fin P4 → σ → Prog Z R ((LockShare × ResponseShare) × σ))
  /-- The test for a release at one party. Only the games of the proof read it. -/
  frees : Live E → Fin P4 → Prop
variable (c : Code R E σ)
/-- The oracles of the game. -/
def Code.oracle (m : Memory E) (s : σ) : (z : Oracle) → Prog Z R (z.Ans × σ)
  | .H x => (·, s) <$> c.up (.inl (.inl (.inl (.h x))))
  | .expandA ρ => (·, s) <$> c.up (.inr (.a ρ))
  | .halvesSk seed => (·, s) <$> c.up (.inr (.main seed))
  | .halvesOk seed => (·, s) <$> c.up (.inr (.sub seed))
  | .coinCommit tid i o => (fun y => ((y.1, y.2.1), s)) <$> c.commit (.coin tid i) o s
  | .coin tid L pieces => c.coin m tid L pieces s
  | .blockId coin b => (·, s) <$> c.up (.inl (.inr (.name coin b)))
  | .streams id => (·, s) <$> c.up (.inl (.inr (.gen id)))
  | .wCommit rid a i o => (fun y => ((y.1, y.2.2), s)) <$> c.commit (.w rid a i) o s
  | .gate view i κ a => (·, s) <$> c.gate view i κ a s
  | .lockMatrix rid a ct tag => (·, s) <$> c.up (.inl (.inl (.inr ⟨((rid, a), ct), tag⟩)))
  | .zMask rid a i uk => (·, s) <$> c.up (.inl (.inl (.inl (.hide (rid, a) i uk))))
/-- Tests the openers o of the parties of l against the list L, and gives the streams of the tests that pass. -/
def Code.tests (stem : Party → Stem) (L : ByParty Digest) (o : ByParty Opener) :
    List Party → σ → Prog Z R (ByParty (Digest × Rounded) × σ)
  | [], s => pure (fun _ => none, s)
  | k :: l, s => c.test (stem k) ((L k).getD 0) ((o k).getD 0) s >>= fun r =>
      (fun t => (update t.1 k r.1, t.2)) <$> Code.tests stem L o l r.2
/-- The masked openers of j on W if it is the only honest signer. Its key is then known to the corrupt signers. -/
def Code.alone (m : Memory E) (j : Party) (W : Content E) (s : σ) : Prog Z R (ByAttempt Opener) := each 56 fun a =>
  if a ∈ W.I then (fun u => some (xor (((m.at' j W.toFixed a).bind fun y => m.opener y.2.1).getD 0) u)) <$>
    c.gate (W.view P) j (P.shift (W.view P) W.t.signers j) a s else pure none
/-- The memory after a lock was given to all honest signers: μ is listed if the test holds at each of them. -/
def Code.note (m : Memory E) (z : Spot E) (l' : Fin P4) : Memory E :=
  if ∀ k ∈ P.honest z.W.t.signers, ∃ y ∈ m.live { z with j := k }, c.frees y l' then { m with freed := z.W.μ :: m.freed } else m
/-- The rules. -/
def Code.serve : (x : Call E) → Memory E × σ → Prog Z R (x.Reply × Memory E × σ)
  | .ora z, (m, s) => (fun r => (r.1, m, r.2)) <$> c.oracle m s z
  -- B1 and B2. Before its first opening, the party names the entries of the list by one test each.
  | .coin x, (m, s) => if x.party ∈ P.honest x.task.signers ∧ P.n ≤ #x.task.signers then
      match m.slot x, handle none m.starts with
      | some y, _ => pure (some y.c, m, s)
      | none, some h => if ∃ t ∈ m.tasks, t ≠ x.task ∧ P.tid t = P.tid x.task then pure (none, m.spoil, s) else
          (fun r => (some r.1, { m with
            starts := m.starts + 1, slot := update m.slot x (some ⟨m.starts, r.1⟩), tasks := x.task :: m.tasks }, r.2)) <$>
            c.lot h x (P.tid x.task) s
      | none, none => pure (none, m.spoil, s)
    else pure (none, m, s)
  | .reveal x L, (m, s) => match (do let y ← m.slot x; let h ← handle none y.no; pure (y, h)) with
    | some (y, h) => if On (· ∈ x.task.signers) L ∧ L x.party = some y.c then
        if (m.kept (x, L)).isSome then pure (m.opener h, m, s)
        else if ¬ m.next + x.task.extra < caps.blocks then pure (none, m.spoil, s)
        else if m.opened h then pure (m.opener h, m.keep x L, s) else do
          let t ← c.tests (.coin (P.tid x.task)) L (fun _ => none) x.task.signers.sort s
          let r ← c.bare h x (P.tid x.task) t.2
          pure (some r.1, { (m.keep x L).opens h r.1 with listed := (x.task, L) :: m.listed }, r.2)
      else pure (none, m, s)
    | none => pure (none, m, s)
  -- B3 and B4.
  | .toss x L o, (m, s) => match m.kept (x, L) with
    | some y => do
        let t := x.task
        let r ← c.tests (.coin (P.tid t)) L o t.signers.sort s
        if ∀ k ∈ t.signers, (r.1 k).isSome then do
          let coin ← c.coin m (P.tid t) L (t.signers.sort.map fun k => ((r.1 k).getD 0).1) r.2
          let α ← Up.streams c.up coin.1 t.extra
          let B : Fixed E := ⟨t, L, coin.1, List.ofFn fun b => E.eval P.T (α b)⟩
          pure (if m.Twice P x y B then (none, m.spoil, coin.2) else (some B, m.toss x y B, coin.2))
        else pure (none, m, r.2)
    | none => pure (none, m, s)
  | .fix j B a, (m, s) => match m.fixed (j, B, a), (do
      let b ← m.bound (j, B); let block ← B.blocks[a.val / 7]?; let h ← handle (some a.position) (b.2 + a / 7)
      pure ((⟨j, b.1, B, a, block⟩ : At E), h)) with
    | some f, _ => pure (some f.2, m, s)
    | none, some u => (fun r => (some r.1, { m with fixed := update m.fixed (j, B, a) (some (u.1.b, r.1)) }, r.2)) <$> c.fix u.2 u.1 s
    | none, none => pure (none, m, s)
  -- W1: take the attempts, fix w once all honest signers have taken them on one view, open, and send.
  | .ask j B x I msg, (m, s) => if I.Nonempty ∧ ∀ a ∈ I, On (· ∈ B.t.signers) (x a).2 ∧ ∃ u ∈ m.at' j B a, (x a).2 j = some u.2.2 then
      (fun μ => let W : Content E := ⟨B, x, I, μ⟩
        if ∃ W' ∈ m.views, W' ≠ W ∧ W'.view P = W.view P then (none, m.spoil, s) else (some μ, { m with
          asked := update m.asked (j, W) (some ((m.asked (j, W)).getD msg)), views := W :: m.views }, s)) <$>
        digest (Up.hashing c.up) P.T.pk msg
    else pure (none, m, s)
  | .settle W a, (m, s) => let H := P.honest W.t.signers
    if a ∈ W.I ∧ H.Nonempty ∧ (∀ k ∈ H, (m.asked (k, W)).isSome) ∧ m.settled (W.toFixed, a) ≠ some W then
      if m.settled (W.toFixed, a) = none ∧ W.toFixed ∈ m.born ∧ m.count < caps.tries ∧ ¬ m.Clashes P (.w W.toFixed a) then
        (fun s => ((), { m with
          settled := update m.settled (W.toFixed, a) (some W), count := m.count + 1
          book := m.book.all (Falls.Wide.Input.name P) P.among (.w W.toFixed a), mus := W.μ :: m.mus }, s)) <$> c.settle m W a s
      else pure ((), m.spoil, s)
    else pure ((), m, s)
  | .unseal j W a, (m, s) => match m.at' j W.toFixed a with
    | some (u, h, _) => if ¬ m.opened h ∧ m.settled (W.toFixed, a) = some W then do
        let r ← (m.opener h).elim (c.unseal h u s) fun o => pure (o, s)
        (fun s => ((), m.opens h r.1, s)) <$> c.free (W.view P) j a r.1 r.2
      else pure ((), m, s)
    | none => pure ((), m, s)
  | .emit j W, (m, s) => match m.sent (j, W), m.bound (j, W.toFixed) with
    | some y, _ => pure (some y, m, s)
    | none, some b => let H := P.honest W.t.signers
      if (m.asked (j, W)).isSome ∧ ((∀ k ∈ H.erase j, (m.sent (k, W)).isSome) → m.Shown P W) then
        (fun r => let y := (r.1.1, fun k => if k ∈ W.t.signers ∩ P.C then some (P.value (W.view P) k j) else r.1.2 k)
          (some y, { m with sent := update m.sent (j, W) (some y) }, r.2)) <$>
          if (H.erase j).Nonempty then c.emit j b.1 W s else (fun u => ((u, fun _ => none), s)) <$> c.alone P m j W s
      else pure (none, m, s)
    | none, none => pure (none, m, s)
  -- W2. If the party's own commitment is not opened, its opener is fetched only if the given one passes the test.
  | .steer z, (m, s) => match m.steered z, m.at' z.j z.W.toFixed z.a with
    | some p, _ => pure (some p, m, s)
    | none, some (u, h, _) => if (m.sent (z.j, z.W)).isSome ∧ z.a ∈ z.W.I then do
        let t ← c.tests (.w (z.W.rid P) z.a) (z.W.x z.a).2 (z.o z.a) z.W.t.signers.sort s
        if ∀ k ∈ z.W.t.signers, (t.1 k).isSome then do
          let r ← (m.opener h).elim (c.unseal h u t.2) fun r => pure (r, t.2)
          let m := { m with opener := update m.opener h (some r.1) }
          if z.o z.a z.j = some r.1 then
            (fun p => (some p, { m with steered := update m.steered z (some p) }, r.2)) <$>
              Up.steer c.up P.T.A z.W.μ ((z.W.x z.a).1 - ∑ k ∈ z.W.t.signers, ((t.1 k).getD 0).2)
          else pure (none, m, r.2)
        else pure (none, m, t.2)
      else pure (none, m, s)
    | none, none => pure (none, m, s)
  | .tell z, (m, s) => match m.told z, m.live z with
    | some v, _ => pure (some v, m, s)
    | none, some y => if m.Bars P (y.onValue P) z.j then pure (none, m.spoil, s) else
        (fun r => (some r.1, { m.send P (y.onValue P) z.j with told := update m.told z (some r.1) }, r.2)) <$> c.tell m y s
    | none, none => pure (none, m, s)
  -- W3. The input on z comes before that on the lock.
  | .close z v', (m, s) => match m.closed (z, v'), m.live z, v' z.a with
    | some v, _, _ => pure (some v, m, s)
    | none, some y, some l' => if (m.told z).isSome then
        if m.Bars P (y.onResponse P v') z.j ∨ m.Bars P (y.onLock P v' l') z.j then pure (none, m.spoil, s) else
          (fun r => let m' := { (m.send P (y.onResponse P v') z.j).send P (y.onLock P v' l') z.j with
              closed := update m.closed (z, v') (some r.1) }
            (some r.1, if m.Last P (y.onLock P v' l') z.j then c.note P m' z l' else m', r.2)) <$> c.close m y v' l' s
      else pure (none, m, s)
    | none, _, _ => pure (none, m, s)
end Graupel.Resets.Wide
