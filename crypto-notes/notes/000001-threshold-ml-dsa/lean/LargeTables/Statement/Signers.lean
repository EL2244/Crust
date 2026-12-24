import LargeTables.Statement.Vault

/-! # Frazil for large groups: honest holders, the gates of the ideal steps, and the game

The adversary plays the corrupt set C, the coordinator and the network. The *book* holds the marks and lists of the honest holders (sections 3 and 4 of
proofs/frazil-large.md) and the record of who has called what. It holds no secret that has not shown.

* No batch reads an item, so a batch is the making of its items, and a pass is the act hold.
* H₊ answers only after the key, which the adversary can ask for first.
* A party keeps a list under the name of its coin. A view holds the list and all replies and counts so far, in place of their digest.
* A message is the formatted M' of Verify_internal, of any form. Each message that is handed to List counts as approved. A second or malformed message is refused and closes nothing, and the adversary may
  close a list at any time.
* The numbers show also on a false coin, as in the ideal steps of Frazil. The messages do not show them there.
* Steps 1 to 3 are List, Number and Release.
* Frazil's ideal steps let the honest members of C⁺ reclaim on the adversary's word. Here their own keys are hidden, so they do not.
* There is one key, so the test on kid is built in. The coordinator's last step, which forms z and the hint, is the adversary's own. -/
noncomputable section
namespace LargeTables
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Plus Item Position firstAdmitted)
open MoulinCores (Chal)
open Moulin (Digits)
variable (p : Profile)

/-- The mark of an item at a party. An attempt *waits* from the pass until the party takes w*. A list is named by its coin. -/
inductive Mark | waits | free | listed (n : Name) | spent
/-- A list, the reported coin from step 2 on, the reported numbers from step 3 on, and the count of bodies in each request of step 3. -/
structure View where
  list : Listing p
  toss : Option p.Toss := none
  numbers : List Long := []
  counts : List ℕ := []
/-- A list at a party: the view and the challenges of its positions. -/
structure Open where (view : View p) (chals : List Chal := [])
/-- The record of a complete list: its coin, the challenges and true numbers once step 2 is complete, whether the coin was reported truly, the numbers
of positions that may be asked for and that were asked for, and the position that passed. -/
structure Record where
  (list : Listing p) (toss : p.Toss) (numbers : List (Chal × Long) := []) (true : Prop := False) (ready asked : ℕ := 0) (passed : Option ℕ := none)

structure Book where
  key : Option Public := none
  keyed : Prop := False
  (made : Set Item := ∅) (committed : Set Name := ∅)
  mark : p.Party → Item → Option Mark := fun _ _ => none
  /-- The value w* that a party took. -/
  took : p.Party → Name → Digits := 0
  lists : p.Party → Name → Option (Open p) := fun _ _ => none
  /-- All views on which a party has sent a message. -/
  called : p.Party → Set (View p) := fun _ => ∅
  records : Name → Option (Record p) := fun _ => none
  /-- The messages of complete lists: all honest members of one set of T have listed the message on one list, which takes T - f or more approvals. It
  counts as signed from then on, also if nothing is released. -/
  signed : List Bytes := []
  tries : ℕ := 0

/-- The calls of the adversary beside the hash. A request of step 3 names a count of bodies, and the first one also the numbers. -/
inductive Call
  | key | nonce (a : Name) | kit (κ : Name) | coin (n : Name) | commit (a : Name) (split : Split p) | plus (κ : p.Toss) (l : Listing p) (i : ℕ)
  | hold (j : p.Party) (y : Item) | take (j : p.Party) (a : Name) (w : Digits)
  | list (j : p.Party) (l : Listing p) | number (j : p.Party) (n : Name) (toss : p.Toss)
  | release (j : p.Party) (n : Name) (numbers : List Long) (count : ℕ)
  | ask (n : Name) | reclaim (j : p.Party) (n i : ℕ) | close (j : p.Party) (n : Name) | spend (j : p.Party) (y : Item) | restart (j : p.Party)
variable {p} in
/-- A refused call gets none, and a step that is sent gets the view. The last honest call of a step on one view shows the coin, or the numbers D. -/
abbrev Call.Reply : Call p → Type
  | key => Option Public | commit .. => Option (Vec 5 Fq × Vec 6 Fq) | plus .. => Plus | list .. => Option (Option p.Toss)
  | number .. => Option (Open p × Option (List Long)) | release .. => Option (Open p) | ask _ => Option (Option (Vec 5 Fq)) | _ => Unit
/-- Code that calls the hash and the vault. -/
abbrev Code := Prog (Bytes ⊕ Ask p) (Two (fun _ => Out) Ask.Reply)

variable {p}
def hash (x : Bytes) : Code p Out := call (R := Two (fun _ => Out) Ask.Reply) (.inl x)
def vault (x : Ask p) : Code p x.Reply := call (R := Two (fun _ => Out) Ask.Reply) (.inr x)
/-- All items of a list: its coin, attempts and kits. -/
def Listing.all (l : Listing p) : List Item := .coin l.coin :: l.items
/-- Pick at position i, with the reported coin. -/
def pick (k : Public) (l : Listing p) (toss : p.Toss) (i : ℕ) : Code p (Option Chal) := match l.positions[i]? with
  | none => pure none
  | some x => do
    let y ← vault (.plus toss l i); let mu ← digest hash k.pk l.msg
    firstAdmitted <$> each 16 fun j => Prod.snd <$> challengeOf hash mu (p.base.candidate k.1.2 x.commit y j)
/-- The number of bodies that were sent. -/
def View.sent (v : View p) : ℕ := v.counts.sum

namespace Book
variable (C : Finset p.Party) (Q : ℕ) (B : Book p)
def setMarks (j : p.Party) (f : Item → Option Mark) : Book p := { B with mark := update B.mark j f }
/-- Forgets a list, frees its items that meet keep, and spends the others. -/
def leave (j : p.Party) (n : Name) (keep : Item → Prop) : Book p :=
  { B.setMarks j fun y => if B.mark j y = some (.listed n) then some (if keep y then .free else .spent) else B.mark j y with
    lists := update B.lists j (update (B.lists j) n none) }
/-- After a showing on position i: the attempts at later positions are freed, and nothing else is. -/
def free (j : p.Party) (n i : ℕ) : Book p :=
  B.leave j n fun y => ∃ o ∈ B.lists j n, ∃ x ∈ o.view.list.positions.drop (i + 1), y = .attempt x.attempt
/-- Party j sends on a view of the list n. -/
def send (j : p.Party) (n : Name) (o : Open p) : Book p :=
  { B with lists := update B.lists j (update (B.lists j) n (some o)), called := update B.called j (insert o.view (B.called j)) }
def note (n : Name) (r : Record p) : Book p := { B with records := update B.records n (some r) }
/-- All honest signers of the list have sent on this view. -/
def Agreed (v : View p) : Prop := ∀ l ∈ v.list.signers \ C, v ∈ B.called l
/-- What j holds after a request of step 3, if it may answer: step 2 is sent, the first request holds one number for each position, and
1 or more bodies are asked for and left. -/
def next (j : p.Party) (n : Name) (numbers : List Long) (count : ℕ) : Option (Open p) := (B.lists j n).bind fun o =>
  let v := o.view; let first := v.counts = []
  if v.toss ≠ none ∧ (first → numbers.length = v.list.positions.length) ∧ 0 < count ∧ v.sent + count ≤ v.list.positions.length then
    some ⟨{ v with numbers := if first then numbers else v.numbers, counts := v.counts ++ [count] }, o.chals⟩
  else none

/-- One call under the public key k. -/
def act (k : Public) : (x : Call p) → Code p (x.Reply × Book p)
  | .key => pure (some k, B)
  | .nonce a => if .attempt a ∈ B.made then pure ((), B) else (fun _ => ((), { B with made := insert (.attempt a) B.made })) <$> vault (.nonce a)
  | .kit κ => if .kit κ ∈ B.made then pure ((), B) else (fun _ => ((), { B with made := insert (.kit κ) B.made })) <$> vault (.kit κ)
  | .coin n => if .coin n ∈ B.made then pure ((), B) else (fun _ => ((), { B with made := insert (.coin n) B.made })) <$> vault (.coin n)
  | .commit a split => if .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q then
      (fun e => (some e, { B with committed := insert a B.committed, tries := B.tries + 1 })) <$> vault (.commit a C (split.fixed C a))
    else pure (none, B)
  | .plus κ l i => (·, B) <$> vault (.plus κ l i)
  | .hold j y => pure ((), if j ∉ C ∧ y ∈ B.made ∧ B.mark j y = none then
      B.setMarks j (update (B.mark j) y (some (match y with | .attempt _ => .waits | _ => .free))) else B)
  | .take j a w => pure ((), if B.mark j (.attempt a) = some .waits ∧ a ∈ B.committed then
      { B.setMarks j (update (B.mark j) (.attempt a) (some .free)) with took := update B.took j (update (B.took j) a w) } else B)
  -- Step 1. The call of the last honest signer on one list completes it.
  | .list j l => if #l.signers = p.T ∧ j ∈ l.signers ∧ l.positions ≠ [] ∧ l.positions.length ≤ p.most ∧ l.items.Nodup ∧
        (∀ y ∈ l.all, B.mark j y = some .free) ∧ ∀ x ∈ l.positions, B.took j x.attempt = x.commit then
      let B := (B.setMarks j fun y => if y ∈ l.all then some (.listed l.coin) else B.mark j y).send j l.coin { view := { list := l } }
      if B.Agreed C { list := l } then
        (fun κ => (some (some κ), { B.note l.coin { list := l, toss := κ } with signed := l.msg :: B.signed })) <$> vault (.complete l)
      else pure (some none, B)
    else pure (none, B)
  -- Step 2 runs Pick for all positions, and closes at any none.
  | .number j n toss => (B.lists j n).elim (pure (none, B)) fun o => let l := o.view.list
      if o.view.toss = none then do
        let picks ← (List.range l.positions.length).mapM (pick k l toss)
        if none ∈ picks then pure (none, B.leave j n fun _ => False) else
          let o : Open p := ⟨{ list := l, toss := some toss }, picks.filterMap id⟩
          let B := B.send j n o
          (B.records n).elim (pure (some (o, none), B)) fun r => if B.Agreed C o.view then do
              let D : List Long ← (l.positions.zip o.chals).mapM fun x => vault (.number x.1.attempt x.1.kit x.2)
              pure (some (o, some D), B.note n { r with numbers := o.chals.zip D, true := toss = r.toss })
            else pure (some (o, none), B)
      else pure (none, B)
  -- Step 3. With no chain the party closes the list.
  | .release j n numbers count => pure <| (B.next j n numbers count).elim (none, B) fun o =>
      let B := B.send j n o
      let B := (B.records n).elim B fun r =>
        if B.Agreed C o.view ∧ r.true ∧ o.view.numbers = r.numbers.map (·.2) then B.note n { r with ready := o.view.sent } else B
      (some o, if p.chain then B else B.leave j n fun _ => False)
  -- The positions are asked for in order, up to the first pass.
  | .ask n => (B.records n).elim (pure (none, B)) fun r => match r.list.positions[r.asked]?, r.numbers[r.asked]? with
      | some x, some y => if r.asked < r.ready ∧ r.passed = none then
          (fun z => (some z, B.note n { r with asked := r.asked + 1, passed := z.map fun _ => r.asked })) <$> vault (.verdict x.attempt x.kit y.1 y.2)
        else pure (none, B)
      | _, _ => pure (none, B)
  -- Reclaim on a position that has passed and whose body the party has sent.
  | .reclaim j n i => pure ((), if ∃ o ∈ B.lists j n, i < o.view.sent ∧ ∃ r ∈ B.records n, r.list = o.view.list ∧ r.passed = some i then
      B.free j n i else B)
  | .close j n => pure ((), B.leave j n fun _ => False)
  | .spend j y => pure ((), match B.mark j y with
    | some (.listed n) => B.leave j n fun _ => False
    | some _ => B.setMarks j (update (B.mark j) y (some .spent))
    | none => B)
  | .restart j => pure ((), { B.setMarks j fun y => (B.mark j y).map fun _ => .spent with lists := update B.lists j fun _ => none })
/-- The reply to a call before a key has passed its test. -/
def _root_.LargeTables.Call.refuse : (x : Call p) → x.Reply
  | .key | .commit .. | .list .. | .number .. | .release .. | .ask _ => none | .plus .. => 0
  | .nonce _ | .kit _ | .coin _ | .hold .. | .take .. | .reclaim .. | .close .. | .spend .. | .restart _ => ()
/-- One call of the adversary. All calls wait for a key that has passed its test. -/
def step (x : Call p) (B : Book p) : Code p (x.Reply × Book p) := match B.key with
  | some k => B.act C Q k x
  | none => match x with
    | .key => if B.keyed then pure (none, B) else (fun k => (k, { B with key := k, keyed := True })) <$> vault .key
    | x => pure (x.refuse, B)
end Book

/-! ## The game -/
variable (p) in
/-- The adversary calls the hash and the holders. -/
abbrev Adversary (α : Type) := Prog (Bytes ⊕ Call p) (Two (fun _ => Out) Call.Reply) α
variable (C : Finset p.Party) (Q : ℕ)
/-- The adversary with the honest holders around it. At most Q attempts are committed. -/
def around {α : Type} (A : Adversary p α) : Code p (α × Book p) :=
  A.serve (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => Book.step C Q x B) {}
/-- The vault under a key, beside the hash. -/
def keeper (key : Key) : (x : Bytes ⊕ Ask p) → Vault p → P (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => (·, V) <$> call x
  | .inr x, V => sample (Vault.answer key x V)
/-- The adversary wins with a signature that the stock verifier accepts under a key that passed its test, on a message that is not signed. -/
def game (A : Adversary p (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let (((msg, s), B), _) ← (around C Q A).serve (keeper key) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ msg ∉ B.signed)

end LargeTables
