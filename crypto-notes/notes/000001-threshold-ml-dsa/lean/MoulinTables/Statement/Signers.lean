import MoulinTables.Statement.Vault

/-! # Frazil in three rounds: honest preparers, the gates of the ideal steps, and the game

The adversary plays the corrupt set `C`, the coordinator and the network. The *book* holds the marks and lists of the honest preparers (section 3 of
proofs/frazil.md) and the record of who has called what. It holds no secret that has not shown. The set `C⁺ ⊇ C` of `f` holders enters in one
rule: its honest members reclaim when the adversary says.

* No batch reads an item of an earlier batch, so a batch is the making of its items, and a pass is the act `hold`.
* `H₊` answers only after the key, which the adversary can ask for first.
* A party keeps a list under the name of the coin that it spends. A view holds the list and all replies and numbers so far, in place of their digest.
* Each message that is handed to List counts as approved. A second or malformed message is refused and closes nothing, and the adversary may
  close a list at any time.
* Each key has a book of its own, so the test on `kid` is built in.
* The coordinator's last step, which forms `z` and the hint, is the adversary's own. -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open Moulin (Digits)
variable (p : Profile)

inductive Item | attempt (a : Name) | kit (κ : Name) | coin (n : Name)
/-- The mark of an item at a party. An attempt *waits* from the pass until the party takes `w*`. A list is named by its coin. -/
inductive Mark | waits | free | listed (n : Name) | masked (n : Name) | spent
/-- A list, the reported coin, and for each later request the reported numbers `D` and the number of further positions. -/
structure View where
  list : Listing p
  toss : Toss := 0
  steps : List (List Fp × ℕ) := []
/-- A list at a party: the view, the challenges of the masked positions, and the number of positions whose bodies were sent. -/
structure Open where (view : View p) (chals : List Chal := []) (sent : ℕ := 0)
/-- The record of a complete list: its coin, the challenges and true numbers of the positions whose Mask is complete, whether coin and numbers were
reported truly so far, the numbers of positions that may be asked for and that were asked for, and the position that passed. -/
structure Record where
  (list : Listing p) (toss : Toss) (masks : List (Chal × Fp) := []) (true : Prop := True) (ready asked : ℕ := 0) (passed : Option ℕ := none)

structure Book where
  key : Option Public := none
  keyed : Prop := False
  (made : Set Item := ∅) (committed : Set Name := ∅)
  mark : p.Party → Item → Option Mark := fun _ _ => none
  /-- The value `w*` that a party took. -/
  took : p.Party → Name → Digits := 0
  lists : p.Party → Name → Option (Open p) := fun _ _ => none
  /-- All views on which a party has sent a message. -/
  called : p.Party → Set (View p) := fun _ => ∅
  records : Name → Option (Record p) := fun _ => none
  /-- The messages of complete lists: all honest members of one set of `T` have listed the message on one list, which takes `T - f` or more approvals. It
  counts as signed from then on, also if nothing is released. -/
  signed : List Bytes := []
  tries : ℕ := 0

/-- The calls of the adversary beside the hash. `step` is a later request: the reported coin (read at the first one), the reported numbers and a
number of further positions. It is Mask, Release, or Release with a further Mask. -/
inductive Call
  | key | nonce (a : Name) (known : Fin p.seeds → Fin 256 → Short) | kit (κ : Name) (known : Fin p.seeds → Fp) | coin (n : Name)
  | commit (a : Name) (split : Split p) | plus (κ : Toss) (l : Listing p) (i : ℕ)
  | hold (j : p.Party) (y : Item) | take (j : p.Party) (a : Name) (w : Digits)
  | list (j : p.Party) (l : Listing p) | step (j : p.Party) (n : Name) (toss : Toss) (reply : List Fp) (more : ℕ)
  | ask (n : Name) | reclaim (j : p.Party) (n i : ℕ) | close (j : p.Party) (n : Name) | spend (j : p.Party) (y : Item) | restart (j : p.Party)
variable {p} in
/-- A refused call gets `none`. The last honest call of a step on one view shows the coin, or the new numbers `D`. -/
abbrev Call.Reply : Call p → Type
  | key => Option Public | nonce .. => Option (Fin 256 → Short) | kit .. => Option ((Fin p.seeds → Fp) × Dial)
  | commit .. => Option (Vec 5 Fq × Vec 6 Fq) | plus .. => Plus | list .. => Option (Option Toss) | step .. => Option (Option (List Fp))
  | ask _ => Option (Option (Vec 5 Fq)) | _ => Unit
/-- Code that calls the hash and the vault. -/
abbrev Code := Prog (Bytes ⊕ Ask p) (Two (fun _ => Out) Ask.Reply)

variable {p}
def hash (x : Bytes) : Code p Out := call (R := Two (fun _ => Out) Ask.Reply) (.inl x)
def vault (x : Ask p) : Code p x.Reply := call (R := Two (fun _ => Out) Ask.Reply) (.inr x)
/-- The items of the positions of a list. -/
def Listing.items (l : Listing p) : List Item := l.positions.flatMap fun x => [.attempt x.attempt, .kit x.kit]
/-- Pick at position `i`, with the reported coin. -/
def pick (k : Public) (l : Listing p) (toss : Toss) (i : ℕ) : Code p (Option Chal) := match l.positions[i]? with
  | none => pure none
  | some x => do
    let y ← vault (.plus toss l i); let mu ← digest hash k.pk l.msg
    firstAdmitted <$> each 16 fun j => Prod.snd <$> challengeOf hash mu (p.candidate k.1.2 x.commit y j)

namespace Book
variable (C C' : Finset p.Party) (Q : ℕ) (B : Book p)
def setMarks (j : p.Party) (f : Item → Option Mark) : Book p := { B with mark := update B.mark j f }
/-- The item is held by the list `n`. -/
def In (j : p.Party) (n : Name) (y : Item) : Prop := B.mark j y = some (.listed n) ∨ B.mark j y = some (.masked n)
/-- Forgets a list, frees its items that meet `keep`, and spends the others. -/
def leave (j : p.Party) (n : Name) (keep : Item → Prop) : Book p :=
  { B.setMarks j fun y => if B.In j n y then some (if keep y then .free else .spent) else B.mark j y with
    lists := update B.lists j (update (B.lists j) n none) }
/-- Party `j` sends on a view of the list `n`. -/
def send (j : p.Party) (n : Name) (o : Open p) : Book p :=
  { B with lists := update B.lists j (update (B.lists j) n (some o)), called := update B.called j (insert o.view (B.called j)) }
def note (n : Name) (r : Record p) : Book p := { B with records := update B.records n (some r) }
/-- All honest signers of the list have sent on this view. -/
def Agreed (v : View p) : Prop := ∀ l ∈ v.list.signers \ C, v ∈ B.called l

/-- One call under the public key `k`. -/
def act (k : Public) : (x : Call p) → Code p (x.Reply × Book p)
  | .key => pure (some k, B)
  | .nonce a known => if .attempt a ∈ B.made then pure (none, B) else
      (fun e => (some e, { B with made := insert (.attempt a) B.made })) <$> vault (.nonce a known)
  | .kit κ known => if .kit κ ∈ B.made then pure (none, B) else
      (fun e => (some e, { B with made := insert (.kit κ) B.made })) <$> vault (.kit κ known)
  | .coin n => if .coin n ∈ B.made then pure ((), B) else (fun _ => ((), { B with made := insert (.coin n) B.made })) <$> vault (.coin n)
  | .commit a split => if .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ split.Sums C a then
      (fun e => (some e, { B with committed := insert a B.committed, tries := B.tries + 1 })) <$> vault (.commit a C split)
    else pure (none, B)
  | .plus κ l i => (·, B) <$> vault (.plus κ l i)
  | .hold j y => pure ((), if j ∈ p.preparers \ C ∧ y ∈ B.made ∧ B.mark j y = none then
      B.setMarks j (update (B.mark j) y (some (match y with | .attempt _ => .waits | _ => .free))) else B)
  | .take j a w => pure ((), if B.mark j (.attempt a) = some .waits ∧ a ∈ B.committed then
      { B.setMarks j (update (B.mark j) (.attempt a) (some .free)) with took := update B.took j (update (B.took j) a w) } else B)
  -- Round 1. The call of the last honest signer on one list completes it.
  | .list j l => if l.signers ⊆ p.preparers ∧ #l.signers = p.T ∧ j ∈ l.signers ∧ l.positions ≠ [] ∧ l.positions.length ≤ 16 ∧ l.items.Nodup ∧
        B.mark j (.coin l.coin) = some .free ∧ (∀ y ∈ l.items, B.mark j y = some .free) ∧ ∀ x ∈ l.positions, B.took j x.attempt = x.commit then
      let B := (B.setMarks j fun y => if y = .coin l.coin then some .spent else if y ∈ l.items then some (.listed l.coin) else B.mark j y).send
        j l.coin { view := { list := l } }
      if B.Agreed C { list := l } then
        (fun κ => (some (some κ), { B.note l.coin { list := l, toss := κ } with signed := l.msg :: B.signed })) <$> vault (.complete l)
      else pure (some none, B)
    else pure (none, B)
  -- Rounds 2 and 3. The reply holds one number for each masked position that has no body yet.
  | .step j n toss reply more => (B.lists j n).elim (pure (none, B)) fun o => let l := o.view.list; let done := o.chals.length
      if reply.length = done - o.sent ∧ done + more ≤ l.positions.length ∧ 0 < reply.length + more then do
        let v : View p := ⟨l, if o.view.steps = [] then toss else o.view.toss, o.view.steps ++ [(reply, more)]⟩
        let picks ← (List.range' done more).mapM (pick k l v.toss)
        if none ∈ picks then pure (none, B.leave j n fun _ => False) else
          let chals := picks.filterMap id; let new := (l.positions.drop done).take more
          let B := (B.setMarks j fun y => if ∃ x ∈ new, y = .kit x.kit then some (.masked n) else B.mark j y).send j n ⟨v, o.chals ++ chals, done⟩
          (B.records n).elim (pure (some none, B)) fun r => if B.Agreed C v then do
              let D : List Fp ← (new.zip chals).mapM fun x => vault (.mask x.1.attempt x.1.kit x.2)
              let ok := r.true ∧ v.toss = r.toss ∧ reply = (r.masks.drop o.sent).map (·.2)
              pure (some (some D), B.note n { r with masks := r.masks ++ chals.zip D, true := ok, ready := if ok then done else r.ready })
            else pure (some none, B)
      else pure (none, B)
  -- The positions are asked for in order, up to the first pass.
  | .ask n => (B.records n).elim (pure (none, B)) fun r => match r.list.positions[r.asked]?, r.masks[r.asked]? with
      | some x, some y => if r.asked < r.ready ∧ r.passed = none then
          (fun z => (some z, B.note n { r with asked := r.asked + 1, passed := z.map fun _ => r.asked })) <$> vault (.verdict x.attempt x.kit y.1 y.2)
        else pure (none, B)
      | _, _ => pure (none, B)
  -- Reclaim on a position whose body the party has sent.
  | .reclaim j n i => pure ((), match B.lists j n with
    | some o => if i < o.sent ∧ (j ∈ C' ∨ ∃ r ∈ B.records n, r.list = o.view.list ∧ r.passed = some i) then
        B.leave j n fun y => B.mark j y = some (.listed n) ∧ ∃ x ∈ o.view.list.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit
      else B
    | none => B)
  | .close j n => pure ((), B.leave j n fun _ => False)
  | .spend j y => pure ((), match B.mark j y with
    | some (.listed n) | some (.masked n) => B.leave j n fun _ => False
    | some _ => B.setMarks j (update (B.mark j) y (some .spent))
    | none => B)
  | .restart j => pure ((), { B.setMarks j fun y => (B.mark j y).map fun _ => .spent with lists := update B.lists j fun _ => none })
/-- The reply to a call before a key has passed its test. -/
def _root_.MoulinTables.Call.refuse : (x : Call p) → x.Reply
  | .key | .nonce .. | .kit .. | .commit .. | .list .. | .step .. | .ask _ => none | .plus .. => 0
  | .coin _ | .hold .. | .take .. | .reclaim .. | .close .. | .spend .. | .restart _ => ()
/-- One call of the adversary. All calls wait for a key that has passed its test. -/
def step (x : Call p) (B : Book p) : Code p (x.Reply × Book p) := match B.key with
  | some k => B.act C C' Q k x
  | none => match x with
    | .key => if B.keyed then pure (none, B) else (fun k => (k, { B with key := k, keyed := True })) <$> vault .key
    | x => pure (x.refuse, B)
end Book

/-! ## The game -/
variable (p) in
/-- The adversary calls the hash and the preparers. -/
abbrev Adversary (α : Type) := Prog (Bytes ⊕ Call p) (Two (fun _ => Out) Call.Reply) α
variable (C C' : Finset p.Party) (Q : ℕ)
/-- The adversary with the honest preparers around it. At most `Q` attempts are committed. -/
def around {α : Type} (A : Adversary p α) : Code p (α × Book p) :=
  A.serve (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => Book.step C C' Q x B) {}
/-- The vault under a key, beside the hash. -/
def keeper (key : Key) : (x : Bytes ⊕ Ask p) → Vault p → P (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => (·, V) <$> call x
  | .inr x, V => sample (Vault.answer key x V)
/-- The adversary wins with a signature that the stock verifier accepts under a key that passed its test, on a message that is not signed. -/
def game (A : Adversary p (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let (((msg, s), B), _) ← (around C C' Q A).serve (keeper key) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ msg ∉ B.signed)

end MoulinTables
