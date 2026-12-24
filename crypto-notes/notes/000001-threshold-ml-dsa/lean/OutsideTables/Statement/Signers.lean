import OutsideTables.Statement.Steps

/-! # Frazil for outside signers: honest signers, the gates of the ideal steps, and the game

The adversary plays the corrupt helpers `C`, the corrupt holders `Cs`, the coordinator and the network. The *book* holds the memory of the honest signers (sections 2
and 3 of proofs/outside-tables.md) and the record of who has called what. Three steps test told values against MACs or commitments: Take, the reply to List
and a showing. Such a step gets the outcome of this test as its *gate*. Here the functionality sets the gate (`Book.Lets`), and on messages the test does.

* No batch reads an item of an earlier batch, so a batch is the making of its items.
* Names and salts are ideal. A name of a batch stands for one request, which the adversary files once, and the `n`-th salt of a signer is the number `n`.
* A signer keeps a list under the name of the coin that it spends. A view holds the list and the told values in place of their digest.
* Each message that is handed to List counts as approved, for this list. A request names one position, and requests may follow each other in any order.
* A message is the formatted `M'`, and any string may be listed. Told values have one form by their types. The adversary may close a list or spend an item at any
  time, at one more move.
* There is one key, so the tests on `kid` are built in. `H₊` answers only after the key, which the adversary can ask for first.
* The coordinator's last step, which forms `z` and the hint, is the adversary's own. -/
noncomputable section
namespace OutsideTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Item Position Plus Split Short Dial Fp firstRank)
open Moulin (Digits)
variable (p : Profile)

/-- A request for a batch: `S`, the numbers of items, and a salt for each holder, also outside `S`. -/
structure Order where (signers : Finset p.Holder) (attempts kits coins : ℕ) (salt : p.Holder → ℕ)
/-- All commitments of a batch, by index and place: `cm⁰` and `cm¹` for an attempt (`false` for the reject token), and `cm` for a coin. -/
abbrev Sealed := (ℕ → p.Place → Bool → Word) × (ℕ → p.Place → Long)
/-- The mark of an item at a signer. A list is named by its coin. -/
inductive Mark | free | listed (n : Name) | masked (n : Name) | spent
/-- What Pick gives: `c̃`, the number of the offset and `c`. -/
structure Pick where (tilde : Bytes) (offset : Fin 8192) (chal : Chal)
/-- The record of a list at a signer: the seeds once they have passed their test, the picks of the masked positions, the told numbers `D*`, the answered
positions, and those where a showing of 0 has passed. -/
structure Open where
  list : Listing p
  seeds : Option (Seeds p) := none
  picks : List Pick := []
  told : ℕ → Option Fp := fun _ => none
  (answered refused : Set ℕ := ∅)
/-- The views on which the ideal steps are called. -/
inductive View | list (l : Listing p) | mask (l : Listing p) (i : ℕ) (π : Pick) | answer (l : Listing p) (i : ℕ) (π : Pick) (v : Fp)
/-- The record of a complete list at the functionality: the seeds, whether the adversary named seeds and not `⊥`, the views whose Mask is complete with the true
numbers, and the verdicts. -/
structure Record where
  (list : Listing p) (seeds : Seeds p) (named : Prop)
  masks : ℕ → Option (Pick × Fp) := fun _ => none
  verdicts : ℕ → Option Bool := fun _ => none

structure Book where
  key : Option Public := none
  keyed : Prop := False
  (made : Set Item := ∅) (committed : Set Name := ∅) (tries : ℕ := 0)
  orders : Name → Option (Order p) := fun _ => none
  /-- The number of salts that a signer has drawn. It stands for fresh bytes, so a restart keeps it. -/
  salts : p.Holder → ℕ := 0
  /-- The memory of a signer: its newest salt, live batches, marks, the values `w*` and commitments that it took, and its lists. -/
  (newest : p.Holder → Option ℕ := fun _ => none) (live : p.Holder → Set Name := fun _ => ∅)
  mark : p.Holder → Item → Mark := fun _ _ => .spent
  (took : p.Holder → Name → Digits := 0) (kept : p.Holder → Name → Sealed p := 0)
  lists : p.Holder → Name → Option (Open p) := fun _ _ => none
  /-- All views on which a signer has called. -/
  called : p.Holder → Set (View p) := fun _ => ∅
  records : Name → Option (Record p) := fun _ => none
  /-- The messages of complete lists: all honest members of one set of `T` holders have listed the message on one list. -/
  signed : List Bytes := []

/-- The calls of the adversary beside the hash. `drop` is a timeout, `list` names a coin, a message and pairs of an attempt and a kit, and `ask` asks the functionality
for a release. The value `named` is read at the last call on a list. -/
inductive Call
  | key | nonce (a : Name) (known : Fin p.seeds → Fin 256 → Short) | kit (κ : Name) (known : Fin p.seeds → Fp)
  | commit (a : Name) (split : Split p.helpers) | plus (e : Seeds p) (l : Listing p) (i : ℕ) | order (b : Name) (x : Order p)
  | draw (j : p.Holder) | join (j : p.Holder) (b : Name) | take (j : p.Holder) (b : Name) (w : ℕ → Digits) (s : Sealed p) | drop (j : p.Holder) (b : Name)
  | list (j : p.Holder) (n : Name) (msg : Bytes) (pairs : List (Name × Name)) (named : Option (Seeds p))
  | seeds (j : p.Holder) (n : Name) (e : Seeds p) | mask (j : p.Holder) (n i : ℕ) | «open» (j : p.Holder) (n i : ℕ) (v : Fp)
  | answer (j : p.Holder) (n i : ℕ) | respond (j : p.Holder) (n i : ℕ) | show (j : p.Holder) (n i : ℕ) (b : Bool)
  | ask (n i : ℕ) | close (j : p.Holder) (n : Name) | spend (j : p.Holder) (y : Item) | restart (j : p.Holder)
variable {p} in
/-- A refused call gets `none` or `False`, and a refused call of `H₊` gets 0. The last honest call of List or Mask on one view shows the seeds or the number `D`. -/
abbrev Call.Reply : Call p → Type
  | key => Option Public | nonce .. => Option (Fin 256 → Short) | kit .. => Option ((Fin p.seeds → Fp) × Dial) | commit .. => Option (Vec 6 Fq)
  | plus .. => Plus | draw _ => Option ℕ | list .. => Option (Option (Seeds p)) | mask .. => Option (Option Fp)
  | ask .. => Option (Option (Vec 5 Fq)) | _ => Prop
/-- Code that calls the hash and the vault. -/
abbrev Code := Prog (Bytes ⊕ Ask p) (Two (fun _ => Out) Ask.Reply)

variable {p}
def hash (x : Bytes) : Code p Out := call (R := Two (fun _ => Out) Ask.Reply) (.inl x)
def vault (x : Ask p) : Code p x.Reply := call (R := Two (fun _ => Out) Ask.Reply) (.inr x)
/-- The name of an item, and the name of its batch. -/
def named : Item → Name | .attempt a | .kit a | .coin a => a
def batch (y : Item) : Name := (named y).unpair.1
/-- `S` has `T` members, and the sizes are within the profile. -/
def Order.Fits (x : Order p) : Prop := #x.signers = p.T ∧ x.attempts ≤ p.most ∧ x.kits ≤ p.most ∧ x.coins ≤ p.most
/-- The item belongs to the batch `b` with this request. -/
def Order.Has (x : Order p) (b : Name) (y : Item) : Prop :=
  batch y = b ∧ (named y).unpair.2 < match y with | .attempt _ => x.attempts | .kit _ => x.kits | .coin _ => x.coins
/-- The items of the positions of a list. -/
def Listing.items (l : Listing p) : List Item := l.positions.flatMap fun x => [.attempt x.attempt, .kit x.kit]
def Listing.at (l : Listing p) (i : ℕ) : Position := l.positions.getD i ⟨0, 0, 0⟩
/-- Pick at position `i`, with the seeds `e`. -/
def pick (k : Public) (l : Listing p) (e : Seeds p) (i : ℕ) : Code p (Option Pick) := do
  let w := (l.at i).commit; let y ← vault (.plus e l i); let mu ← digest hash k.pk l.msg
  let c ← each 16 fun t => challengeOf hash mu (p.helpers.candidate k.1.2 w y t)
  pure ((firstRank fun t => (c t).2).map fun t => ⟨(c t).1, p.helpers.chosen k.1.2 w y t, (c t).2⟩)

namespace Book
variable (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (B : Book p)
def setMarks (j : p.Holder) (f : Item → Mark) : Book p := { B with mark := update B.mark j f }
/-- The list `n` still holds the item. -/
def In (j : p.Holder) (n : Name) (y : Item) : Prop := B.mark j y = .listed n ∨ B.mark j y = .masked n
/-- Forgets a list, frees its items that meet `keep`, and spends the others. -/
def leave (j : p.Holder) (n : Name) (keep : Item → Prop) : Book p :=
  { B.setMarks j fun y => if B.In j n y then (if keep y then .free else .spent) else B.mark j y with
    lists := update B.lists j (update (B.lists j) n none) }
/-- Closing spends all items that the list still holds. -/
def close (j : p.Holder) (n : Name) : Book p := B.leave j n fun _ => False
def put (j : p.Holder) (n : Name) (o : Open p) : Book p := { B with lists := update B.lists j (update (B.lists j) n (some o)) }
def calls (j : p.Holder) (v : View p) : Book p := { B with called := update B.called j (insert v (B.called j)) }
def note (n : Name) (r : Record p) : Book p := { B with records := update B.records n (some r) }
/-- All honest signers of the list have called on this view. -/
def Agreed (l : Listing p) (v : View p) : Prop := ∀ j ∈ l.signers \ Cs, v ∈ B.called j
/-- The set `S` of the batch of an item. -/
def setOf (y : Item) : Option (Finset p.Holder) := (B.orders (batch y)).map (·.signers)
/-- The list that `j` forms from a request and its memory. -/
def listing (j : p.Holder) (n : Name) (msg : Bytes) (pairs : List (Name × Name)) : Listing p :=
  ⟨(B.setOf (.coin n)).getD ∅, msg, n, (B.kept j (batch (.coin n))).2 n.unpair.2, pairs.map fun x => ⟨x.1, B.took j x.1, x.2⟩⟩
/-- A request on the list `n`. If `f` refuses, the list is closed. With no such list nothing happens. -/
def onList (j : p.Holder) (n : Name) (f : Open p → Option (Book p)) : Prop × Book p :=
  (B.lists j n).elim (False, B) fun o => (f o).elim (False, B.close j n) (True, ·)

/-- One call under the public key `k`. -/
def act (gate : Prop) (k : Public) : (x : Call p) → Code p (x.Reply × Book p)
  | .key => pure (some k, B)
  | .nonce a known => if .attempt a ∈ B.made then pure (none, B) else
      (fun e => (some e, { B with made := insert (.attempt a) B.made })) <$> vault (.nonce a known)
  | .kit κ known => if .kit κ ∈ B.made then pure (none, B) else
      (fun e => (some e, { B with made := insert (.kit κ) B.made })) <$> vault (.kit κ known)
  | .commit a split => if .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ split.Sums C a then
      (fun e => (some e, { B with committed := insert a B.committed, tries := B.tries + 1 })) <$> vault (.commit a C split)
    else pure (none, B)
  | .plus e l i => (·, B) <$> vault (.plus e l i)
  | .order b x => pure (if B.orders b = none then (True, { B with orders := update B.orders b (some x) }) else (False, B))
  | .draw j => pure (if j ∈ Cs then (none, B) else
      (some (B.salts j + 1), { B with salts := update B.salts j (B.salts j + 1), newest := update B.newest j (some (B.salts j + 1)) }))
  -- The request. The signer forgets its salt, and the batch is live.
  | .join j b => pure (if ∃ x ∈ B.orders b, x.Fits ∧ j ∈ x.signers ∧ B.newest j = some (x.salt j) then
      (True, { B with newest := update B.newest j none, live := update B.live j (insert b (B.live j)) }) else (False, B))
  -- Take. The batch stops being live before the test.
  | .take j b w s => pure (if b ∈ B.live j then
      let B := { B with live := update B.live j (B.live j \ {b}) }
      if gate then (True, { B.setMarks j fun y => if ∃ x ∈ B.orders b, x.Has b y then .free else B.mark j y with
        took := update B.took j fun a => if a.unpair.1 = b then w a.unpair.2 else B.took j a, kept := update B.kept j (update (B.kept j) b s) })
      else (False, B)
    else (False, B))
  | .drop j b => pure (True, { B with live := update B.live j (B.live j \ {b}) })
  -- Step 1. The call of the last honest signer on one list completes it.
  | .list j n msg pairs named => let l := B.listing j n msg pairs
      if pairs ≠ [] ∧ pairs.length ≤ 16 ∧ l.items.Nodup ∧ B.mark j (.coin n) = .free ∧ ∀ y ∈ l.items, B.mark j y = .free ∧ B.setOf y = B.setOf (.coin n) then
        let B := ((B.setMarks j fun y => if y = .coin n then .spent else if y ∈ l.items then .listed n else B.mark j y).put j n { list := l }).calls j (.list l)
        if B.Agreed Cs l (.list l) then (fun e => (some (some e),
            { B.note n { list := l, seeds := e, named := named.isSome } with signed := msg :: B.signed })) <$> vault (.complete l C named)
        else pure (some none, B)
      else pure (none, B)
  | .seeds j n e => pure (B.onList j n fun o => if o.seeds = none ∧ gate then some (B.put j n { o with seeds := some e }) else none)
  -- Step 2, on the next position, and only after the reply to List has passed.
  | .mask j n i => (B.lists j n).elim (pure (none, B)) fun o => match o.seeds with
    | some e => if i = o.picks.length ∧ i < o.list.positions.length then do
        match ← pick k o.list e i with
        | none => pure (none, B.close j n)
        | some π =>
          let x := o.list.at i; let v := View.mask o.list i π
          let B := ((B.setMarks j (update (B.mark j) (.kit x.kit) (.masked n))).put j n { o with picks := o.picks ++ [π] }).calls j v
          (B.records n).elim (pure (some none, B)) fun r => if B.Agreed Cs o.list v then
              (fun d => (some (some d), B.note n { r with masks := update r.masks i (some (π, d)) })) <$> vault (.mask x.attempt x.kit π.chal)
            else pure (some none, B)
      else pure (none, B.close j n)
    | none => pure (none, B.close j n)
  -- Step 3.
  | .open j n i v => pure (B.onList j n fun o => if i < o.picks.length ∧ o.told i = none then
      some (B.put j n { o with told := update o.told i (some v) }) else none)
  -- Step 4, at the first position or after a showing of 0 at the position before.
  | .answer j n i => pure (B.onList j n fun o => match o.picks[i]?, o.told i with
    | some π, some v => if i ∉ o.answered ∧ (i = 0 ∨ i - 1 ∈ o.refused) then let x := o.list.at i
        some (((B.setMarks j fun y => if y = .attempt x.attempt ∨ y = .kit x.kit then .spent else B.mark j y).put j n
          { o with answered := insert i o.answered }).calls j (.answer o.list i π v))
      else none
    | _, _ => none)
  -- Step 5. A repeat is allowed.
  | .respond j n i => pure (B.onList j n fun o => if i ∈ o.answered then some B else none)
  -- Step 6. No item is freed in any other way.
  | .show j n i b => pure (B.onList j n fun o => if i ∈ o.answered ∧ i ∉ o.refused ∧ gate then some (if b then
        B.leave j n fun y => B.mark j y = .listed n ∧ ∃ x ∈ o.list.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit
      else B.put j n { o with refused := insert i o.refused }) else none)
  -- Release: all honest signers have answered at one position on one view, with the true number. No order of positions is tested here.
  | .ask n i => (B.records n).elim (pure (none, B)) fun r => (r.masks i).elim (pure (none, B)) fun y =>
      if r.verdicts i = none ∧ B.Agreed Cs r.list (.answer r.list i y.1 y.2) then let x := r.list.at i
        (fun z => (some z, B.note n { r with verdicts := update r.verdicts i (some z.isSome) })) <$> vault (.verdict x.attempt x.kit y.1.chal y.2)
      else pure (none, B)
  | .close j n => pure (True, B.close j n)
  | .spend j y => pure (True, match B.mark j y with
    | .listed n | .masked n => B.close j n
    | _ => B.setMarks j (update (B.mark j) y .spent))
  | .restart j => pure (True, { B.setMarks j fun _ => .spent with
      newest := update B.newest j none, live := update B.live j ∅, lists := update B.lists j fun _ => none })
/-- The reply to a call that is refused. -/
def _root_.OutsideTables.Call.refuse : (x : Call p) → x.Reply
  | .key | .nonce .. | .kit .. | .commit .. | .draw _ | .list .. | .mask .. | .ask .. => none | .plus .. => 0
  | .order .. | .join .. | .take .. | .drop .. | .seeds .. | .open .. | .answer .. | .respond .. | .show .. | .close .. | .spend .. | .restart _ => False
/-- One call of the adversary. All calls wait for a key that has passed its test. -/
def step (gate : Prop) (x : Call p) (B : Book p) : Code p (x.Reply × Book p) := match B.key with
  | some k => B.act C Cs Q gate k x
  | none => match x with
    | .key => if B.keyed then pure (none, B) else (fun k => (k, { B with key := k, keyed := True })) <$> vault .key
    | x => pure (x.refuse, B)
/-- The gates of the functionality. A batch is taken once its kits are made and its attempts are committed, seeds pass if they are those of the complete
list and `⊥` was not named, and a showing passes on a verdict that was released. -/
def Lets : Call p → Prop
  | .take _ b .. => ∀ x ∈ B.orders b, (∀ a, x.Has b (.attempt a) → a ∈ B.committed) ∧ ∀ κ, x.Has b (.kit κ) → .kit κ ∈ B.made
  | .seeds j n e => ∃ r ∈ B.records n, ∃ o ∈ B.lists j n, r.list = o.list ∧ r.named ∧ e = r.seeds
  | .show j n i b => ∃ r ∈ B.records n, ∃ o ∈ B.lists j n, r.list = o.list ∧ r.verdicts i = some b
  | _ => True
end Book

/-! ## The game -/
variable (p) in
/-- The adversary calls the hash, the signers and the functionality. -/
abbrev Adversary (α : Type) := Prog (Bytes ⊕ Call p) (Two (fun _ => Out) Call.Reply) α
variable (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ)
/-- The adversary with the book around it. At most `Q` attempts are committed. -/
def around {α : Type} (A : Adversary p α) : Code p (α × Book p) :=
  A.serve (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => Book.step C Cs Q (B.Lets x) x B) {}
/-- The vault under a key, beside the hash. -/
def keeper (key : Key) : (x : Bytes ⊕ Ask p) → Vault p → P (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => (·, V) <$> call x
  | .inr x, V => sample (Vault.answer key x V)
/-- The adversary wins with a signature that the stock verifier accepts under a key that passed its test, on a message that is not signed. -/
def game (A : Adversary p (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let (((msg, s), B), _) ← (around C Cs Q A).serve (keeper key) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ msg ∉ B.signed)

end OutsideTables
