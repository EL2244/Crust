import LargeFew.Statement.Steps

/-! # Frazil for large groups with few signers: honest parties, the gates of the ideal steps, and the game

The adversary plays the corrupt helpers C, the corrupt signers Cs, the coordinator and the network. The *book* holds the memory of honest helpers and signers
and the record of who has called what. It holds no secret that has not shown, and the adversary reads it after
each call. Three steps test told values against MACs, commitments or keys: Take, the reply to List and a showing. Such a step gets the outcome of this test as its
*gate*. Here the functionality sets the gate (Book.Lets), and on messages the test does. The gate of steps 2 to 4 is the form of the request, and is open here. A told
number D* is tested by the functionality alone, at Release.

An honest run: key; nonce and kit for each item; batch twice; hold by each helper; draw by each signer; hand by each helper; commit for each attempt; take, list and
seeds by each signer; step with count 1 by each, then number; step with the number by each; step by each, then ask; respond by each.

* No batch reads an item of an earlier batch, so a batch is the making of its items, and a pass is the act hold. The adversary files L, κ and the size once.
* Salts are ideal: the n-th salt of a signer is the number n.
* Each message that is handed to List counts as approved, for this list. A message is the formatted M', and any string may be listed.
* A view holds the list, the seeds and all that later requests told, in place of the digest d. Respond is a request of its own.
* The game, and no party, keeps the cap Q on the attempts that honest helpers hand.
* There is one key, so the tests on kid and on runs are built in. H₊ answers only after the key, which the adversary can ask for first.
* A party that is helper and signer restarts in two calls. The test of its own hand-off reads all hand-offs, and not only those of this process. The
  coordinator's last step, which forms z and the hint, is the adversary's own. -/
noncomputable section
namespace LargeFew
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Item Position Plus firstRank)
open LargeTables (Long Split)
open Moulin (Digits)
variable (p : Profile)

/-- A batch: L, κ and the number of its groups or wires. -/
structure Shape where (helpers : Finset p.Helper) (slots size : ℕ)
/-- The kind of a batch. -/
inductive Kind | attempts | kits
def Kind.item : Kind → Name → Item | attempts => .attempt | kits => .kit
/-- The mark of an attempt or a kit at a signer. -/
inductive Mark | free | listed (n : Coin p) | masked (n : Coin p) | spent
/-- What Pick gives: c̃, the number of the offset and c. -/
structure Pick where (tilde : Bytes) (offset : Fin 8192) (chal : Chal)
/-- One request for steps 2 to 4: the numbers D* for the positions that it opens, the picks of those that it masks, and all else that it tells. -/
structure Step where (numbers : List Long) (picks : List Pick) (said : p.Said)
/-- All that the digest d hashes. -/
structure View where
  list : Listing p
  seeds : Option (Seeds p) := none
  steps : List (Step p) := []
/-- The record of a complete list with no ⊥: its seeds, the true numbers that have shown, the number of positions that were asked for, and the one that passed. -/
structure Record where
  (list : Listing p) (seeds : Seeds p) (numbers : ℕ → Option (Pick × Long) := fun _ => none) (asked : ℕ := 0) (passed : Option ℕ := none)

structure Book where
  key : Option Public := none
  keyed : Prop := False
  made : Set Item := ∅
  batches : Kind → Name → Option (Shape p) := fun _ _ => none
  /-- The batches that a helper has passed, and the groups and wires that it holds and has not handed. -/
  (passed : Set (p.Helper × Kind × Name) := ∅) (stock : p.Helper → Set (Kind × Name × ℕ) := fun _ => ∅)
  /-- Who has handed on which name, the attempts that an honest helper has handed, and the pairs of a name and an attempt with a Commit. -/
  (handed : Set (p.Helper × p.Req) := ∅) (begun : Finset Name := ∅) (committed : Set (p.Req × Name) := ∅)
  /-- The number of salts that a signer has drawn. It stands for fresh bytes, so a restart keeps it. -/
  salts : p.Signer → ℕ := 0
  /-- The memory of a signer: its newest salt with the number of coins, marks, free coins, the values w* that it took, and its lists. -/
  newest : p.Signer → Option (ℕ × ℕ) := fun _ => none
  mark : p.Signer → Item → Mark p := fun _ _ => .spent
  (coins : p.Signer → Set (Coin p) := fun _ => ∅) (took : p.Signer → Name → Digits := 0)
  lists : p.Signer → Coin p → Option (View p) := fun _ _ => none
  /-- All views on which a signer has sent a message. -/
  called : p.Signer → Set (View p) := fun _ => ∅
  /-- The seeds that have left on a list, and for a list with ⊥ the honest signer that does not go on. -/
  (shown : Listing p → Seeds p := 0) (barred : Listing p → Option p.Signer := fun _ => none)
  records : Coin p → Option (Record p) := fun _ => none
  /-- The messages of complete lists: all honest members of one set S have listed the message on one list. It counts from then on, also with ⊥ or no release. -/
  signed : List Bytes := []

/-- The calls of the adversary beside the hash. The seeds named in list are read at the last call, for corrupt signers. void names ⊥ and the signer that does not go on.
forget is a Take whose MACs fail. step is a request for steps 2 to 4, with the number of positions that it masks. number and ask are Mask and Release at the functionality. -/
inductive Call
  | key | nonce (a : Name) | kit (κ : Name) | plus (e : Seeds p) (l : Listing p) (i : ℕ)
  | batch (k : Kind) (b : Name) (y : Shape p) | hold (a : p.Helper) (k : Kind) (b : Name) | hand (a : p.Helper) (x : p.Req) | erase (a : p.Helper)
  | commit (x : p.Req) (a : Name) (split : Split p.makers)
  | draw (j : p.Signer) (coins : ℕ) | take (j : p.Signer) (x : p.Req) (w : Name → Digits) | forget (j : p.Signer)
  | list (j : p.Signer) (n : Coin p) (msg : Bytes) (root : p.Signer → Digest) (pairs : List (Name × Name)) (named : Seeds p)
  | void (l : Listing p) (j : p.Signer) | seeds (j : p.Signer) (n : Coin p) (e : Seeds p)
  | step (j : p.Signer) (n : Coin p) (numbers : List Long) (count : ℕ) (said : p.Said)
  | respond (j : p.Signer) (n : Coin p) (i : ℕ) | show (j : p.Signer) (n : Coin p) (i : ℕ)
  | number (n : Coin p) (i : ℕ) (π : Pick) | ask (v : View p)
  | close (j : p.Signer) (n : Coin p) | spend (j : p.Signer) (y : Item) | restart (j : p.Signer)
variable {p} in
/-- A refused call gets none or False, or 0 if it is a call of H₊. -/
abbrev Call.Reply : Call p → Type
  | key => Option Public | plus .. => Plus | commit .. => Option (Vec 6 Fq) | draw .. => Option ℕ | list .. => Option Word
  | number .. => Option Long | ask _ => Option (Option (Vec 5 Fq)) | _ => Prop
/-- Code that calls the hash and the vault. -/
abbrev Code := Prog (Bytes ⊕ Ask p) (Two (fun _ => Out) Ask.Reply)

variable {p}
def hash (x : Bytes) : Code p Out := call (R := Two (fun _ => Out) Ask.Reply) (.inl x)
def vault (x : Ask p) : Code p x.Reply := call (R := Two (fun _ => Out) Ask.Reply) (.inr x)
/-- The tests of a signer on S, L and κ. -/
def Sized (x : p.Req) : Prop := #x.signers = p.T ∧ p.admits #x.helpers x.slots
/-- The tests of a helper that read the request alone. -/
def Fits (x : p.Req) : Prop := Sized x ∧ x.groups.Nonempty ∧ x.wires.Nonempty ∧ x.pairs ⊆ x.groups ×ˢ x.wires
/-- The groups and wires that the request names. -/
def bundles (x : p.Req) : Set (Kind × Name × ℕ) := {z | (∃ g ∈ x.groups, z = (.attempts, x.attempts, g.val)) ∨ ∃ g ∈ x.wires, z = (.kits, x.kits, g.val)}
/-- The places of the corrupt makers. -/
def corrupt (C : Finset p.Helper) (x : p.Req) (a : Name) : Finset (Fin p.T₂) := {t | p.maker x a t ∈ C}
namespace Listing
variable (l : Listing p)
def signers : Finset p.Signer := l.coin.1.signers
def items : List Item := l.positions.flatMap fun x => [.attempt x.attempt, .kit x.kit]
def «at» (i : ℕ) : Position := l.positions.getD i ⟨0, 0, 0⟩
end Listing
namespace View
variable (v : View p)
/-- The picks of the masked positions, the numbers D* of the opened ones, and the number of answered ones. -/
def picks : List Pick := v.steps.flatMap (·.picks)
def told : List Long := v.steps.flatMap (·.numbers)
def answered : ℕ := (v.steps.dropLast.flatMap (·.numbers)).length
end View
/-- Pick at position i, with the seeds e. -/
def pick (k : Public) (l : Listing p) (e : Seeds p) (i : ℕ) : Code p (Option Pick) := do
  let w := (l.at i).commit; let y ← vault (.plus e l i); let mu ← digest hash k.pk l.msg
  let c ← each 16 fun t => challengeOf hash mu (p.makers.base.candidate k.1.2 w y t)
  pure ((firstRank fun t => (c t).2).map fun t => ⟨(c t).1, p.makers.base.chosen k.1.2 w y t, (c t).2⟩)

namespace Book
variable (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (B : Book p)
def setMarks (j : p.Signer) (f : Item → Mark p) : Book p := { B with mark := update B.mark j f }
/-- The list n still holds the item. -/
def In (j : p.Signer) (n : Coin p) (y : Item) : Prop := B.mark j y = .listed n ∨ B.mark j y = .masked n
/-- Forgets a list, frees its items that meet keep, and spends the others. -/
def leave (j : p.Signer) (n : Coin p) (keep : Item → Prop) : Book p :=
  { B.setMarks j fun y => if B.In j n y then (if keep y then .free else .spent) else B.mark j y with
    lists := update B.lists j (update (B.lists j) n none), coins := update B.coins j (B.coins j \ {n}) }
/-- Closing spends all that the list still holds. -/
def close (j : p.Signer) (n : Coin p) : Book p := B.leave j n fun _ => False
def put (j : p.Signer) (v : View p) : Book p := { B with lists := update B.lists j (update (B.lists j) v.list.coin (some v)) }
/-- The signer sends a message on the view. -/
def send (j : p.Signer) (v : View p) : Book p := { B.put j v with called := update B.called j (insert v (B.called j)) }
def note (r : Record p) : Book p := { B with records := update B.records r.list.coin (some r) }
/-- All honest signers of the list have called on this view. -/
def Agreed (v : View p) : Prop := ∀ j ∈ v.list.signers \ Cs, v ∈ B.called j
/-- The batch of this kind has the L and κ of the request. -/
def Matches (k : Kind) (b : Name) (x : p.Req) : Prop := ∃ y ∈ B.batches k b, y.helpers = x.helpers ∧ y.slots = x.slots
/-- The tests of Take before the MACs. -/
def Takes (j : p.Signer) (x : p.Req) : Prop :=
  j ∈ x.signers ∧ Sized x ∧ (∃ y ∈ B.newest j, y.1 = x.salt j) ∧ ∀ a ∈ p.self j, a ∈ x.helpers → (a, x) ∈ B.handed
/-- The list that j forms from a request and its memory. -/
def listing (j : p.Signer) (n : Coin p) (msg : Bytes) (root : p.Signer → Digest) (pairs : List (Name × Name)) : Listing p :=
  ⟨n, msg, root, pairs.map fun y => ⟨y.1, B.took j y.1, y.2⟩⟩
/-- The tests of List. -/
def Lists (j : p.Signer) (l : Listing p) : Prop := l.coin ∈ B.coins j ∧ l.positions ≠ [] ∧ l.positions.length ≤ p.longest ∧ l.items.Nodup ∧
  (∀ y ∈ l.items, B.mark j y = .free) ∧ ∀ y ∈ l.positions, l.coin.1.Pairs y.attempt y.kit
/-- A request on the list n. If f refuses, the list is closed. With no such list nothing happens. -/
def onList (j : p.Signer) (n : Coin p) (f : View p → Option (Book p)) : Prop × Book p :=
  (B.lists j n).elim (False, B) fun v => (f v).elim (False, B.close j n) (True, ·)

/-- One call under the public key k. -/
def act (gate : Prop) (k : Public) : (x : Call p) → Code p (x.Reply × Book p)
  | .key => pure (some k, B)
  | .nonce a => if .attempt a ∈ B.made then pure (False, B) else (fun _ => (True, { B with made := insert (.attempt a) B.made })) <$> vault (.nonce a)
  | .kit κ => if .kit κ ∈ B.made then pure (False, B) else (fun _ => (True, { B with made := insert (.kit κ) B.made })) <$> vault (.kit κ)
  | .plus e l i => (·, B) <$> vault (.plus e l i)
  | .batch k b y => pure (if B.batches k b = none then (True, { B with batches := update B.batches k (update (B.batches k) b (some y)) }) else (False, B))
  -- A helper holds the groups or wires of a batch after its own pass.
  | .hold a k b => pure (if a ∉ C ∧ (a, k, b) ∉ B.passed ∧ ∃ y ∈ B.batches k b, a ∈ y.helpers ∧ p.admits #y.helpers y.slots ∧ y.size ≤ p.most ∧
        ∀ g < y.size, ∀ s < y.slots, k.item (nameOf b g s) ∈ B.made then
      (True, { B with
        passed := insert (a, k, b) B.passed
        stock := update B.stock a (B.stock a ∪ {z | z.1 = k ∧ z.2.1 = b ∧ ∃ y ∈ B.batches k b, z.2.2 < y.size}) })
    else (False, B))
  -- Hand. The groups and wires leave the stock in the same act.
  | .hand a x => pure (if Fits x ∧ B.Matches .attempts x.attempts x ∧ B.Matches .kits x.kits x ∧ bundles x ⊆ B.stock a ∧ #(B.begun ∪ x.allAttempts) ≤ Q then
      (True, { B with stock := update B.stock a (B.stock a \ bundles x), handed := insert (a, x) B.handed, begun := B.begun ∪ x.allAttempts })
    else (False, B))
  | .erase a => pure (True, { B with stock := update B.stock a ∅ })
  -- Commit, once for each pair of a name and an attempt, after an honest hand-off on this name.
  | .commit x a split => if (∃ h, (h, x) ∈ B.handed) ∧ a ∈ x.allAttempts ∧ (x, a) ∉ B.committed then
      (fun e => (some e, { B with committed := insert (x, a) B.committed })) <$> vault (.commit x a (corrupt C x a) (split.fixed (corrupt C x a) a))
    else pure (none, B)
  | .draw j coins => pure (if j ∉ Cs ∧ coins ≤ p.most then let n := B.salts j + 1
      (some n, { B with salts := update B.salts j n, newest := update B.newest j (some (n, coins)) }) else (none, B))
  -- Take. The signer forgets its salt before the test of the MACs.
  | .take j x w => pure (if B.Takes j x then
      let coins := {n : Coin p | n.1 = x ∧ ∃ y ∈ B.newest j, n.2 < y.2}; let B := { B with newest := update B.newest j none }
      if gate then (True, { B.setMarks j fun y => if x.Has y then .free else B.mark j y with
        coins := update B.coins j (B.coins j ∪ coins), took := update B.took j fun a => if a ∈ x.allAttempts then w a else B.took j a })
      else (False, B)
    else (False, B))
  | .forget j => pure (True, { B with newest := update B.newest j none })
  -- Step 1. The seed leaves, and the call of the last honest signer on one list completes it.
  | .list j n msg root pairs named => let l := B.listing j n msg root pairs
      if B.Lists j l then
        let B := { (B.setMarks j fun y => if y ∈ l.items then .listed n else B.mark j y).send j { list := l } with coins := update B.coins j (B.coins j \ {n}) }
        let left (e : Word) : Book p := { B with shown := update B.shown l (update (B.shown l) j e) }
        if B.Agreed Cs { list := l } then
          let known : Seeds p := fun i => if i ∈ l.signers ∩ Cs then named i else B.shown l i
          if B.barred l = none then
            (fun e => (some e, { (left e).note ⟨l, update known j e, fun _ => none, 0, none⟩ with signed := msg :: B.signed })) <$> vault (.complete l j (some known))
          else (fun e => (some e, { left e with signed := msg :: B.signed })) <$> vault (.complete l j none)
        else (fun e => (some e, left e)) <$> vault .seed
      else pure (none, B)
  -- ⊥ is named before the last call.
  | .void l j => pure (if ¬ B.Agreed Cs { list := l } ∧ B.barred l = none ∧ j ∈ l.signers \ Cs then
      (True, { B with barred := update B.barred l (some j) }) else (False, B))
  | .seeds j n e => pure (B.onList j n fun v => if v.seeds = none ∧ gate then some (B.put j { v with seeds := some e }) else none)
  -- Steps 2 to 4: Answer on all that the last message opened, Open on all that it masked, and Mask on the next positions. It closes at none before it sends.
  | .step j n numbers count said => (B.lists j n).elim (pure (False, B)) fun v => match v.seeds with
    | some e => let m := v.picks.length
      if gate ∧ v.told.length + numbers.length = m ∧ count ≤ 16 ∧ m + count ≤ v.list.positions.length ∧ (v.answered < m ∨ 0 < count) then do
        let picks ← (List.range' m count).mapM (pick k v.list e)
        if none ∈ picks then pure (False, B.close j n) else
          pure (True, (B.setMarks j fun y => if ∃ i < count, y = .kit (v.list.at (m + i)).kit then .masked n else B.mark j y).send j
            { v with steps := v.steps ++ [⟨numbers, picks.filterMap id, said⟩] })
      else pure (False, B.close j n)
    | none => pure (False, B.close j n)
  -- Step 5, on a position whose body was sent. A repeat is allowed.
  | .respond j n i => pure (B.onList j n fun v => if i < v.answered then some B else none)
  -- Step 6. No item is freed in any other way.
  | .show j n i => pure (B.onList j n fun v => if p.chain ∧ i < v.answered ∧ gate then
      some (B.leave j n fun y => B.mark j y = .listed n ∧ ∃ x ∈ v.list.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit) else none)
  -- Mask: all honest signers have masked one position of one list.
  | .number n i π => (B.records n).elim (pure (none, B)) fun r =>
      if r.numbers i = none ∧ ∀ j ∈ r.list.signers \ Cs, ∃ v ∈ B.called j, v.list = r.list ∧ v.picks[i]? = some π then let x := r.list.at i
        (fun D => (some D, B.note { r with numbers := update r.numbers i (some (π, D)) })) <$> vault (.number x.attempt x.kit π.chal)
      else pure (none, B)
  -- Release: all honest signers have called on one view, and each D* up to the last answered position is true. Positions come in order, up to the first pass.
  | .ask v => (B.records v.list.coin).elim (pure (none, B)) fun r => (r.numbers r.asked).elim (pure (none, B)) fun y =>
      if r.list = v.list ∧ B.Agreed Cs v ∧ r.asked < v.answered ∧ r.passed = none ∧ ∀ i < v.answered, (r.numbers i).map (·.2) = v.told[i]? then
        let x := r.list.at r.asked
        (fun z => (some z, B.note { r with asked := r.asked + 1, passed := z.map fun _ => r.asked })) <$> vault (.verdict r.list.coin.1 x.attempt x.kit y.1.chal y.2)
      else pure (none, B)
  | .close j n => pure (True, B.close j n)
  | .spend j y => pure (True, match B.mark j y with
    | .listed n | .masked n => B.close j n
    | _ => B.setMarks j (update (B.mark j) y .spent))
  | .restart j => pure (True, { B.setMarks j fun _ => .spent with
      newest := update B.newest j none, coins := update B.coins j ∅, lists := update B.lists j fun _ => none })
/-- The reply to a call that is refused. -/
def _root_.LargeFew.Call.refuse : (x : Call p) → x.Reply
  | .key | .commit .. | .draw .. | .list .. | .number .. | .ask _ => none | .plus .. => 0
  | .nonce _ | .kit _ | .batch .. | .hold .. | .hand .. | .erase _ | .take .. | .forget _ | .void .. | .seeds .. | .step .. | .respond .. | .show .. | .close ..
  | .spend .. | .restart _ => False
/-- One call of the adversary. All calls wait for a key that has passed its test. -/
def step (gate : Prop) (x : Call p) (B : Book p) : Code p (x.Reply × Book p) := match B.key with
  | some k => B.act C Cs Q gate k x
  | none => match x with
    | .key => if B.keyed then pure (none, B) else (fun k => (k, { B with key := k, keyed := True })) <$> vault .key
    | x => pure (x.refuse, B)
/-- The gates of the functionality. A pool is taken once all honest members of L have handed on its name and its attempts are committed. Seeds pass if they are those of
the complete list, or at ⊥ for all but one. A showing passes on the position that has passed. -/
def Lets : Call p → Prop
  | .take _ x _ => (∀ a ∈ x.helpers \ C, (a, x) ∈ B.handed) ∧ ∀ a ∈ x.allAttempts, (x, a) ∈ B.committed
  | .seeds j n e => ∀ v ∈ B.lists j n, (B.barred v.list).elim (∃ r ∈ B.records n, r.list = v.list ∧ e = r.seeds) (j ≠ ·)
  | .show j n i => ∀ v ∈ B.lists j n, ∃ r ∈ B.records n, r.list = v.list ∧ r.passed = some i
  | _ => True
end Book

/-! ## The game -/
variable (p) in
/-- The adversary calls the hash, the honest parties and the functionality, and reads the book after each call. -/
abbrev Adversary (α : Type) := Prog (Bytes ⊕ Call p) (Two (fun _ => Out) fun x => x.Reply × Book p) α
variable (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ)
/-- The adversary with the book around it. Honest helpers hand at most Q attempts. -/
def around {α : Type} (A : Adversary p α) : Code p (α × Book p) :=
  A.serve (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => (fun r => (r, r.2)) <$> Book.step C Cs Q (B.Lets C x) x B) {}
/-- The vault under a key, beside the hash. -/
def keeper (key : Key) : (x : Bytes ⊕ Ask p) → Vault p → P (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => (·, V) <$> call x
  | .inr x, V => sample (Vault.answer key x V)
/-- The adversary wins with a signature that the stock verifier accepts under a key that passed its test, on a message that is not signed. -/
def game (A : Adversary p (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let (((msg, s), B), _) ← (around C Cs Q A).serve (keeper key) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ msg ∉ B.signed)

end LargeFew
