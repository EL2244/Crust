import NunatakCores.Statement.Online
/-! # Nunatak on cores: honest signers, and the theorem for them

The adversary plays the corrupt set `C`, the coordinator and the network. Each of its calls names one act of an honest signer or of
the functionality. The *book* holds the memory of the honest signers and the record of who has called what. It holds no secret, and
`act` is the code that reads it. Its tests are the rules (I1) to (I5) and steps 1, 5, 6, 7 and 8 of proofs/cores.md, section 1, and steps 1 to 4
of proofs/nunatak-cores.md, section 1. In this game the functionality tests no rule of `Statement.Online`, and the last step shows
`8 m + u` with no test. `OneReader` says that these rules and this test never refuse an honest signer's call.

**What is ideal.** The functionality holds the key and all items whole, and the game shows no share, point or tag key. That they stay
hidden from `f` holders is the task of the engine, which needs `2f + 1` preparers and is no part of these claims. So the claims hold for
each corrupt set of at most `f < T` parties, which leaves one honest signer in each crew of `T`.
No claim asks for `2f + 1` parties, so this is no proof for a threshold. The step from the entries of all honest signers to the entry of one hidden
signer stands in section 2 of proofs/nunatak-cores.md. It is taken as given here, and `Entries.Hides` proves it. A message is signed once an attempt on it is settled, also if
nothing is released.

**Cost.** `around` and `anyKey` run the adversary once. An act takes time quadratic in the length of its request, which is written
out as lists, and a name is looked up among the names that earlier calls wrote. Time is not counted. A request has one entry for each slot,
so the claims have content for few slots (proofs/nunatak-cores.md has 1, 3 or 6 stages of one block each), for crews with short names and for a cheap map `signers`.

The game leaves out tests that only hold the adversary back.

* Helpers are left out. A batch goes on once its honest signers have joined.
* The hidden signer may enter also after it has failed the batch, restarted or dropped the nonce.
* Only the hidden signer's entry is an act, and a pass does not wait for the others or compare `g*`. A join does not compare the `g` of a carried nonce. The list of voids must hold
  the hidden signer's.
* Each message that is handed to Top counts as approved.
* A signer does not count hints after the last block, and on *false* the act is refused, and nothing closes or drops unless the adversary asks.
* A second or early message is refused and closes nothing, where (I4) closes the attempt.
* To join on an item that is bound to an attempt, the adversary first has the signer close that attempt.
* The coordinator's last step is the adversary's own.

Some moves of proofs/cores.md and proofs/nunatak-cores.md (section 1 of each) have no call here. A request names a crew of the profile, new items by their index and a carried block in its
own slot, and a reply holds one value for each place. The hidden signer enters once the items of the attempt are drawn, and not in a batch
that is spoiled (`Statement.Online`). Each key has a book of its own, which builds in the test on `kid`. -/
noncomputable section
namespace NunatakCores
open Classical Finset Function Common Common.KeyOnly

/-- The parties. A *crew* stands for a signer set `S` with its preparers. -/
structure Parties where
  (N f T : ℕ) (Crew : Type)
  signers : Crew → Finset (Fin N)
  /-- The corrupt set. -/
  C : Finset (Fin N)
  /-- The signer `h` whose values stay hidden. The claims hold for each choice, so also for one outside `C⁺`. -/
  hidden : Crew → Fin N
namespace Parties
variable (Γ : Parties)
abbrev Party := Fin Γ.N
def honest (c : Γ.Crew) : Finset Γ.Party := Γ.signers c \ Γ.C
/-- At most `f` parties are corrupt and each set has `T ≥ f + 1` signers, so it has an honest one. The proof reads the last field alone. -/
structure Ok : Prop where
  (few : #Γ.C ≤ Γ.f) (size : Γ.f + 1 ≤ Γ.T ∧ ∀ c, #(Γ.signers c) = Γ.T) (hidden : ∀ c, Γ.hidden c ∈ Γ.honest c)
end Parties

variable (p : Profile) (Γ : Parties)
/-- The state of an item that a signer holds (I1). A lock names a batch. -/
inductive Kept | free | locked (n : ℕ) | bound (a : Name) | spent | dropped
/-- A request for a batch. Each attempt names the births of its carried nonce and blocks, or `none` for new ones. Spare blocks take the
indices after the attempts. -/
structure Request where
  (crew : Γ.Crew) (attempts : List (Option Name × (p.Slot → Option Name))) (spares : List p.Slot)
/-- Where a signer stands in a batch. -/
inductive Status | idle | joined | passed | failed
/-- Where a signer stands in an open attempt. Stage `s` opens the block in slot `s`, and the stage after the last slot opens the nonce. -/
inductive Phase | ready | topped | before (s : ℕ) | after (s : ℕ)
/-- The message and all values that a signer was told, with the challenge `c*` that they fix. -/
structure Told where
  msg : Bytes
  top : High := 0
  chal : Chal := 0
  /-- The reported `ψ'` on the stages so far, and zeros elsewhere. -/
  low : Vec 6 Fq := 0

/-- The memory of the honest signers, and the record of the functionality. -/
structure Book where
  key : Option Public := none
  /-- A batch is named by its place in this list. This stands for the label with its fresh salts. -/
  requests : List (Request p Γ) := []
  status : Γ.Party → ℕ → Status := fun _ _ => .idle
  kept : Γ.Party → Item p → Option Kept := fun _ _ => none
  /-- `none` for an attempt that is closed, or not yet ready. -/
  phase : Γ.Party → Name → Option (Phase × Told) := fun _ _ => none
  /-- Items that were drawn, items that a spoil showed, and spoiled batches. -/
  (made shown : Set (Item p) := ∅) (spoiled : Set ℕ := ∅)
  /-- Whether the hidden signer's entry was void. -/
  entered : Name → Option Bool := fun _ => none
  /-- The values for step 4, and whether the attempt stands in the list of voids. -/
  rounds : Name → Option (Round p × Bool) := fun _ => none
  tops : Name → Γ.Party → Option Bytes := fun _ _ => none
  opens : Name → ℕ → Γ.Party → Option Told := fun _ _ _ => none
  sent : Name → Set Γ.Party := fun _ => ∅
  /-- The true values `(w₁, ψ', ψ)` as far as they have shown. -/
  truth : Name → View := 0
  signed : List Bytes := []
  tries : ℕ := 0

/-- The acts in batch `n`. An index names an attempt of this batch. `hear`, `tell` and `finish` hand a signer the coordinator's replies,
true or false. -/
inductive Act
  | join (j : Γ.Party) | pass (j : Γ.Party) | fail (j : Γ.Party)
  | nonce (i : ℕ) (v : p.Named) (rest : Vec 5 (ZMod 8)) | block (i : ℕ) (b : p.Slot) (v : p.Named)
  | enter (i : ℕ) (R : Vec 6 Fq) | round (i : ℕ) (ρ : Round p) (void : Bool)
  | spoil | showNonce (m : Name) | showBlock (b : Block p) | showAttempt (i : ℕ)
  | top (i : ℕ) (j : Γ.Party) (msg : Bytes) | hear (i : ℕ) (j : Γ.Party) (w : High)
  | openBlock (i : ℕ) (j : Γ.Party) (b : p.Slot) | tell (i : ℕ) (j : Γ.Party) (ψ' : Vec 6 Fq)
  | openNonce (i : ℕ) (j : Γ.Party) | finish (i : ℕ) (j : Γ.Party) (ψ : Vec 5 Fq) | close (i : ℕ) (j : Γ.Party)
variable {p Γ} in
/-- What an act shows. Steps after the message show a value once all honest signers have called on one view. -/
abbrev Act.Shows : Act p Γ → Type
  | nonce .. => Vec 5 (ZMod 8) | enter .. => Option (Vec 6 ℕ) | showNonce _ => Nonce p | showBlock _ => Core p
  | showAttempt _ => Items p × High | top .. => Option High | openBlock .. => Option (Vec 6 Fq) | openNonce .. => Option (Vec 5 Fq)
  | finish .. => Option (Vec 5 ℤ) | _ => Unit
/-- The calls of the adversary beside the hash. -/
inductive Call
  | key | propose (r : Request p Γ) | act (n : ℕ) (x : Act p Γ) | drop (j : Γ.Party) (y : Item p) | restart (j : Γ.Party)
variable {p Γ} in
/-- A refused act gets `none`. -/
abbrev Call.Reply : Call p Γ → Type | key => Option Public | act _ x => Option x.Shows | _ => Unit

variable {p Γ}
def hash (x : Bytes) : Adversary p Out := call (R := Two (fun _ => Out) Ask.Reply) (.inl x)
def vault (x : Ask p) : Adversary p x.Reply := call (R := Two (fun _ => Out) Ask.Reply) (.inr x)
/-- The batch that made an item. -/
def Item.batch : Item p → ℕ | nonce n => n.1 | block b => b.1.1
namespace Request
variable (r : Request p Γ) (n : ℕ)
def size : ℕ := r.attempts.length
def nonce (i : ℕ) : Option Name := r.attempts[i]?.bind (·.1)
def carried (i : ℕ) (b : p.Slot) : Option Name := r.attempts[i]?.bind (·.2 b)
/-- The items of attempt `i`, if the request is that of batch `n`. -/
def plan (i : ℕ) : Plan p := ⟨(r.nonce i).getD (n, i), fun b => (r.carried i b).getD (n, i)⟩
def Names (i : ℕ) (y : Item p) : Prop := i < r.size ∧ (r.plan n i).Names y
def New (y : Item p) : Prop := ∃ i, (i < r.size ∧ r.nonce i = none ∧ y = .nonce (n, i)) ∨
  ∃ b, (if i < r.size then r.carried i b = none else r.spares[i - r.size]? = some b) ∧ y = .block ((n, i), b)
def Carries (y : Item p) : Prop := ∃ i < r.size, ∃ a, (r.nonce i = some a ∧ y = .nonce a) ∨ ∃ b, r.carried i b = some a ∧ y = .block (a, b)
end Request

namespace Book
variable (Q : ℕ) (B : Book p Γ)
/-- Signer `j` holds the item as free, under the crew `c`. -/
def Free (j : Γ.Party) (c : Γ.Crew) (y : Item p) : Prop := B.kept j y = some .free ∧ B.requests[y.batch]?.map (·.crew) = some c
/-- Sets the state of the items that meet `P`. -/
def mark (j : Γ.Party) (P : Item p → Prop) (k : Kept) : Book p Γ :=
  { B with kept := update B.kept j fun y => if P y then some k else B.kept j y }
def setStatus (j : Γ.Party) (n : ℕ) (s : Status) : Book p Γ := { B with status := update B.status j (update (B.status j) n s) }
def setPhase (j : Γ.Party) (a : Name) (s : Option (Phase × Told)) : Book p Γ :=
  { B with phase := update B.phase j (update (B.phase j) a s) }
/-- Closes an attempt, and frees the items that are still bound to it. -/
def close (j : Γ.Party) (a : Name) : Book p Γ := (B.mark j (B.kept j · = some (.bound a)) .free).setPhase j a none
/-- *Pass* at `j`. An attempt is whole if it is not void and its carried items are still locked to this batch. Its items are then bound
and it is ready. Blocks of void attempts are dropped. Other new items, and other items that are still locked to this batch, are free. -/
def pass (n : ℕ) (r : Request p Γ) (j : Γ.Party) : Book p Γ :=
  let Void (i : ℕ) := (B.rounds (n, i)).map (·.2) = some true
  let Held (y : Item p) := r.New n y ∨ B.kept j y = some (.locked n)
  let Whole (i : ℕ) := i < r.size ∧ ¬ Void i ∧ ∀ y, r.Names n i y → Held y
  { B.setStatus j n .passed with
    kept := update B.kept j fun y => if h : ∃ i, Whole i ∧ r.Names n i y then some (.bound (n, h.choose))
      else if ∃ i b, Void i ∧ r.Names n i y ∧ y = .block b then some .dropped else if Held y then some .free else B.kept j y
    phase := update B.phase j fun a => if a.1 = n ∧ Whole a.2 then some (.ready, { msg := [] }) else B.phase j a }
/-- Signer `j` marks the item spent and calls step 7 for stage `s` on its view. -/
def calls (j : Γ.Party) (a : Name) (s : ℕ) (v : Told) (y : Item p) : Book p Γ :=
  { (B.mark j (· = y) .spent).setPhase j a (some (.after s, v)) with
    opens := update B.opens a (update (B.opens a) s (update (B.opens a s) j (some v))) }

/-- One act in batch `n`, which has the request `r`, under the public key `pk`. -/
def act (pk : PK) (n : ℕ) (r : Request p Γ) (x : Act p Γ) : Adversary p (Option x.Shows × Book p Γ) :=
  let H := Γ.honest r.crew
  let On := ∀ j ∈ H, B.status j n ≠ .idle
  let Apart (y : Item p) := (r.New n y ∨ r.Carries y) ∧ y ∈ B.made ∧ y ∉ B.shown ∧ ∀ i, r.Names n i y → B.entered (n, i) = none
  let when {β : Type} (P : Prop) (f : Adversary p (Option β × Book p Γ)) := if P then f else pure (none, B)
  let just {β : Type} (b : β) (B' : Book p Γ) : Adversary p (Option β × Book p Γ) := pure (some b, B')
  let ask {β : Type} (y : Ask p) (f : y.Shows → β × Book p Γ) : Adversary p (Option β × Book p Γ) :=
    (·.elim (none, B) fun o => (some (f o).1, (f o).2)) <$> vault y
  match x with
  -- (I2): each item is named once, and each carried one is free under this crew.
  | .join j => when (j ∈ H ∧ B.status j n = .idle ∧ (∀ i i' y, r.Names n i y → r.Names n i' y → i = i') ∧
      ∀ y, r.Carries y → B.Free j r.crew y) (just () ((B.mark j r.Carries (.locked n)).setStatus j n .joined))
  | .fail j => when (B.status j n = .joined) (just () ((B.mark j (B.kept j · = some (.locked n)) .dropped).setStatus j n .failed))
  | .pass j => when (B.status j n = .joined ∧ On ∧ n ∉ B.spoiled ∧ (∀ y, r.New n y → y ∈ B.made) ∧ ∀ i < r.size, B.rounds (n, i) ≠ none)
      (just () (B.pass n r j))
  | .nonce i v rest => when (On ∧ r.New n (.nonce (n, i)) ∧ .nonce (n, i) ∉ B.made)
      (ask (.nonce (n, i) v rest) (·, { B with made := insert (.nonce (n, i)) B.made }))
  | .block i b v => when (On ∧ r.New n (.block ((n, i), b)) ∧ .block ((n, i), b) ∉ B.made)
      (ask (.block ((n, i), b) v) (·, { B with made := insert (.block ((n, i), b)) B.made }))
  | .enter i R => when (On ∧ n ∉ B.spoiled ∧ i < r.size ∧ B.entered (n, i) = none ∧ B.tries < Q ∧ ∀ y, r.Names n i y → y ∈ B.made)
      (ask (.enter (n, i) (r.plan n i) R) fun own =>
        (own, { B with entered := update B.entered (n, i) (some own.isNone), tries := B.tries + 1 }))
  | .round i ρ void => when (B.rounds (n, i) = none ∧ p.OnGrid ρ.J ∧ (B.entered (n, i) = some false ∨ B.entered (n, i) = some void))
      (just () { B with rounds := update B.rounds (n, i) (some (ρ, void)) })
  | .spoil => when (On ∧ ∀ j, B.status j n ≠ .passed) (just () { B with spoiled := insert n B.spoiled })
  | .showNonce m => when (n ∈ B.spoiled ∧ Apart (.nonce m)) (ask (.showNonce m) (·, { B with shown := insert (.nonce m) B.shown }))
  | .showBlock b => when (n ∈ B.spoiled ∧ Apart (.block b)) (ask (.showBlock b) (·, { B with shown := insert (.block b) B.shown }))
  | .showAttempt i => when (n ∈ B.spoiled ∧ B.entered (n, i) ≠ none ∧ ∀ y, r.Names n i y → y ∉ B.shown)
      (ask (.spoil (n, i)) (·, { B with shown := B.shown ∪ {y | r.Names n i y} }))
  -- Step 1. The call of the last honest signer on one message settles the attempt.
  | .top i j msg => match B.phase j (n, i), B.rounds (n, i) with
    | some (.ready, _), some (ρ, _) =>
      let tops := update (B.tops (n, i)) j (some msg)
      let B := { B.setPhase j (n, i) (some (.topped, { msg })) with tops := update B.tops (n, i) tops }
      if ∀ l ∈ H, tops l = some msg then ask (.settle (n, i) msg ρ) fun o =>
        (some o.1, { B with truth := update B.truth (n, i) (o.1, 0, 0), signed := msg :: B.signed })
      else just none B
    | _, _ => pure (none, B)
  | .hear i j w => match B.phase j (n, i) with
    | some (.topped, v) => do
      let (_, c) ← challengeOf hash (← digest hash pk v.msg) w
      just () (B.setPhase j (n, i) (some (.before 0, { v with top := w, chal := c })))
    | _ => pure (none, B)
  -- Step 2, with (I3).
  | .openBlock i j b => match B.phase j (n, i) with
    | some (.before s, v) => let y := Item.block ((r.plan n i).block b)
      when (s = b ∧ B.kept j y = some (.bound (n, i))) <|
        let B := B.calls j (n, i) s v y; let t := B.truth (n, i)
        if ∀ l ∈ H, B.opens (n, i) s l = some v then ask (.low (n, i) b v.chal) fun ψ' =>
          (some ψ', { B with truth := update B.truth (n, i) (t.1, t.2.1 + ψ', t.2.2) })
        else just none B
    | _ => pure (none, B)
  | .tell i j ψ' => match B.phase j (n, i) with
    | some (.after s, v) => when (s < p.slots) <| just () <|
      if ∀ l, p.slot l = s → p.above' l + 16 * 196 ≤ (ψ' l).val ∧ (ψ' l).val + p.below' l + 16 * 196 < q then
        B.setPhase j (n, i) (some (.before (s + 1), { v with low := fun l => if p.slot l = s then ψ' l else v.low l }))
      else B.close j (n, i)
    | _ => pure (none, B)
  -- Step 3.
  | .openNonce i j => match B.phase j (n, i) with
    | some (.before s, v) => let y := Item.nonce (r.plan n i).nonce
      when (s = p.slots ∧ B.kept j y = some (.bound (n, i))) <|
        let B := B.calls j (n, i) s v y; let t := B.truth (n, i)
        if ∀ l ∈ H, B.opens (n, i) s l = some v then ask (.resp (n, i) v.chal) fun ψ =>
          (some ψ, { B with truth := update B.truth (n, i) (t.1, t.2.1, ψ) })
        else just none B
    | _ => pure (none, B)
  -- Step 4 on *true*, which needs one view and true values. On *false* the adversary calls `close`.
  | .finish i j ψ => match B.phase j (n, i) with
    | some (.after s, v) => when (s = p.slots ∧ (∀ l ∈ H, B.opens (n, i) s l = some v) ∧ (v.top, v.low, ψ) = B.truth (n, i)) <|
      if ∀ l, p.above l + 8 * 196 ≤ (ψ l).val ∧ (ψ l).val + p.below l + 8 * 196 < q then
        let B := { B.close j (n, i) with sent := update B.sent (n, i) (insert j (B.sent (n, i))) }
        if ∀ l ∈ H, l ∈ B.sent (n, i) then ask (.release (n, i)) (·, B) else just none B
      else just none (B.close j (n, i))
    | _ => pure (none, B)
  | .close i j => just () (B.close j (n, i))

/-- One call of the adversary. All acts wait for the key. -/
def step : (x : Call p Γ) → Book p Γ → Adversary p (x.Reply × Book p Γ)
  | .key, B => (fun k => (k, { B with key := k })) <$> vault .key
  | .propose r, B => pure ((), { B with requests := B.requests ++ [r] })
  | .act n x, B => match B.key, B.requests[n]? with
    | some k, some r => B.act Q k.pk n r x
    | _, _ => pure (none, B)
  -- (I1): a drop closes the attempt to which the item is bound.
  | .drop j y, B => pure ((), match B.kept j y with
    | some (.bound a) => (B.close j a).mark j (· = y) .dropped
    | some _ => B.mark j (· = y) .dropped
    | none => B)
  -- (I5): a restart drops all items and attempts, and fails the batches that are under way.
  | .restart j, B => pure ((), { B with
      kept := update B.kept j fun _ => none, phase := update B.phase j fun _ => none
      status := update B.status j fun n => if B.status j n = .joined then .failed else B.status j n })
end Book

/-! ## The game -/
variable (p Γ) in
/-- The adversary calls the hash and the signers. -/
abbrev Network (α : Type) := Prog (Bytes ⊕ Call p Γ) (Two (fun _ => Out) Call.Reply) α
variable (Q : ℕ)
/-- The adversary with the honest signers around it, as a caller of the hash and the functionality. -/
def around {α : Type} (A : Network p Γ α) : Adversary p (α × Book p Γ) :=
  A.serve (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => Book.step Q x B) {}
/-- The functionality with no rule. Its last step shows `8 m + u` with no test. -/
def keeper (key : Key) : (x : Bytes ⊕ Ask p) → Seen p × Vault p → P (Two (fun _ => Out) Ask.Reply x × Seen p × Vault p)
  | .inl x, s => (·, s) <$> call x
  | .inr (.release a), s => pure (some (some (s.2.draw s.1 a).release), s)
  | .inr x, s => (fun r => (some r.1, s.1.note x r.1, r.2)) <$> answer key (fun _ => trueEntry key.1.2) x s.1 s.2
/-- The game of section 3 for one key, in which the hidden signers enter at most `Q` attempts. -/
def signing (A : Network p Γ (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let (((msg, σ), B), _) ← (around Q A).serve (keeper key) ({}, {})
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ msg ∉ B.signed)

/-! ## Many keys -/
variable (p Γ) in
/-- The adversary names one of `K` keys in each call, and the key of its forgery. -/
abbrev AnyNetwork (K : ℕ) := Prog (Bytes ⊕ Fin K × Call p Γ) (Two (fun _ => Out) fun x => x.2.Reply) (Fin K × Bytes × Sig)
variable {K : ℕ}
/-- One call under one key, with its book, its record and its secrets. -/
def whole (key : Key) (x : Call p Γ) (s : Book p Γ × Seen p × Vault p) : P (x.Reply × Book p Γ × Seen p × Vault p) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (Book.step Q x s.1).serve (keeper key) s.2
/-- The game with `K` runs of key generation under one profile and one corrupt set. A run that the adversary stops is one of them. -/
def signingMany (A : AnyNetwork p Γ K) : P Prop := do
  let key ← sample (each K fun _ => ideal Stock.key)
  let ((k, msg, σ), st) ← A.serve (σ := Fin K → Book p Γ × Seen p × Vault p) (fun
    | .inl x, st => (·, st) <$> call x
    | .inr x, st => (fun r => (r.1, update st x.1 r.2)) <$> whole Q (key x.1) x.2 (st x.1)) fun _ => ({}, {}, {})
  pure ((← accepts call 55 (key k).pub.pk msg σ) ∧ msg ∉ (st k).1.signed)
/-- The adversary against one key. It guesses a place for this key, and runs the other keys itself. -/
def anyKey [NeZero K] (A : AnyNetwork p Γ K) : Network p Γ (Bytes × Sig) := do
  let k ← sample (unif (Fin K)); let key ← sample (each K fun _ => ideal Stock.key)
  let ask := call (R := Two (fun _ => Out) (Call.Reply (p := p) (Γ := Γ)))
  (·.1.2) <$> A.serve (σ := Fin K → Book p Γ × Seen p × Vault p) (fun
    | .inl x, st => (·, st) <$> ask (.inl x)
    | .inr x, st => if x.1 = k then (·, st) <$> ask (.inr x.2) else
      (fun r => (r.1, update st x.1 r.2)) <$> (whole Q (key x.1) x.2 (st x.1)).via fun y => ask (.inl y)) fun _ => ({}, {}, {})

/-! ## The claims -/
/-- **One reader** (Lemma 1 on cores, and the paragraph on pads). The adversary with the signers around it wins the game under the rules
as often. Each act calls the hash at most four times and the functionality at most once. -/
def OneReader : Prop := ∀ (p : Profile) (Γ : Parties) (Q : ℕ) (A : Network p Γ (Bytes × Sig)), Γ.Ok →
  Pr (signing Q A) = Pr (game Q (Prod.fst <$> around Q A)) ∧
  ∀ h m, Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m → (Prod.fst <$> around Q A).Calls (h + 4 * m) m
/-- **The theorem,** for `K = n_key` keys, with ideal pads. The solvers are those of `bound`, around the adversary against one key. -/
def SignersUnforgeable : Prop := ∀ (p : Profile) (Γ : Parties) (Q K : ℕ) [NeZero K] (A : AnyNetwork p Γ K) (h m : ℕ),
  p.Ok → Γ.Ok → Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m →
  Pr (signingMany Q A) ≤ K * bound Q (Prod.fst <$> around Q (anyKey Q A)) (h + 8 * m) m
end NunatakCores
