import MoulinCores.Statement.Vault

/-! # Serac: honest signers, the gates of the ideal steps, and the game

The adversary plays the corrupt set `C`, the coordinator and the network. Each of its calls names one act of an honest signer or of
the functionality. The *book* holds the memory of the honest signers and the record of who has called what. It holds no secret, and
`act` is the code that reads it. The rules (I1) to (I5) of proofs/cores.md and the steps 1 to 4 of section 3 of
proofs/serac.md are its tests.

The game leaves out tests that only hold the adversary back, so it has the moves of both kinds of key.

* Helpers are left out. A batch goes on once its honest signers have joined.
* Check comes with the last stage under each profile, and Release does not wait for its answer.
* A kit may come from any pool of the same signers, and a nonce or kit from other preparers.
* A signer that has joined a batch may enter also after it has failed this batch or restarted.
* Each message that is handed to Top counts as approved.
* A second or early message is refused and closes nothing, where (I4) closes the attempt.
* To join on an item that is bound to an attempt, the adversary first has the signer close that attempt.
* The coordinator's last step, which forms the hint and tests the signature, is the adversary's own.

Some moves of proofs/serac.md have no call here. A request names a crew of the profile, new items by their index and a carried block in its own slot, and a
reply holds one value for each place. Each key has a book of its own, so no request names an item of another key. A signer of that file
refuses such a request by its test on `kid`, which the model builds in. -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical
variable (p : Profile)

inductive Item | block (b : Block p) | nonce (n : Name) | kit (κ : Name)
/-- The state of an item that a signer holds (I1). A lock names a batch. -/
inductive Hold | free | locked (n : ℕ) | bound (a : Name) | spent | dropped
inductive Program | attempts | nonces | kits
/-- A request for a batch of `size` attempts, nonces or kits. Attempt `i` names a nonce, and in each slot the birth of a carried block or
`none` for a new one. -/
structure Request where
  (program : Program) (crew : p.Crew) (size : ℕ) (nonce : ℕ → Name) (carried : ℕ → p.Slot → Option Name)
/-- Where a signer stands in a batch. -/
inductive Status | idle | joined | passed | failed
/-- Where a signer stands in an open attempt: before Top, after Top, before and after the opening of a stage, and before Release. -/
inductive Phase | ready | topped | before (s : ℕ) | after (s : ℕ) | releasing
/-- At most `tries` attempts start, and the verdict is asked for at most `tests` times. -/
structure Counts where (tries tests : ℕ)

/-- The memory of the honest signers, and the record of the functionality. -/
structure Book where
  key : Option Public := none
  keyed : Prop := False
  /-- A batch is named by its place in this list. This stands for the label with its fresh salts. -/
  requests : List (Request p) := []
  status : p.Party → ℕ → Status := fun _ _ => .idle
  held : p.Party → Item p → Option Hold := fun _ _ => none
  /-- `none` for an attempt that is closed, or not yet ready. -/
  phase : p.Party → Name → Option (Phase × View) := fun _ _ => none
  /-- New items that were drawn, attempts by the steps that they have had (`bared`: a spoil showed the dither), spoiled batches, and blocks
  that a spoil showed. -/
  (made : Set (Item p) := ∅) (started rounded bared asked : Set Name := ∅) (spoiled : Set ℕ := ∅) (shown : Set (Block p) := ∅)
  entered : Name → Finset p.Party := fun _ => ∅
  /-- The points of the nonces of a batch, from its first pass on. -/
  splits : ℕ → Option (ℕ → Split p) := fun _ => none
  tops : Name → p.Party → Option Bytes := fun _ _ => none
  opens : Name → ℕ → p.Party → Option View := fun _ _ _ => none
  releases : Name → p.Party → Option View := fun _ _ => none
  /-- The view of a Release that all honest signers called with true values. -/
  agreed : Name → Option View := fun _ => none
  signed : List Bytes := []
  (tries tests : ℕ := 0)

/-- The acts in batch `n`. An index names an attempt, nonce or kit of this batch. `hear` and `tell` hand a signer the coordinator's replies,
true or false, and `ask` asks for the verdict. -/
inductive Act
  | join (j : p.Party) | pass (j : p.Party) (points : ℕ → Split p) | fail (j : p.Party)
  | nonce (i : ℕ) (known : Pieces (Fin 256 → Short)) | kit (i : ℕ) (known : Pieces Fp) | block (i : ℕ) (b : p.Slot) (v : p.Named)
  | start (i : ℕ) | enter (i : ℕ) (j : p.Party) (R : Vec 6 Fq) (δ : Vec 5 ℝ)
  | round (i : ℕ) (J : Vec 6 ℕ) (υ : High) (v : p.Named)
  | spoil | showBlock (i : ℕ) (b : p.Slot) | showDither (i : ℕ)
  | top (i : ℕ) (j : p.Party) (msg : Bytes) | hear (i : ℕ) (j : p.Party) (w : High)
  | open (i : ℕ) (j : p.Party) (kit : Name) | tell (i : ℕ) (j : p.Party) (ψ : Vec 6 Fq) (D : Fp)
  | release (i : ℕ) (j : p.Party) | ask (i : ℕ) | close (i : ℕ) (j : p.Party)
variable {p} in
/-- What an act shows. The last opening of an attempt on one view also shows `D` and the answer of Check. -/
abbrev Act.Shows : Act p → Type
  | nonce .. => Fin 256 → Short | enter .. => Vec 6 Fq | showBlock .. => Vec 6 Fq × p.Coins | showDither _ => Dither
  | top .. => High | «open» .. => Vec 6 Fq × Option (Fp × Prop × Option Dither) | release .. => Option Prop
  | ask _ => Option (Vec 5 Fq) | _ => Unit
/-- The calls of the adversary beside the hash. -/
inductive Call
  | key | propose (r : Request p) | act (n : ℕ) (x : Act p) | drop (j : p.Party) (y : Item p) | restart (j : p.Party)
variable {p} in
/-- A refused act gets `none`. -/
abbrev Call.Reply : Call p → Type | key => Option Public | act _ x => Option x.Shows | _ => Unit
/-- Code that calls the hash and the vault. -/
abbrev Code := Prog (Bytes ⊕ Ask p) (Two (fun _ => Out) Ask.Reply)

variable {p}
def hash (x : Bytes) : Code p Out := call (R := Two (fun _ => Out) Ask.Reply) (.inl x)
def vault (x : Ask p) : Code p x.Reply := call (R := Two (fun _ => Out) Ask.Reply) (.inr x)
/-- The batch that made an item. -/
def Item.batch : Item p → ℕ | block b => b.1.1 | nonce n => n.1 | kit κ => κ.1
namespace Request
variable (r : Request p) (n : ℕ)
/-- The block of attempt `i` in a slot, if the request is that of batch `n`. -/
def blockAt (i : ℕ) (b : p.Slot) : Block p := ((r.carried i b).getD (n, i), b)
/-- The items at index `i`: a nonce and blocks for an attempt, or the one new nonce or kit. -/
def Names (i : ℕ) (y : Item p) : Prop := i < r.size ∧ match r.program with
  | .attempts => y = .nonce (r.nonce i) ∨ ∃ b, y = .block (r.blockAt n i b)
  | .nonces => y = .nonce (n, i)
  | .kits => y = .kit (n, i)
/-- A named item is new. -/
def New (y : Item p) : Prop := ∃ i < r.size, match r.program with
  | .attempts => ∃ b, r.carried i b = none ∧ y = .block ((n, i), b)
  | .nonces => y = .nonce (n, i)
  | .kits => y = .kit (n, i)
/-- A named item is carried. -/
def Carries (y : Item p) : Prop := r.program = .attempts ∧ ∃ i < r.size, y = .nonce (r.nonce i) ∨ ∃ b a, r.carried i b = some a ∧ y = .block (a, b)
end Request

namespace Book
variable (C : Finset p.Party) (N : Counts) (B : Book p)
/-- Signer `j` holds the item as free. A block keeps its crew, and a nonce or kit keeps its signers. -/
def Free (j : p.Party) (c : p.Crew) (y : Item p) : Prop := B.held j y = some .free ∧
  ∃ r, B.requests[y.batch]? = some r ∧ p.signers r.crew = p.signers c ∧ ∀ b, y = .block b → r.crew = c
/-- Sets the state of the items that meet `P`. -/
def mark (j : p.Party) (P : Item p → Prop) (h : Hold) : Book p :=
  { B with held := update B.held j fun y => if P y then some h else B.held j y }
def setStatus (j : p.Party) (n : ℕ) (s : Status) : Book p := { B with status := update B.status j (update (B.status j) n s) }
def setPhase (j : p.Party) (a : Name) (s : Option (Phase × View)) : Book p := { B with phase := update B.phase j (update (B.phase j) a s) }
/-- Closes an attempt, and frees the items that are still bound to it. -/
def close (j : p.Party) (a : Name) : Book p := (B.mark j (B.held j · = some (.bound a)) .free).setPhase j a none
/-- *Pass* at `j`. An attempt is whole if all its carried items are still locked to this batch. Its items are then bound and it is
ready. Other new items, and other items that are still locked to this batch, are free. -/
def pass (n : ℕ) (r : Request p) (j : p.Party) : Book p :=
  let Whole (i : ℕ) := r.program = .attempts ∧ i < r.size ∧ ∀ y, r.Names n i y → r.New n y ∨ B.held j y = some (.locked n)
  { B.setStatus j n .passed with
    held := update B.held j fun y => if h : ∃ i, Whole i ∧ r.Names n i y then some (.bound (n, h.choose))
      else if r.New n y ∨ B.held j y = some (.locked n) then some .free else B.held j y
    phase := update B.phase j fun a => if a.1 = n ∧ Whole a.2 then some (.ready, { msg := [] }) else B.phase j a }

/-- One act in batch `n`, which has the request `r`, under the public key `pk`. -/
def act (pk : PK) (n : ℕ) (r : Request p) (x : Act p) : Code p (Option x.Shows × Book p) :=
  let H := p.signers r.crew \ C
  let On := ∀ j ∈ H, B.status j n ≠ .idle
  let Passed := ∃ j, B.status j n = .passed
  let when {β : Type} (P : Prop) (f : Code p (β × Book p)) : Code p (Option β × Book p) :=
    if P then (fun o => (some o.1, o.2)) <$> f else pure (none, B)
  match x with
  -- (I2): each item is named once, and each carried one is free under this crew.
  | .join j => when (j ∈ H ∧ B.status j n = .idle ∧ (∀ i i' y, r.Names n i y → r.Names n i' y → i = i') ∧
      ∀ y, r.Carries y → B.Free j r.crew y) (pure ((), (B.mark j r.Carries (.locked n)).setStatus j n .joined))
  | .fail j => when (B.status j n = .joined) (pure ((), (B.mark j (B.held j · = some (.locked n)) .dropped).setStatus j n .failed))
  -- A pass needs all new items, all entries and all roundings. The first pass of a batch of nonces names their points.
  | .pass j points => when (B.status j n = .joined ∧ On ∧ n ∉ B.spoiled ∧ (∀ y, r.New n y → y ∈ B.made) ∧
      (r.program = .attempts → ∀ i < r.size, (n, i) ∈ B.rounded) ∧
      (r.program = .nonces → ∀ i < r.size, ∑ l ∈ H, (points i).unit l = 1))
      (pure ((), { B.pass n r j with splits := update B.splits n (some ((B.splits n).getD points)) }))
  | .nonce i known => when (On ∧ r.New n (.nonce (n, i)) ∧ .nonce (n, i) ∉ B.made)
      ((·, { B with made := insert (.nonce (n, i)) B.made }) <$> vault (.nonce (n, i) known))
  | .kit i known => when (On ∧ r.New n (.kit (n, i)) ∧ .kit (n, i) ∉ B.made)
      ((·, { B with made := insert (.kit (n, i)) B.made }) <$> vault (.kit (n, i) known))
  | .block i b v => when (On ∧ r.New n (.block ((n, i), b)) ∧ .block ((n, i), b) ∉ B.made)
      ((·, { B with made := insert (.block ((n, i), b)) B.made }) <$> vault (.block ((n, i), b) v))
  | .start i => when (On ∧ r.program = .attempts ∧ i < r.size ∧ (n, i) ∉ B.started ∧ B.tries < N.tries ∧
      ∀ b, .block (r.blockAt n i b) ∈ B.made)
      ((·, { B with started := insert (n, i) B.started, tries := B.tries + 1 }) <$> vault (.start (n, i)
        ⟨H, r.nonce i, (B.splits (r.nonce i).1).elim ⟨0, 0⟩ (· (r.nonce i).2), fun b => (r.blockAt n i b).1⟩))
  | .enter i j R δ => when (B.status j n ≠ .idle ∧ (n, i) ∈ B.started ∧ j ∉ B.entered (n, i))
      ((·, { B with entered := update B.entered (n, i) (insert j (B.entered (n, i))) }) <$> vault (.enter (n, i) j R δ))
  | .round i J υ v => when ((n, i) ∈ B.started ∧ B.entered (n, i) = H ∧ (n, i) ∉ B.rounded ∧ p.OnGrid J)
      ((·, { B with rounded := insert (n, i) B.rounded }) <$> vault (.round (n, i) J υ v))
  | .spoil => when (On ∧ r.program = .attempts ∧ ¬ Passed) (pure ((), { B with spoiled := insert n B.spoiled }))
  | .showBlock i b => when (n ∈ B.spoiled ∧ i < r.size ∧ .block (r.blockAt n i b) ∈ B.made ∧ r.blockAt n i b ∉ B.shown)
      ((·, { B with shown := insert (r.blockAt n i b) B.shown }) <$> vault (.spoilBlock (r.blockAt n i b)))
  | .showDither i => when (n ∈ B.spoiled ∧ (n, i) ∈ B.started ∧ (n, i) ∉ B.bared)
      ((·, { B with bared := insert (n, i) B.bared }) <$> vault (.spoilDither (n, i)))
  -- Step 1. The call of the last honest signer on one message settles the attempt.
  | .top i j msg => when ((B.phase j (n, i)).map (·.1) = some .ready) do
      let tops := update (B.tops (n, i)) j (some msg)
      let B := { B.setPhase j (n, i) (some (.topped, { msg })) with tops := update B.tops (n, i) tops }
      if ∀ l ∈ H, tops l = some msg then (·, { B with signed := msg :: B.signed }) <$> vault (.settle (n, i) msg)
      else (·, B) <$> vault (.top (n, i) {b | j ∈ p.openers r.crew b ∧ ∀ l ∈ p.openers r.crew b \ C, tops l = some msg})
  | .hear i j w => match B.phase j (n, i) with
    | some (.topped, v) => do
      let (_, c) ← challengeOf hash (← digest hash pk v.msg) w
      pure (some (), if Admitted c then B.setPhase j (n, i) (some (.before 0, { v with top := w, chal := c })) else B.close j (n, i))
    | _ => pure (none, B)
  -- Steps 2 and 3, with (I3). At the last stage the view takes the kit, and the signer also calls Mask and Check.
  | .open i j kit => match B.phase j (n, i) with
    | some (.before s, v) =>
      let Spent (y : Item p) := (∃ b, p.stage b = s ∧ y = .block (r.blockAt n i b)) ∨ s = p.last ∧ y = .kit kit
      when ((∀ b, p.stage b = s → B.held j (.block (r.blockAt n i b)) = some (.bound (n, i))) ∧
          (s = p.last → B.Free j r.crew (.kit kit))) do
        let v := if s = p.last then { v with kit } else v
        let opens := update (B.opens (n, i) s) j (some v)
        let B := { (B.mark j Spent .spent).setPhase j (n, i) (some (.after s, v)) with
          opens := update B.opens (n, i) (update (B.opens (n, i)) s opens) }
        let ψ ← vault (.low (n, i)
          {b | p.stage b = s ∧ j ∈ p.openers r.crew b ∧ ∀ l ∈ p.openers r.crew b \ C, opens l = some v} v.chal)
        if s = p.last ∧ ∀ l ∈ H, opens l = some v then
          pure ((ψ, some (← vault (.mask (n, i) v), ← vault (.check (n, i) v))), B)
        else pure ((ψ, none), B)
    | _ => pure (none, B)
  | .tell i j ψ D => match B.phase j (n, i) with
    | some (.after s, v) =>
      let v := { v with low := fun l => if p.stage (p.slot l) = s then ψ l else v.low l }
      pure (some (), if ∀ l, p.stage (p.slot l) = s → p.Inside l (ψ l) then
          B.setPhase j (n, i) (some (if s = p.last then (.releasing, { v with mask := D }) else (.before (s + 1), v)))
        else B.close j (n, i))
    | _ => pure (none, B)
  -- Step 4.
  | .release i j => match B.phase j (n, i) with
    | some (.releasing, v) => when (B.held j (.nonce (r.nonce i)) = some (.bound (n, i))) do
      let releases := update (B.releases (n, i)) j (some v)
      let B := { (B.mark j (· = .nonce (r.nonce i)) .spent).close j (n, i) with releases := update B.releases (n, i) releases }
      if ∀ l ∈ H, releases l = some v then do
        let t ← vault (.truth (n, i) v)
        pure (some t, if t then { B with agreed := update B.agreed (n, i) (some v) } else B)
      else pure (none, B)
    | _ => pure (none, B)
  | .ask i => match B.agreed (n, i) with
    | some v => when ((n, i) ∉ B.asked ∧ B.tests < N.tests)
      ((·, { B with asked := insert (n, i) B.asked, tests := B.tests + 1 }) <$> vault (.verdict (n, i) v))
    | none => pure (none, B)
  | .close i j => pure (some (), B.close j (n, i))

/-- One call of the adversary. All acts wait for a key that has passed its test. -/
def step : (x : Call p) → Book p → Code p (x.Reply × Book p)
  | .key, B => if B.keyed then pure (B.key, B) else (fun k => (k, { B with key := k, keyed := True })) <$> vault .key
  | .propose r, B => pure ((), { B with requests := B.requests ++ [r] })
  | .act n x, B => match B.key, B.requests[n]? with
    | some k, some r => B.act C N k.pk n r x
    | _, _ => pure (none, B)
  -- (I1): a drop closes the attempt to which the item is bound.
  | .drop j y, B => pure ((), match B.held j y with
    | some (.bound a) => (B.close j a).mark j (· = y) .dropped
    | some _ => B.mark j (· = y) .dropped
    | none => B)
  -- (I5): a restart drops all items and attempts, and fails the batches that are under way.
  | .restart j, B => pure ((), { B with
      held := update B.held j fun _ => none, phase := update B.phase j fun _ => none
      status := update B.status j fun n => if B.status j n = .joined then .failed else B.status j n })
end Book

/-! ## The game -/
variable (p)
/-- The adversary calls the hash and the signers. -/
abbrev Adversary (α : Type) := Prog (Bytes ⊕ Call p) (Two (fun _ => Out) Call.Reply) α
variable {p} (C : Finset p.Party) (N : Counts)
/-- The adversary with the honest signers around it, as code that calls the hash and the vault. -/
def around {α : Type} (A : Adversary p α) : Code p (α × Book p) :=
  A.serve (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => Book.step C N x B) {}
/-- The vault under a key, beside the hash. -/
def keeper (key : Key) : (x : Bytes ⊕ Ask p) → Vault p → P (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => (·, V) <$> call x
  | .inr x, V => sample (Vault.answer key x V)
/-- The adversary wins with a signature that the stock verifier accepts under a key that passed its test, on a message that is not
signed. The seed and the matrix are uniform, and the key is a stock key. -/
def game (A : Adversary p (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let (((msg, s), B), _) ← (around C N A).serve (keeper key) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ msg ∉ B.signed)

end MoulinCores
