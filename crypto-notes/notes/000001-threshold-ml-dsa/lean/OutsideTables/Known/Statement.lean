import OutsideTables.Statement.Wire.Translator

/-! # Frazil for outside signers, on messages: streams with a corrupt end

`Wire/Game` leaves streams, pads and MACs with a corrupt end out of the messages of honest parties, and lets the adversary name their part in tokens and seeds.
Here honest parties run the same code with no knowledge of who is corrupt: each sum runs over all peers. An entry of a table with a corrupt end holds a value
`κ` that may be anything, fixed before the key and the oracles are drawn. A uniform `κ` that the adversary reads is the mean over such values, which no claim states. A written player adds the known terms itself, so
both games have one law. Calls at corrupt holders are refused, since the adversary plays them. All else is as in `Wire/Game`. -/
noncomputable section
namespace OutsideTables.Wire.Known
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (bits smoothFactor)
open MoulinTables (Name Item Row floor)
variable {p : Profile} {R : Rings p} (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (κ : (z : Table R) → z.Val)

/-! ## The game -/
/-- The tables as honest parties read them: `κ` at each entry with a corrupt end, and the random function elsewhere. -/
def reading {Q : Type} {A : Q → Type} : (z : Q ⊕ Table R) → With R Q A (Two A Table.Val z)
  | .inl z => call (R := Two A Table.Val) (.inl z)
  | .inr (.rows z) => (fun v k a j => if a ∈ C ∨ j ∈ Cs then κ (.rows z) k a j else v k a j) <$> look (.rows z)
  | .inr (.parts n) => (fun v a j => if a ∈ C ∨ j ∈ Cs then κ (.parts n) a j else v a j) <$> look (.parts n)
  | .inr (.seeds n) => (fun v a j => if a ∈ C ∨ j ∈ Cs then κ (.seeds n) a j else v a j) <$> look (.seeds n)
  | .inr (.makers n) => (fun v e => if ∃ a ∈ C, a ∈ e then κ (.makers n) e else v e) <$> look (.makers n)
  | .inr (.pads l) => (fun v e => if ∃ j ∈ Cs, j ∈ e then κ (.pads l) e else v e) <$> look (.pads l)
  | .inr (.mac b a j s) => if a ∈ C ∨ j ∈ Cs then pure (κ (.mac b a j s)) else look (.mac b a j s)
  | .inr z => look z
/-- The holder that sends a message at this call. -/
def sender : Call p → Option p.Holder | .list j .. | .mask j .. | .open j .. | .answer j .. | .respond j .. => some j | _ => none
variable (key : Key)
/-- `Wire.sending`, with streams and pads toward all peers. -/
def sending (x : Call p) (e : R.L × R.K) (s : Desk R × Vault p) : With R Bytes (fun _ => Out) ((x.Reply × Option (Message R)) × Desk R × Vault p) := do
  let (r, s) ← booked C Cs cap key True x s
  (sends s.1.book e x r).elim (pure ((r, none), s)) fun y => (fun u => ((r, some ⟨y.2, u⟩), s)) <$> (send ∅ ∅ y.1 y.2).via (reading C Cs κ)
/-- `Wire.move`, where the code of helpers and signers names no corrupt set, and the adversary names no part of a token or seed. -/
def move : (x : Move R) → Desk R × Vault p → With R Bytes (fun _ => Out) (x.Reply × Desk R × Vault p)
  | .enrol a S, (W, V) => if a ∉ C ∧ W.book.key ≠ none ∧ #S = p.T then do
      (fun u => (some u, W, V)) <$> (enrol ∅ (← points C' key V (W.naming 0) 0 a) a S).via (reading C Cs κ)
    else pure (none, W, V)
  | .hand a b ν, (W, V) => (W.book.orders b).elim (pure (none, W, V)) fun x => if W.Ready C a b x then do
      let ν := W.naming b ν
      let (W, _) ← (List.range x.attempts).foldlM (fun s i => (·.2) <$> booked C Cs cap key True (.commit (nameOf b i) (ν.split C' (nameOf b i))) s) (W, V)
      let W := { W with named := update W.named b (some ν) }
      if ∀ i < x.attempts, nameOf b i ∈ W.book.committed then do
        let m ← points C' key V ν b a
        (fun u => (some u, { W with handed := insert (a, b) W.handed }, V)) <$>
          (hand ∅ ∅ m { ν with token := 0, seed := 0 } W.matrix a (m.noise ν · a) b x).via (reading C Cs κ)
      else pure (none, W, V)
    else pure (none, W, V)
  | .take j b w c mac, s => if j ∈ Cs then pure (False, s) else do
      booked C Cs cap key (← (macsHold ∅ s.1 j b c mac).via (reading C Cs κ)) (.take j b w c) s
  | .answer j n i e, s => if j ∈ Cs then pure (none, s) else (fun r => (r.1.2, r.2)) <$> sending C Cs cap κ key (.answer j n i) e s
  | .call x, s => if Plain x ∧ ∀ j ∈ sender x, j ∉ Cs then sending C Cs cap κ key x 0 s else pure ((x.refuse, none), s)
  | x, s => Wire.move C C' Cs cap key x s
def run {α : Type} (P' : Player R α) : P (α × Desk R × Vault p) := aside Table.law (P'.serve (σ := Desk R × Vault p) (fun
    | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move C C' Cs cap κ key x s) ({}, {}))
omit key in
/-- The game of `Wire/Game` on these moves. -/
def game (P' : Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let ((msg, σ), W, _) ← run C C' Cs cap κ key P'
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ msg ∉ W.book.signed)
omit key

/-! ## The known terms -/
/-- In the rows of `a` toward `S`. -/
def inRows (z : Home p) (a : p.Helper) (S : Finset p.Holder) : Rows R := fun k =>
  if k.group = z.group ∧ a ∈ R.senders z k then - ∑ j ∈ S ∩ Cs, κ (.rows z) k a j else 0
/-- In the streams of a keeper for an attempt. -/
def inParts (n : Name) (a : p.Helper) (S : Finset p.Holder) : Parts R := ∑ j ∈ S ∩ Cs, κ (.parts n) a j
/-- In the values of `a` for the attempt `n`. -/
def inGift (n : Name) (a : p.Helper) (S : Finset p.Holder) : Gift R :=
  let pads (O : Finset p.Helper) := ∑ l ∈ O ∩ C, signed a l (κ (.makers n) s(a, l))
  let t : Parts R := if ∃ t, p.keeper (.attempt n) t = a then inParts Cs κ n a S else 0
  (inRows Cs κ (.attempt n) a S, if a ∈ p.narrow n then (pads (p.narrow n)).2 else 0, (if a ∈ p.wide n then (pads (p.wide n)).1 else 0) - t.1, - t.2.1)
/-- A hand-off with its known terms. -/
def handed (a : p.Helper) (b : Name) (x : Order p) (u : Handed R) : Handed R where
  attempts i := if i < x.attempts then u.attempts i + inGift C Cs κ (nameOf b i) a x.signers else u.attempts i
  kits t := if R.κ * t < x.kits then u.kits t + inRows Cs κ (.kits b t) a x.signers else u.kits t
  sealed := u.sealed
  macs j := if j ∈ x.signers ∩ Cs then κ (.mac b a j u.sealed) else u.macs j
/-- The known parts of tokens and seeds, toward the signers `S`. -/
def naming (S : Finset p.Holder) (ν : Named R) : Named R :=
  { ν with token n a := (inParts Cs κ n a S).2.2, seed n a := ∑ j ∈ S ∩ Cs, κ (.seeds n) a j }
/-- In the message of `j` under the label `l`. -/
def inMessage (j : p.Holder) (l : Label R) : l.Msg :=
  let S := l.listing.signers; let x := l.position; let z := homes (R := R) S x
  let known {β : Type} [Zero β] (y : Item) (g : p.Helper → β) (t : p.Place) : β := if p.keeper y t ∈ C then g (p.keeper y t) else 0
  term (fun k => (k.grid R).weigh (R.senders (z k.group) k) Cᶜ (κ (.rows (z k.group)) k · j)) (known (.attempt x.attempt) (κ (.parts x.attempt) · j))
    (known (.coin l.listing.coin) (κ (.seeds l.listing.coin) · j)) l + ∑ i ∈ S ∩ Cs, signed j i (κ (.pads l) s(j, i))
def message (j : Option p.Holder) (y : Option (Message R)) : Option (Message R) := y.map fun y => ⟨y.1, y.2 + j.elim 0 (inMessage C Cs κ · y.1)⟩

/-- One move of the player for `Wire/Game`. It keeps the filed requests, and makes one move at most. -/
def shift : (x : Bytes ⊕ Move R) → (Name → Option (Order p)) → Player R (Two (fun _ => Out) Move.Reply x × (Name → Option (Order p))) :=
  let ask := call (R := Two (fun _ => Out) (Move.Reply (R := R)))
  fun
  | .inr (.enrol a S), t => (fun u : Option (Rows R) => (u.map (· + inRows Cs κ (.enrol S) a S), t)) <$> ask (.inr (.enrol a S))
  | .inr (.hand a b ν), t => (t b).elim (pure (none, t)) fun x =>
      (fun u : Option (Handed R) => (u.map (handed C Cs κ a b x), t)) <$> ask (.inr (.hand a b (naming Cs κ x.signers ν)))
  | .inr (.take j b w c mac), t => if j ∈ Cs then pure (False, t) else
      (·, t) <$> ask (.inr (.take j b w c (mac - (t b).elim 0 fun x => ∑ a ∈ C, κ (.mac b a j (own c b x a)))))
  | .inr (.answer j n i e), t => if j ∈ Cs then pure (none, t) else (fun y => (message C Cs κ (some j) y, t)) <$> ask (.inr (.answer j n i e))
  | .inr (.call (.order b x)), t => (fun r : Prop × Option (Message R) => (r, if r.1 then update t b (some x) else t)) <$> ask (.inr (.call (.order b x)))
  | .inr (.call x), t => if Plain x ∧ ∀ j ∈ sender x, j ∉ Cs then
      (fun r : x.Reply × Option (Message R) => ((r.1, message C Cs κ (sender x) r.2), t)) <$> ask (.inr (.call x)) else pure ((x.refuse, none), t)
  | x, t => (·, t) <$> ask x
/-- The player for `Wire/Game`. It runs the given player once. -/
def shifted {α : Type} (P' : Player R α) : Player R α := Prod.fst <$> P'.serve (shift C Cs κ) fun _ => none

/-! ## The claims -/
/-- **Known terms change nothing.** The output, the book of the signers and the vault are the same program in both games, and no count of calls grows. -/
def Shifts : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (κ : (z : Table R) → z.Val) (α : Type)
  (P' : Player R α), (∀ key, (fun r => (r.1, r.2.1.book, r.2.2)) <$> run C C' Cs cap κ key P' =
    (fun r => (r.1, r.2.1.book, r.2.2)) <$> Wire.run C C' Cs cap key (shifted C Cs κ P')) ∧
  ∀ h g m u, P'.Calls h g m u → (shifted C Cs κ P').Calls h g m u
/-- **The theorem on messages, with all streams in the messages.** The bound is that of `UnforgeableOnMessages`, for each `κ`. -/
def Unforgeable : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (κ : (z : Table R) → z.Val)
  (P' : Player R (Bytes × Sig)) (h g m u : ℕ) (ε ε' a : ℝ), Fine C C' Cs R ε ε' → cap ≤ 2 ^ 65 → P'.Calls h g m u →
  let h' := h + 34 * m; let m' := 3 * m + p.most * u; let y := endTerm C Cs cap (translate C C' Cs cap (shifted C Cs κ P')) h' m'
  Pr (game C C' Cs cap κ P') ≤ layer p cap g u ε ε' + m' * bits 256 + floor cap h' m' +
    smoothFactor ^ (3 * cap) * Real.exp (cap * Row.three.loss) * y ^ (1 - 1 / 256 : ℝ) ∧
  Pr (game C C' Cs cap κ P') ≤ layer p cap g u ε ε' + m' * bits 256 + floor cap h' m' + 2 ^ (0.19 + a / 256) * max y (bits a)

end OutsideTables.Wire.Known
