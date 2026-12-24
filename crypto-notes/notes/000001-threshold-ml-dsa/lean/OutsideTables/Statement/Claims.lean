import OutsideTables.Statement.Signers
import MoulinTables.Statement.Claims

/-! # Frazil for outside signers: one use, and the theorem over the ideal steps

**Model.** The hash of FIPS 204 and `H₊` are classical random oracles, and the seed and the matrix are uniform and apart from them. Corruption is static. Key
generation, the outputs of batches, Commit, List, Mask and Release are ideal, names, salts and digests are ideal, and the noise is drawn exactly. No state is
copied. The win is on a new message, for one key. Over the ideal steps the proof needs fewer than `T` corrupt holders and at most `h` corrupt helpers, and no
honest majority of helpers. The messages and the engine need one.

**The forger** is that of Frazil, around the adversary with its book and an *adapter*, which turns each ideal step here into steps of Frazil's vault. It runs
the adversary once. The remarks on costs, counts and the end term in `MoulinTables/Statement/Claims` and `Simulator` hold here too. The term `m 2^-256` pays for a
call of `H₊` that holds the honest seeds of a coin before its list is complete, which proofs/outside-tables.md counts among the stops of its Lemma 2. -/
noncomputable section
namespace OutsideTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits smoothFactor)
open MoulinTables (Name Item Position Plus Toss Fp Fit Row floor)
variable {p : Profile}

/-! ## One use -/
/-- What the calls of the vault have used: also the positions of each complete list under its coin, the lists with `⊥`, the latest complete list of an item, and the
attempts that passed, with their lists. -/
structure Used where
  made : Set Item := ∅
  (committed tested void : Set Name := ∅)
  masks : Name → Option (Name × Chal × Fp) := fun _ => none
  lists : Name → Option (List Position) := fun _ => none
  latest : Item → Name := fun _ => 0
  passed : Set (Name × Name) := ∅
/-- The attempt `a` and the kit `κ` stand at position `i` of the complete list `n`, which has no `⊥` and is the latest one that names the kit. -/
def Used.At (u : Used) (a κ n : Name) (l : List Position) (i : ℕ) : Prop :=
  u.latest (.kit κ) = n ∧ u.lists n = some l ∧ n ∉ u.void ∧ ∃ x ∈ l[i]?, x.attempt = a ∧ x.kit = κ
/-- Items are drawn once and before use. An attempt is committed once and tested once, a coin has one complete list, and a kit masks once. An item of an earlier
complete list stands there after a position that has passed. A verdict reads the number that its kit has shown, and comes in the latest list of its items, after
refusals at all earlier positions. So a list gives one release at most. -/
def Used.Allows (u : Used) : Ask p → Prop
  | .nonce a _ => .attempt a ∉ u.made
  | .kit κ _ => .kit κ ∉ u.made
  | .commit a .. => .attempt a ∈ u.made ∧ a ∉ u.committed
  | .complete l .. => u.lists l.coin = none ∧ l.items.Nodup ∧ ∀ x ∈ l.positions,
      x.attempt ∈ u.committed ∧ x.attempt ∉ u.tested ∧ .kit x.kit ∈ u.made ∧ u.masks x.kit = none ∧
      ∀ n, ∀ l' ∈ u.lists n, ∀ i : ℕ, ∀ y ∈ l'[i]?, y.attempt = x.attempt ∨ y.kit = x.kit → ∃ z ∈ l'.take i, (n, z.attempt) ∈ u.passed
  | .mask a κ c => u.masks κ = none ∧ Fit c ∧ ∃ n l i, u.At a κ n l i
  | .verdict a κ c v => a ∉ u.tested ∧ u.masks κ = some (a, c, v) ∧ ∃ n l i, u.At a κ n l i ∧ u.latest (.attempt a) = n ∧
      ∀ z ∈ l.take i, z.attempt ∈ u.tested ∧ (n, z.attempt) ∉ u.passed
  | _ => True
def Used.note (u : Used) : (x : Ask p) → x.Reply → Used
  | .nonce a _, _ => { u with made := insert (.attempt a) u.made }
  | .kit κ _, _ => { u with made := insert (.kit κ) u.made }
  | .commit a .., _ => { u with committed := insert a u.committed }
  | .complete l _ named, _ => { u with
      lists := update u.lists l.coin (some l.positions), void := if named = none then insert l.coin u.void else u.void
      latest := fun y => if y ∈ l.items then l.coin else u.latest y }
  | .mask a κ c, v => { u with masks := update u.masks κ (some (a, c, v)) }
  | .verdict a .., z => { u with
      tested := insert a u.tested, passed := if z = none then u.passed else insert (u.latest (.attempt a), a) u.passed }
  | _, _ => u
/-- Each call of the vault on each path is allowed, whatever the replies are. -/
def Obeys {α : Type} : Code p α → Used → Prop
  | .ret _, _ => True
  | .draw _ k, u => ∀ b, Obeys (k b) u
  | .ask (.inl _) k, u => ∀ r, Obeys (k r) u
  | .ask (.inr x) k, u => u.Allows x ∧ ∀ r, Obeys (k r) (u.note x r)
/-- The premises on the profile and the corrupt sets. -/
def Bounded (C : Finset p.Helper) (Cs : Finset p.Holder) : Prop := p.Ok ∧ #C ≤ p.h ∧ #Cs < p.T
/-- **One use** (what Lemma 3 (b) says of the calls). -/
def OneUse : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (α : Type) (A : Adversary p α), Bounded C Cs →
  Obeys (around C Cs Q A) {}
/-- **What the book shows at each time** (Lemma 3 (a), the last part of (c), and the last claim of Theorem 4). A signer answers in a complete list with no `⊥`, after
refusals at all earlier positions. It answers an attempt on one view, and Respond reads the pick and the number of such a view, so it meets one challenge. The first
part of (c), on tokens, has no claim. A signed message was listed by all honest members of a set of
`T` holders, and there is one. A list has one release at most. -/
def InOrder : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (α : Type) (A : Adversary p α) (H : Bytes → Out) (key : Key),
  Bounded C Cs → ∀ e ∈ (fixed H ((around C Cs Q A).serve (keeper key) {})).support, let B := e.1.2
    (∀ j l i π v, .answer l i π v ∈ B.called j → (∃ r ∈ B.records l.coin, r.list = l ∧ r.named ∧ ∀ i' < i, r.verdicts i' = some false) ∧
      ∀ l' i' π' v', .answer l' i' π' v' ∈ B.called j → (l'.at i').attempt = (l.at i).attempt → View.answer l' i' π' v' = .answer l i π v) ∧
    (∀ j n, ∀ o ∈ B.lists j n, ∀ i ∈ o.answered, ∃ π ∈ o.picks[i]?, ∃ v ∈ o.told i, .answer o.list i π v ∈ B.called j) ∧
    (∀ m ∈ B.signed, ∃ l : Listing p, l.msg = m ∧ #l.signers = p.T ∧ (l.signers \ Cs).Nonempty ∧ B.Agreed Cs l (.list l)) ∧
    ∀ n, ∀ r ∈ B.records n, ∀ i i', r.verdicts i = some true → r.verdicts i' = some true → i = i'

/-- A signer has answered after a position whose told number was false, or that passes. -/
def Late (key : Key) (V : MoulinTables.Vault p.helpers) (called : p.Holder → Set (View p)) : Prop :=
  ∃ j l i π v i' π' v', .answer l i π v ∈ called j ∧ .answer l i' π' v' ∈ called j ∧ i' < i ∧ let x := l.at i'
    (v' ≠ MoulinTables.statistic key.2 (V.nonces x.attempt) π'.chal + (V.kits x.kit).mask ∨ (V.kits x.kit).Passes .three (MoulinTables.index p.seeds v'))
/-- **A signer answers only after true numbers and refusals at all earlier positions** (this part of Lemma 3 (a), on the true values). -/
def NeverLate : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (α : Type) (A : Adversary p α) (H : Bytes → Out) (key : Key),
  Bounded C Cs → ∀ e ∈ (fixed H ((around C Cs Q A).serve (keeper key) {})).support, ¬ Late key e.2.items e.1.2.called

/-- A signer has masked on a list that is not complete, or two signers have masked one position of one list under different picks. -/
def Early (Cs : Finset p.Holder) (called : p.Holder → Set (View p)) : Prop := ∃ j l i π, .mask l i π ∈ called j ∧
  ((∃ j' ∈ l.signers \ Cs, .list l ∉ called j') ∨ ∃ j' π', .mask l i π' ∈ called j' ∧ π' ≠ π)
/-- **A signer masks only on a complete list, and all mask under one pick** (a further part of Lemma 3 (a)). The event reads no seeds. The clause on lists with `⊥` stands in
`InOrder`, and has no claim on messages. -/
def NeverEarly : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (α : Type) (A : Adversary p α) (H : Bytes → Out) (key : Key),
  Bounded C Cs → ∀ e ∈ (fixed H ((around C Cs Q A).serve (keeper key) {})).support, ¬ Early Cs e.1.2.called

/-! ## The forger -/
/-- The list as Frazil's vault names it. -/
def Listing.inner (l : Listing p) : MoulinTables.Listing p.helpers := ⟨∅, l.msg, l.coin, l.positions⟩
variable (p) in
/-- What the adapter keeps: the matrix, the sums `∑ y_a - μ`, the seeds and the coin of each complete list with no `⊥`, and a table for all other calls of `H₊`. -/
structure Link where
  A : Mat := 0
  sums : Name → Vec 5 Fq := 0
  tossed : Listing p → Option (Seeds p × Toss) := fun _ => none
  shifts : Seeds p × Listing p × ℕ → Option Plus := fun _ => none
/-- The adapter. -/
def adapt : (x : Bytes ⊕ Ask p) → Link p → MoulinTables.Code p.helpers (Two (fun _ => Out) Ask.Reply x × Link p)
  | .inl x, s => (·, s) <$> MoulinTables.hash x
  | .inr .key, s => (fun k : Option Public => (k, { s with A := (k.map (·.1.2)).getD 0 })) <$> MoulinTables.vault .key
  | .inr (.nonce a known), s => (·, s) <$> MoulinTables.vault (.nonce a known)
  | .inr (.kit κ known), s => (·, s) <$> MoulinTables.vault (.kit κ known)
  | .inr (.commit a C split), s => (fun r : Vec 5 Fq × Vec 6 Fq => (r.2 + s.A.app r.1, { s with sums := update s.sums a r.1 })) <$>
      MoulinTables.vault (.commit a C split)
  | .inr (.plus e l i), s => match s.tossed l with
    | some (e', κ) => if e = e' then (·, s) <$> MoulinTables.vault (.plus κ l.inner i) else
        (fun r => (r.1, { s with shifts := r.2 })) <$> sample (MoulinTables.lookUp s.shifts (e, l, i))
    | none => (fun r => (r.1, { s with shifts := r.2 })) <$> sample (MoulinTables.lookUp s.shifts (e, l, i))
  | .inr (.complete l C named), s => do
    let e := l.mix C named (← sample (unif (Seeds p)))
    if named = none then pure (e, s) else do
      MoulinTables.vault (.coin l.coin); let κ : Toss ← MoulinTables.vault (.complete l.inner)
      pure (e, { s with tossed := update s.tossed l (some (e, κ)) })
  | .inr (.mask a κ c), s => (·, s) <$> MoulinTables.vault (.mask a κ c)
  | .inr (.verdict a κ c v), s => (fun z : Option (Vec 5 Fq) => (z.map (· + s.sums a), s)) <$> MoulinTables.vault (.verdict a κ c v)
variable (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ)
/-- The key-only forger. -/
def forger (A : Adversary p (Bytes × Sig)) (k : Public) : P (Bytes × Sig) :=
  toNma (MoulinTables.bare p.helpers) ((·.1.1) <$> (around C Cs Q A).serve adapt {}) k

/-! ## The theorem -/
/-- The adversary makes at most `h` calls of the hash and `m` other calls. -/
def Adversary.Calls {α : Type} (A : Adversary p α) (h m : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧ Law.Calls Sum.isRight A m
/-- Key-only forgery of stock ML-DSA-65 with `t` given, with the term for collisions. -/
def endTerm (A : Adversary p (Bytes × Sig)) (h m : ℕ) : ℝ :=
  World.rom.nma65 true (forger C Cs Q A) + (h + 2 ^ 18 * (m + 1)) ^ 2 * bits 512
/-- **The theorem over the ideal steps, for one key,** at the order 256. The floor is that of Frazil in three rounds. -/
def Unforgeable : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ),
  Bounded C Cs → Q ≤ 2 ^ 65 → A.Calls h m →
  Pr (game C Cs Q A) ≤ m * bits 256 + floor Q h m + smoothFactor ^ (3 * Q) * Real.exp (Q * Row.three.loss) * endTerm C Cs Q A h m ^ (1 - 1 / 256 : ℝ)
/-- **In numbers.** Beside the added terms, which are `2^-94` at `2^65` attempts and up to `2^128` calls and moves, the end term is raised by at most `0.19 + a/256` bits from `2^-a` on. -/
def InNumbers : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) (a : ℝ),
  Bounded C Cs → Q ≤ 2 ^ 65 → A.Calls h m →
  Pr (game C Cs Q A) ≤ m * bits 256 + floor Q h m + 2 ^ (0.19 + a / 256) * max (endTerm C Cs Q A h m) (bits a)
/-- The forger calls the hash once for each call of the hash, and at most 544 times for each other call of the adversary. -/
def ForgerCalls : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) (k : Public),
  A.Calls h m → Law.Calls (fun _ => true) (forger C Cs Q A k) (h + 544 * m)

end OutsideTables
