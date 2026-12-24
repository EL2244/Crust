import LargeFew.Statement.Signers

/-! # Frazil for large groups with few signers: one use, and the theorem over the ideal steps

**Model.** The hash of FIPS 204 and H₊ are classical random oracles, and the seed and the matrix are uniform and apart from them. Corruption is static. Key
generation, the outputs of batches, Commit, List, Mask and Release are ideal, salts and digests are ideal, and the noise is drawn exactly. No state is copied. The
win is on a *new* message, for one key: one that no complete list holds. A list is complete when all honest members of a set of T signers have listed it, which
is one beside T - 1 corrupt signers. Over the ideal steps the proof needs at most f corrupt helpers and an honest member in each L. The premise of fewer than T
corrupt signers does no work here, since ideal steps show nothing to a set with no honest member. It serves the messages (Wire).

**The forger** is that of LargeTables, around the adversary with its book and an *adapter*, which turns each ideal step here into steps of the vault there. It
runs the adversary once. Only the first name of an attempt goes to that vault. Under each other name the adapter draws Ω uniformly, which costs one more factor e_s.
The remarks on costs, counts and the end term in LargeTables/Statement/Claims and Simulator hold here too. The forger also decides admits and equality on
Said, which are taken as cheap.

**The terms.** The floor pays twice for bad matrices. Its term m 2^-255 pays for a call of H₊ that holds all seeds of a list before the last one leaves. A false
D*, MAC, seed or showing is refused for free here. So ε_layer, which is 2^-124.8 at 2^128 calls, 2^67 kits and w = 8, and
with it the bound on guesses (Guesses), enter only the bound on messages (Wire/Translator). The terms for the engine, keys, repairs, records, equal values of μ and the noise from tables have
no part here. No claim of this file says that honest parties sign. -/
noncomputable section
namespace LargeFew
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits smoothFactor)
open MoulinTables (Name Item Position Plus Fit)
open LargeTables (Long loss)
variable {p : Profile}

/-! ## One use -/
variable (p) in
/-- What the calls of the vault have used: the names with a Commit for each attempt, newest first, the number of attempts that have one, the positions of each complete
list, the lists with ⊥, the latest complete list of an item, and the attempts that passed, with their lists. -/
structure Used where
  made : Set Item := ∅
  (names : Name → List p.Req := fun _ => []) (tries : ℕ := 0) (tested : Set Name := ∅)
  numbers : Name → Option (Name × Chal × Long) := fun _ => none
  (lists : Coin p → Option (List Position) := fun _ => none) (void : Set (Coin p) := ∅)
  (latest : Item → Option (Coin p) := fun _ => none) (passed : Set (Coin p × Name) := ∅)
/-- The attempt a and the kit κ stand at position i of the complete list n, which has no ⊥ and is the latest one that names the kit. -/
def Used.At (u : Used p) (a κ : Name) (n : Coin p) (l : List Position) (i : ℕ) : Prop :=
  u.latest (.kit κ) = some n ∧ u.lists n = some l ∧ n ∉ u.void ∧ ∃ x ∈ l[i]?, x.attempt = a ∧ x.kit = κ
/-- Items are drawn once and before use. An attempt has one Commit under a name and at most N names, and at most Q attempts have one. At the call that completes
a list, each of its attempts has
one name only. A coin has one complete list, a kit shows one number, and an attempt is tested once. An item of an earlier complete list stands there after a
position that has passed. A verdict reads the number that its kit has shown, and comes in the latest list of its items, after refusals at all earlier positions. So
an attempt and a kit have one live position at most, and a list gives one release at most. -/
def Used.Allows (u : Used p) (Q : ℕ) : Ask p → Prop
  | .nonce a => .attempt a ∉ u.made
  | .kit κ => .kit κ ∉ u.made
  | .commit x a .. => .attempt a ∈ u.made ∧ x ∉ u.names a ∧ (u.names a).length < p.N ∧ (u.names a = [] → u.tries < Q)
  | .complete l .. => u.lists l.coin = none ∧ l.items.Nodup ∧ l.positions.length ≤ p.longest ∧ ∀ x ∈ l.positions,
      u.names x.attempt = [l.coin.1] ∧ x.attempt ∉ u.tested ∧ .kit x.kit ∈ u.made ∧ u.numbers x.kit = none ∧
      ∀ n, ∀ l' ∈ u.lists n, ∀ i : ℕ, ∀ y ∈ l'[i]?, y.attempt = x.attempt ∨ y.kit = x.kit → ∃ z ∈ l'.take i, (n, z.attempt) ∈ u.passed
  | .number a κ c => u.numbers κ = none ∧ Fit c ∧ ∃ n l i, u.At a κ n l i
  | .verdict x a κ c D => a ∉ u.tested ∧ u.numbers κ = some (a, c, D) ∧ ∃ n l i, n.1 = x ∧ u.At a κ n l i ∧ u.latest (.attempt a) = some n ∧
      ∀ z ∈ l.take i, z.attempt ∈ u.tested ∧ (n, z.attempt) ∉ u.passed
  | _ => True
def Used.note (u : Used p) : (x : Ask p) → x.Reply → Used p
  | .nonce a, _ => { u with made := insert (.attempt a) u.made }
  | .kit κ, _ => { u with made := insert (.kit κ) u.made }
  | .commit x a .., _ => { u with names := update u.names a (x :: u.names a), tries := if u.names a = [] then u.tries + 1 else u.tries }
  | .complete l _ known, _ => { u with
      lists := update u.lists l.coin (some l.positions), void := if known = none then insert l.coin u.void else u.void
      latest := fun y => if y ∈ l.items then some l.coin else u.latest y }
  | .number a κ c, D => { u with numbers := update u.numbers κ (some (a, c, D)) }
  | .verdict _ a .., z => { u with
      tested := insert a u.tested, passed := {y | y ∈ u.passed ∨ z ≠ none ∧ u.latest (.attempt a) = some y.1 ∧ y.2 = a} }
  | _, _ => u
/-- Each call of the vault on each path is allowed, whatever the replies are. -/
def Obeys {α : Type} (Q : ℕ) : Code p α → Used p → Prop
  | .ret _, _ => True
  | .draw _ k, u => ∀ b, Obeys Q (k b) u
  | .ask (.inl _) k, u => ∀ r, Obeys Q (k r) u
  | .ask (.inr x) k, u => u.Allows Q x ∧ ∀ r, Obeys Q (k r) (u.note x r)
/-- The premises on the profile and the corrupt sets. -/
def Bounded (C : Finset p.Helper) (Cs : Finset p.Signer) : Prop := p.Ok ∧ #C ≤ p.f ∧ #Cs < p.T
/-- **One use:** with the book around the adversary, each call of the vault is allowed. -/
def OneUse : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (α : Type) (A : Adversary p α), Bounded C Cs →
  Obeys Q (around C Cs Q A) {}
/-- **A signed message was listed on one list by all honest members of a set of T signers,** and there is one. This restates how the book signs. The claim on
one release lies in OneUse, for a call of List. -/
def Approved : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (α : Type) (A : Adversary p α) (H : Bytes → Out) (key : Key),
  Bounded C Cs → ∀ e ∈ (fixed H ((around C Cs Q A).serve (keeper key) {})).support, ∀ m ∈ e.1.2.signed,
    ∃ l : Listing p, l.msg = m ∧ #l.signers = p.T ∧ (l.signers \ Cs).Nonempty ∧ e.1.2.Agreed Cs { list := l }

/-! ## The forger -/
/-- The list as the vault for large groups names it. -/
def Listing.inner (l : Listing p) : LargeTables.Listing p.makers := ⟨∅, l.msg, l.coin.1.code l.coin.2, l.positions⟩
variable (p) in
/-- What the adapter keeps: the matrix, the sums ∑ y_a - μ of first names, the seeds and the coin of each complete list with no ⊥, and a table for all other calls of H₊. -/
structure Link where
  A : Mat := 0
  sums : Name → Option (Vec 5 Fq) := fun _ => none
  tossed : Listing p → Option (Seeds p × Digest) := fun _ => none
  shifts : Seeds p × Listing p × ℕ → Option Plus := fun _ => none
/-- The adapter. -/
def adapt : (x : Bytes ⊕ Ask p) → Link p → LargeTables.Code p.makers (Two (fun _ => Out) Ask.Reply x × Link p)
  | .inl x, s => (·, s) <$> LargeTables.hash x
  | .inr .key, s => (fun k : Option Public => (k, { s with A := (k.map (·.1.2)).getD 0 })) <$> LargeTables.vault .key
  | .inr (.nonce a), s => (·, s) <$> LargeTables.vault (.nonce a)
  | .inr (.kit κ), s => (·, s) <$> LargeTables.vault (.kit κ)
  | .inr (.commit _ a D split), s => if s.sums a = none then
      (fun r : Vec 5 Fq × Vec 6 Fq => (r.2 + s.A.app r.1, { s with sums := update s.sums a (some r.1) })) <$> LargeTables.vault (.commit a D split)
    else (·, s) <$> sample (unif (Vec 6 Fq))
  | .inr (.plus e l i), s => match s.tossed l with
    | some (e', κ) => if e = e' then (·, s) <$> LargeTables.vault (.plus κ l.inner i) else
        (fun r => (r.1, { s with shifts := r.2 })) <$> sample (MoulinTables.lookUp s.shifts (e, l, i))
    | none => (fun r => (r.1, { s with shifts := r.2 })) <$> sample (MoulinTables.lookUp s.shifts (e, l, i))
  | .inr .seed, s => (·, s) <$> sample (unif Word)
  | .inr (.complete l j known), s => do
    let u ← sample (unif Word)
    known.elim (pure (u, s)) fun e => do
      LargeTables.vault (.coin l.inner.coin); let κ : Digest ← LargeTables.vault (.complete l.inner)
      pure (u, { s with tossed := update s.tossed l (some (update e j u, κ)) })
  | .inr (.number a κ c), s => (·, s) <$> LargeTables.vault (.number a κ c)
  | .inr (.verdict _ a κ c D), s => (fun z : Option (Vec 5 Fq) => (z.map (· + (s.sums a).getD 0), s)) <$> LargeTables.vault (.verdict a κ c D)
variable (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ)
/-- The key-only forger. -/
def forger (A : Adversary p (Bytes × Sig)) (k : Public) : P (Bytes × Sig) :=
  toNma (LargeTables.bare p.makers) ((·.1.1) <$> (around C Cs Q A).serve adapt {}) k

/-! ## The theorem -/
/-- The adversary makes at most h calls of the hash and m other calls, among them the calls of H₊. -/
def Adversary.Calls {α : Type} (A : Adversary p α) (h m : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧ Law.Calls Sum.isRight A m
/-- The terms outside the power: bad matrices and bad values of SampleInBall, fresh points, a guess of the last seed, and the far end. -/
def floor (Q h m : ℕ) : ℝ := bits 215 + (h + 2 ^ 18 * (m + 1)) * (m + 1) * bits 489 + m * bits 255 + 2 * Q * bits 166
/-- Key-only forgery of stock ML-DSA-65 with t given, with the term for collisions. -/
def endTerm (A : Adversary p (Bytes × Sig)) (h m : ℕ) : ℝ :=
  World.rom.nma65 true (forger C Cs Q A) + (h + 2 ^ 18 * (m + 1)) ^ 2 * bits 512
/-- **Unforgeability over the ideal steps, for one key,** at the order 256, with the power (N + 2) Q of e_s. -/
def Unforgeable : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ),
  Bounded C Cs → Q ≤ 2 ^ 65 → A.Calls h m →
  Pr (game C Cs Q A) ≤ floor Q h m + smoothFactor ^ ((p.N + 2) * Q) * Real.exp (Q * loss) * endTerm C Cs Q A h m ^ (1 - 1 / 256 : ℝ)
/-- **In numbers.** Beside the floor, the end term is raised by at most 0.19 + a/256 bits from 2^-a on, as for LargeTables. The floor holds 2^-165 for each attempt, so
2^-100 at 2^65 attempts, and 2^-127 at 2^128 moves. -/
def InNumbers : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) (a : ℝ),
  Bounded C Cs → Q ≤ 2 ^ 65 → A.Calls h m →
  Pr (game C Cs Q A) ≤ floor Q h m + 2 ^ (0.19 + a / 256) * max (endTerm C Cs Q A h m) (bits a)
/-- The forger calls the hash once for each call of the hash, and at most 544 times for each other call of the adversary. -/
def ForgerCalls : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) (k : Public),
  A.Calls h m → Law.Calls (fun _ => true) (forger C Cs Q A k) (h + 544 * m)
/-- **The bound in numbers ends in the lattice problems,** at written solvers that run the forger once. Their running time and calls are not counted. -/
def ToLattices : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) (a : ℝ),
  Bounded C Cs → Q ≤ 2 ^ 65 → A.Calls h m →
  Pr (game C Cs Q A) ≤ floor Q h m + 2 ^ (0.19 + a / 256) * max (MoulinTables.latticeTerm (forger C Cs Q A) h m) (bits a)

end LargeFew
