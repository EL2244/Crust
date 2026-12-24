import Pingo.Robust.Statement.Tosses
import Pingo.Robust.Statement.Disputes

/-! # Robust Pingo: many signer sets, and many records under lasting keys

`Statement/Owner` and `Tosses` have one signer set, and `Statement/Disputes` has one record. Here the same games run side by side, and the bounds pay no union over sets or records. The other premises and limits
of these files hold.

**What the types give for free.** Pieces under different names are independent. The protocol needs for this the chain `sm`, `ct`, `tr`, `lst`, `pid` with no collision and the tester's test of its own `ct` or `vx`,
and a test or guess names its set freely and reads labels of this set only. A name of a key has one record, at all honest parties and at the judge. In the protocol `kid` hashes the record, and this collision is in
no term here. That the digest of a question hashes the name of its key is no premise: without it an adversary can bring the clash to 1 by moving a claim across records, and for
such an adversary `Lasting` says nothing. Terms read the question alone, so a question must hold the matrix of its key, as when the name is the whole public record.
**Left out.** `HidesMany` needs uniform pieces, while signer sets use pieces modulo the prime, and that swap is not stated, so it has no instance in the protocol in which sets differ. All names share `n`, `d` and the field, so proofs over sets and ties over all parties are two games
that no claim joins, and `Sound`, `SoundSum` and `Sketches` are not lifted. All records share one description and one corrupt set, so a leak of the store of a retired key is outside. -/
noncomputable section
namespace Pingo.Robust
open Finset Function Classical Common Seeds
open Adaptive.Records (Scheme)
open scoped ENNReal

/-- One host for each name, with a state of its own. A call names its host. -/
def sideBySide {ι Q σ : Type} {R : Q → Type} [Fintype ι] (start : ι → PMF σ) (answer : ι → (x : Q) → σ → PMF (R x × σ)) : Env (ι × Q) fun x => R x.2 :=
  ⟨ι → σ, indep start, fun x s => (answer x.1 x.2 (s x.1)).map fun r => (r.1, update s x.1 r.2)⟩

namespace Owner
/-- **Lemma O (b) over many signer sets**, each with its places and corrupt places, for `m` tests in all. -/
def HidesMany : Prop := ∀ (n d : ℕ) (ι W M F α : Type) [Fintype ι] [Fintype W] [Fintype M] [Field F] [Fintype F] (π : ι → Places n F)
  (S : ι → Setting W M F n d) (A : Prog (ι × Call W M F n) (fun x => Call.Ans d x.2) α) (m : ℕ), (∀ i, #(S i).corrupt ≤ d) → d + 2 ≤ n →
  Law.Calls (fun x => x.2.tests) A m →
  statDist ((sideBySide (fun i => ((S i).real (π i) id).start) fun i => ((S i).real (π i) id).answer).law A)
    ((sideBySide (fun i => ((S i).simulated (π i)).start) fun i => ((S i).simulated (π i)).answer).law A) ≤ m / Fintype.card F

/-- **Lemma T (a) and the guess of a toss over many signer sets**, for `m` tests and `k` guesses in all. -/
def UnguessedMany : Prop := ∀ (n d : ℕ) (ι W M F B α : Type) [Fintype ι] [Fintype W] [Fintype M] [Field F] [Fintype B] [Nonempty B] (π : ι → Places n F)
  (S : ι → Setting W M F n d) (fe : B → F) (γ : ℝ≥0∞) (A : Prog (ι × (Call W M F n ⊕ Finset W × F)) (fun x => Two (Call.Ans d) (fun _ => Prop) x.2) α)
  (m k : ℕ), (∀ i, #(S i).corrupt ≤ d) → d + 2 ≤ n → (∀ x, piece fe x ≤ γ) → Law.Calls (fun x => x.2.elim Call.tests fun _ => false) A m →
  Law.Calls (fun x => x.2.isRight) A k →
  let E := sideBySide (σ := ((W ⊕ M → Sets n d → F) × (W → Option (Scene M F)) × Prop) × Prop) (fun i => ((S i).guessing (π i) fe).start) fun i => ((S i).guessing (π i) fe).answer
  (E.start.bind fun u => (lawWith E.answer A u).map fun r => ∃ i, (r.2 i).1.2.2 ∨ (r.2 i).2) True ≤ (m + k) * γ
end Owner

namespace Pair.World
variable {N : ℕ} {S : Setting N} (W : World S) {Γ : Scheme} {G K : Type} {RG : G → Type} (kid : S.Question → K)
/-- The question of a step. -/
def Step.question : Step (S := S) Γ → S.Question | .complain q | .gate q .. | .sums q .. | .opens q .. => q
/-- The honest parties, with one record for each name of a key. An act that names a record carries this name, and a step reads the record of its question. The name on other acts and the field
`record` of the state are not read. -/
def lasting : (x : G ⊕ K × W.Act Γ) → (K → Option W.Record) × W.State → Code Γ N RG (Two RG (fun _ => Answer S Γ) x × (K → Option W.Record) × W.State)
  | .inl y, s => (·, s) <$> call (R := Two RG (Scheme.Call.Reply Γ N)) (.inl y)
  | .inr (κ, .record r), s => pure (.refused, update s.1 κ ((s.1 κ).or (some r)), s.2)
  | .inr (_, .step x), s => (s.1 (kid x.question)).elim (pure (.refused, s)) fun r => (fun y => (y.1, s.1, y.2)) <$> W.ends r x s.2
  | .inr (_, x), s => (fun y => (y.1, s)) <$> W.parties (.inr x) s.2
variable (B : Prog (G ⊕ K × W.Act Γ) (Two RG fun _ => Answer S Γ) (Cert S Γ))
/-- One run: the certificate, the records, the state of the parties, and whether the last claim verifies. -/
def plays : Code Γ N RG (Cert S Γ × ((K → Option W.Record) × W.State) × Prop) := do
  let (c, s) ← B.serve (W.lasting kid) (fun _ => none, ⟨none, [], []⟩)
  pure (c, s, ← service (.check (S.party c.q c.e) (W.last c.q c.e c.k c.t) c.σ))
/-- An end has passed its gate toward an honest far end, under a record in which honest ends hold the same leaves, or the certificate names an honest party. -/
def harms : Code Γ N RG Prop := (fun y => (∃ x ∈ y.2.1.2.passed, ∃ r ∈ y.2.1.1 (kid x.1), r.Ok ∧ S.party x.1 (!x.2) ∉ W.corrupt) ∨
  ∃ r ∈ y.2.1.1 (kid y.1.q), y.2.2 ∧ r.Names y.1 ∧ S.party y.1.q y.1.e ∉ W.corrupt) <$> W.plays kid B
/-- Two questions of the run have one digest, or the opening in the certificate clashes with the tree of its signer. -/
def clash : Code Γ N RG Prop := (fun y => (∃ q q', q ≠ q' ∧ S.digest q = S.digest q' ∧ ∀ x ∈ [q, q'], x = y.1.q ∨ ∃ e, (x, e) ∈ y.2.1.2.claimed) ∨
  ∃ r ∈ y.2.1.1 (kid y.1.q), Clash (W.hashes r.sid (S.pair y.1.q)) (r.own y.1.q y.1.e) S.depth (S.place y.1.q y.1.k) y.1.o) <$> W.plays kid B
end Pair.World

/-- **Gates and certificates under lasting keys.** One term of EUF-CMA for each party and one clash serve all records together. -/
def Pair.Lasting : Prop := ∀ (N : ℕ) (S : Pair.Setting N) (W : Pair.World S) (Γ : Scheme) (G K : Type) (RG : G → Type) (E : Env G RG)
  (kid : S.Question → K) B, Injective W.code → (Γ.beside N False E).Pr (W.harms (Γ := Γ) kid B) ≤
    ∑ i, (Γ.scheme RG).euf E (Scheme.forger ((fun _ => True) <$> W.plays kid B) i) + (Γ.beside N True E).Pr (W.clash kid B)

/-- **The count of signatures over all records.** An adversary with at most `n` acts gets at most `n` signatures. Each forger signs for all records (Theorem 1
of proofs/pingo-robust.md allows
`2⁷⁸` for each key, so `R` times as many in all), no claim counts a forger's calls of its signing oracle, and `Whole` still pays `R N` terms. -/
def Pair.SignaturesMany : Prop := ∀ (N : ℕ) (S : Pair.Setting N) (W : Pair.World S) (Γ : Scheme) (G K : Type) (RG : G → Type) (kid : S.Question → K) B (n : ℕ),
  B.Calls Sum.isRight n → (W.plays (Γ := Γ) (RG := RG) kid B).Calls (fun | .inr (.sign ..) => true | _ => false) n

end Pingo.Robust
