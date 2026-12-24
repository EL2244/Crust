import Pingo.Statement.Wire
import Pingo.Scores.Statement.Meets
import Pingo.Bound.Statement.Terms

/-! # Pingo: forgery

The adversary is the network and the coordinator, and it corrupts at most `f` parties from the start. It wins with a signature
that the stock verifier accepts on a message that, for each signer set, some honest member has not approved (level 4 of the
common game, counted at approval). A complete content of `proofs/pingo.md` gives such approvals, so this win is a win there, and the notion
is weaker than the one there. `Statement` lists this and the other limits.

* `Middle`: the check on shares, the locks and the integer masks turn the protocol into a player of the game on attempts.
* `Unforgeable`: with the theorem on that game, forgery is bounded by a decision problem on the dealt key and ML-DSA-65's
  SelfTargetMSIS, at written reductions.

**Premises.** The ideal parts are listed in `Statement/Protocol`, and draws are exact. The strings under twist have a shift of 32
bits and, if not void, an integer matrix near their rotation (`Twists.Fit`). The numbers `Z` and `t` bound the lack and the tail
over these strings (`Scores.Lacks`, `Scores.Tails`). The ends of the shells are the printed ones (`Scores.Ends`), which is proved.
**Counts** are read on the adversary's moves, so pools, proofs and answers count once for each signer, and attempts once for
each name of a pool, from step 2 on and also for a list that is refused, where `proofs/pingo.md` counts them at step 4. One piece of each mask is kept, and the
price of the masks is counted by proofs. -/
noncomputable section
namespace Pingo
open Classical Finset Function Real
open Common Common.Threshold Coin
variable {Γ : Family}

/-- On each path the weights of the calls sum to at most `n`. -/
def Weighs {Q α : Type} {R : Q → Type} (w : Q → ℕ) : Common.Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, n => ∀ b ∈ p.support, Weighs w (k b) n
  | .ask x k, n => w x ≤ n ∧ ∀ r, Weighs w (k r) (n - w x)
/-- The same, where the weight of a call reads a record `s` of the earlier calls. -/
def Tallies {Q σ α : Type} {R : Q → Type} (w : Q → σ → ℕ × σ) : Common.Prog Q R α → σ → ℕ → Prop
  | .ret _, _, _ => True
  | .draw p k, s, n => ∀ b ∈ p.support, Tallies w (k b) s n
  | .ask x k, s, n => (w x s).1 ≤ n ∧ ∀ r, Tallies w (k r) (w x s).2 (n - (w x s).1)
/-- The first command of each run, and the names that were counted. -/
abbrev Named (Γ : Family) := (Party Γ → ℕ → Option (Command (types Γ))) × Set (Layout Γ × (Place Γ → Salt))
/-- The attempts of a pool count once, when a signer first gets its layout with its list of step 2. -/
def naming : Move (scheme Γ) → Named Γ → ℕ × Named Γ
  | .step i n (.inl t), s => (0, if s.1 i n = none then update s.1 i (update (s.1 i) n (some t)) else s.1, s.2)
  | .step i n (.inr (.coins list)), s => match s.1 i n with
    | some (.other (some L)) => (if (L, list) ∈ s.2 then 0 else L.blocks * L.size, s.1, insert (L, list) s.2)
    | _ => (0, s)
  | _, s => (0, s)
/-- At most `q` calls of oracles and `m` steps of honest parties. Among these, at most `n` commands start a pool, with `w` attempts in all and `a`
if each list of step 2 counts once, at most `s` messages ask for a proof, and at most `r` ask for an answer. -/
structure Budget where (q m n w a s r : ℕ)
def Budget.Holds {α : Type} (N : Budget) (A : Adversary (scheme Γ) α) : Prop := ∀ v,
  Law.Calls Move.isOracle (A v) N.q ∧ Law.Calls (fun | .step .. => true | _ => false) (A v) N.m ∧
  Law.Calls (fun | .step _ _ (.inl (.other _)) => true | _ => false) (A v) N.n ∧
  Weighs (fun | .step _ _ (.inl (.other (some L))) => L.blocks * L.size | _ => 0) (A v) N.w ∧
  Tallies naming (A v) (fun _ _ => none, ∅) N.a ∧
  Law.Calls (fun | .step _ _ (.inr (.prove ..)) => true | _ => false) (A v) N.s ∧
  Law.Calls (fun | .step _ _ (.inr (.answer ..)) => true | _ => false) (A v) N.r
/-- A bound on all calls of oracles, those of honest signers and of the reduction among them. -/
def Budget.calls (N : Budget) : ℕ := N.q + 2 ^ 12 * (N.w + N.a + N.m + 1)
/-- A bound on the reduction's calls of the game on attempts. -/
def Budget.acts (N : Budget) : ℕ := 6 * N.w + 40 * N.a + 1
/-- The additive terms: equal bytes in step 1, clashes of digests, guesses and false proofs, failed honest proofs, and a matrix
that does not smooth. -/
def Budget.small (N : Budget) : ℝ :=
  N.n ^ 2 / 2 ^ 257 + 4 * N.calls ^ 2 / 2 ^ 512 + N.calls / 2 ^ 251 + N.s / 2 ^ 159 + 1 / 2 ^ 219
/-- The price of the integer masks at the order `α`. -/
def Budget.masks (N : Budget) (ρ : Row) (α : ℝ) : ℝ :=
  α * (0.51 * Masks.J * ((N.s * 305 + N.n * ρ.active * Bound.kappaSum ρ) / 4 ^ 43)) +
    (N.s * 311 + N.n * ρ.active * 128) * 2 ^ (-86.9 : ℝ)

/-- The shift has 32 bits, and the matrix of a rotation that is not void is near the rotation. -/
def Twists.Fit (tw : Twists) : Prop :=
  ∀ w, (0 ≤ tw.shift w ∧ tw.shift w < 2 ^ 32) ∧ (¬ tw.void w → Relation.Near Squares.close (tw.matrix w) (tw.turn w))
/-- The chance of a forgery. -/
def forgery (Γ : Family) (C : Finset (Party Γ)) (A : Adversary (scheme Γ) (Forgery (types Γ))) : ℝ :=
  let M : Model (scheme Γ) := .static fun _ => Γ.row.f
  M.adv (rom Γ) C (M.unapproved 4) A
/-- The family lies on a row, draws exactly, and deals by `deal`, which fits what the proof hands out. -/
structure Family.Proper (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (deal : PMF (Dealt Γ × Pair)) : Prop where
  row : Γ.row ∈ rows
  few : #C ≤ Γ.row.f
  draws : Γ.draws = exact Γ.row Γ.tw
  twists : Γ.tw.Fit
  deal : Γ.deal = deal.map Prod.swap
  fits : ∀ d ∈ Γ.deal.support, h.Fits C d.2 d.1

/-- **The protocol is a player of the game on attempts**, up to additive terms and the price of the masks. -/
def Middle : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active) (deal : PMF (Dealt Γ × Pair))
  (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget) (L : ℕ) (α : ℝ), Γ.Proper C h deal → N.Holds A → 2 ≤ α → α ≤ 2 ^ 12 →
  forgery Γ C A ≤ N.small + exp (N.masks Γ.row α) *
    (test Γ C h some).forgery ⟨N.a, N.r, L⟩ deal (reduction C h some A) ^ (1 - 1 / α)
/-- **The calls of the reduction.** -/
def ReductionCalls : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget), Γ.row ∈ rows → N.Holds A →
  (reduction C h some A).Calls N.calls N.acts

/-- The bound, for the sum `x` of the two advantages. -/
def Budget.bound (N : Budget) (ρ : Row) (R Z t α α' : ℝ) (L : ℕ) (x : ℝ) : ℝ :=
  let n := Scores.figures ρ Z α' t
  N.small + exp (N.masks ρ α) * (1 / 2 ^ 219 + JointTest.freshTerm n ⟨N.a, N.r, L⟩ N.calls N.acts + N.a * n.k ^ n.h * t +
    (Z * n.k ^ n.h) ^ N.a * n.M ^ (N.r / α') * (JointTest.loopFactor n L ^ N.a * R *
      (x + (N.calls + 2 ^ 8 * (L + 2) * N.acts + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / α')) ^ (1 - 1 / α)
/-- The key-only forger: the adversary under the outer layer, the simulator of the inner game and the simulator of the game on
attempts, whose pick loop has `L` rounds. -/
def forger (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active) (A : Adversary (scheme Γ) (Forgery (types Γ)))
    (N : Budget) (L : ℕ) := (test Γ C h some).forger ⟨N.a, N.r, L⟩ (reduction C h some A)

/-- **Forgery reduces to key-only forgery**, given what the proof hands out of the deal. The dealer deals by `deal` until the key
passes, which one deal does with chance `1/R`. -/
def ToKeyOnly : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R Z t α α' : ℝ) (A : Adversary (scheme Γ) (Forgery (types Γ)))
  (N : Budget) (L : ℕ), Γ.Proper C h (given deal pass) → (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Holds A →
  2 ≤ α → α ≤ 2 ^ 12 → 2 ≤ α' → α' ≤ 2 ^ 28 → 0 < L → 1 ≤ Z → 0 ≤ t → Scores.Lacks Γ C Z → Scores.Tails Γ C t →
  ∀ x, JointTest.keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forger C h some A N L) ≤ x →
  forgery Γ C A ≤ N.bound Γ.row R Z t α α' L x

/-- **Forgery reduces to a decision problem on the key and SelfTargetMSIS.** -/
def Unforgeable : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R Z t α α' : ℝ) (A : Adversary (scheme Γ) (Forgery (types Γ)))
  (N : Budget) (L : ℕ), Γ.Proper C h (given deal pass) → (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Holds A →
  2 ≤ α → α ≤ 2 ^ 12 → 2 ≤ α' → α' ≤ 2 ^ 28 → 0 < L → 1 ≤ Z → 0 ≤ t → Scores.Lacks Γ C Z → Scores.Tails Γ C t →
  let B := forger C h some A N L; let seen := deal.map fun d => (h.seen d.1, d.2)
  forgery Γ C A ≤ N.bound Γ.row R Z t α α' L
    (JointTest.decides seen (JointTest.accepting B) + World.rom.stmsis65 (JointTest.solving (seen.map (·.1)) B))
end Pingo
