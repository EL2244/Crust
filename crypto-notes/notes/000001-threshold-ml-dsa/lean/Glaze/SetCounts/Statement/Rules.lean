import Glaze.Counted.Statement.Ledger
/-! # Glaze with a count for each signer set: the rules, from the steps of honest members

Lemma 3 of proofs/glaze-set-counts.md, on its rules (N1) to (N3), and the order of Release, Close and Open that the slots of Lemma 4 need. The
state holds marks, ledgers and the stage of each block at each honest party. The adversary runs the
steps below in any order. A mark comes before the first binding in a pool, and in the early form before the party opens its first secret.

**Given, as rules of the steps.** A party binds and answers a block once, scores between these, and answers only on an admissible pick (Lemma 7 (b) and step 8
of proofs/glaze.md). A content fixes the picks (7 (c)). An answer needs
the own score of each honest member (4 (b), by the abort of Game 5). A pool number never returns and has one set and one size at all parties (7 (a), (c), Table B), so its ledger and flag have one life. A party opens its first
secret on one list in a pool (7 (a)) and tests the cap on attempts there, and no step ties the size to blocks or places. All parties hold one class. Steps are serial, so a drop is final, and marks have one birth and never fall. Corruption is static. The aborts of Games 1 and 5 are not priced.
**Left out:** messages, keys, nonces and any tie of these steps to a game of Glaze, the picks of attempts that are not released, the width of 64 bits, large
sets, and the births, names and locks of Tables A and B. -/
noncomputable section
namespace SetCounts.Rules
open Function Classical
open JointTest (Chal)
open Glaze.Game.Joined.Counted (formats Admissible power charge)

/-- A block: its pool and its number. -/
abbrev Block := ℕ × ℕ
/-- The honest members of each set, the set of each pool, the pick at place `k` of a block under a content, the format `(τ, 100 θ, P)`, `n_P`, `n_o`, `U`, the form, the attempts of each pool and their cap
(`2¹⁴` in proofs/glaze-set-counts.md). Two switches serve the controls: rule (N3), and the
wait for the scores of all honest members. -/
structure World (P S : Type) where
  (honest : S → Finset P) (set : ℕ → S) (pick : Block → ℕ → ℕ → Chal) (format : ℕ × ℕ × ℕ) (pools lanes bound : ℕ) (early : Bool) (size : ℕ → ℕ) (most : ℕ) (drops hears : Bool)
/-- Counts of marked pools, flags, opened first secrets, ledgers, the content that a party has bound, its sent scores, its drops and the place that it has answered. -/
structure State (P S : Type) where
  (marks : P → S → ℕ) (marked opened : P → ℕ → Prop) (ledger : P → ℕ → Fin 128 → ℤ) (content : P → Block → Option ℕ) (sent dropped : P → Block → Prop) (answer : P → Block → Option ℕ)
variable {P S : Type} (w : World P S) (σ : State P S)
def World.members (b : Block) : Finset P := w.honest (w.set b.1)
def World.Lane (b b' : Block) : Prop := b.1 = b'.1 ∧ b.2 % w.lanes = b'.2 % w.lanes
def State.Pending (i : P) (b : Block) : Prop := σ.content i b ≠ none ∧ σ.answer i b = none ∧ ¬ σ.dropped i b
/-- Adds a pair to a relation, sets one value, and adds a charge. -/
def plus {A : Type} (r : P → A → Prop) (i : P) (a : A) : P → A → Prop := fun j x => r j x ∨ (j = i ∧ x = a)
def put {A X : Type} (f : P → A → X) (i : P) (a : A) (x : X) : P → A → X := update f i (update (f i) a x)
def State.charged (i : P) (n : ℕ) (c : Chal) : P → ℕ → Fin 128 → ℤ := put σ.ledger i n (σ.ledger i n + charge c)

/-- The steps of an honest party `i`. A charge stays at a refusal. A drop stands also for a refused step and for the end of a process. -/
inductive Step : State P S → State P S → Prop
  | mark σ i n : i ∈ w.honest (w.set n) → ¬ σ.marked i n → σ.marks i (w.set n) < w.pools →
      Step σ { σ with marks := put σ.marks i (w.set n) (σ.marks i (w.set n) + 1), marked := plus σ.marked i n }
  | reveal σ i n : i ∈ w.honest (w.set n) → (w.early → σ.marked i n) → w.size n ≤ w.most → Step σ { σ with opened := plus σ.opened i n }
  | bind σ i b y : i ∈ w.members b → σ.marked i b.1 → σ.content i b = none →
      Step σ { σ with content := put σ.content i b (some y), dropped := fun j x => σ.dropped j x ∨ (w.drops ∧ j = i ∧ w.Lane b x ∧ σ.Pending i x) }
  | score σ i b : σ.Pending i b → Step σ { σ with sent := plus σ.sent i b }
  | answer σ i b y k : σ.Pending i b → σ.content i b = some y → σ.sent i b → (w.hears → ∀ j ∈ w.members b, σ.sent j b) → Admissible w.format.1 w.format.2.1 (w.pick b y k) →
      (∀ z, σ.ledger i b.1 z + charge (w.pick b y k) z ≤ 2 ^ 16 * w.bound) → Step σ { σ with ledger := σ.charged i b.1 (w.pick b y k), answer := put σ.answer i b (some k) }
  | refuse σ i b c : σ.Pending i b → Admissible w.format.1 w.format.2.1 c → Step σ { σ with ledger := σ.charged i b.1 c, dropped := plus σ.dropped i b }
  | drop σ i b : σ.Pending i b → Step σ { σ with dropped := plus σ.dropped i b }
def start : State P S := ⟨0, fun _ _ => False, fun _ _ => False, 0, fun _ _ => none, fun _ _ => False, fun _ _ => False, fun _ _ => none⟩
abbrev Later := Relation.ReflTransGen (Step w)

/-- All honest members have opened their first secret in the pool. They have bound the block to one content, they have all answered under one label, and the
block waits. The file proofs/glaze.md also asks of a complete block that each
commitment of a cheater has a preimage in the log. Here more blocks are complete, and from Game 1 on no honest member scores on the further ones. -/
def Listed (n : ℕ) : Prop := ∀ i ∈ w.honest (w.set n), σ.opened i n
def Complete (b : Block) : Prop := ∃ y, ∀ i ∈ w.members b, σ.content i b = some y
def Released (b : Block) (y k : ℕ) : Prop := ∀ i ∈ w.members b, σ.content i b = some y ∧ σ.answer i b = some k
def Waits (b : Block) : Prop := Complete w σ b ∧ (∀ y k, ¬ Released w σ b y k) ∧ (∀ i ∈ w.members b, ∀ j ∈ w.members b, ∀ k ∈ σ.answer i b, ∀ k' ∈ σ.answer j b, k = k') ∧
  ∀ i ∈ w.members b, ¬ σ.dropped i b

/-- For all worlds on either format in which each set has an honest member and both rules hold, and all states that can be reached. -/
def Reached (C : ∀ {P S : Type}, World P S → State P S → Prop) : Prop :=
  ∀ (P S : Type) (w : World P S) (σ : State P S), w.format ∈ formats → (∀ s, (w.honest s).Nonempty) → w.drops → w.hears → Later w start σ → C w σ
/-- **(a)** At most `n_P` pools of a set have a complete block, and in the early form a complete list. A complete list keeps the cap on attempts. -/
def Marks : Prop := Reached fun w σ => ∀ s, {n | w.set n = s ∧ ∃ j, Complete w σ (n, j)}.encard ≤ w.pools ∧ (w.early → {n | w.set n = s ∧ Listed w σ n}.encard ≤ w.pools) ∧
  ∀ n, Listed w σ n → w.size n ≤ w.most
/-- **(b)** The releases of a pool have `∑ |c(ζ)|² ≤ U` at each root, and number at most `U/τ`. -/
def Ledgers : Prop := Reached fun w σ => ∀ (n : ℕ) (L : List (ℕ × ℕ × ℕ)), (L.map (·.1)).Nodup → (∀ x ∈ L, Released w σ (n, x.1) x.2.1 x.2.2) →
  (∀ j, (L.map fun x => power (w.pick (n, x.1) x.2.1 x.2.2) j).sum ≤ w.bound) ∧ L.length ≤ w.bound / w.format.1
/-- **(c)** At most one block of a lane waits. So at `n_o ≥ 1` at most `n_P n_o` blocks of a set wait, the count that `Π₀` reads. -/
def Lanes : Prop := Reached fun w σ => (∀ b b', w.Lane b b' → Waits w σ b → Waits w σ b' → b = b') ∧
  (0 < w.lanes → ∀ s, {b : Block | w.set b.1 = s ∧ Waits w σ b}.encard ≤ w.pools * w.lanes)
/-- **(d)** A complete block that does not wait has no later release, and a block has one release at most. -/
def Closes : Prop := Reached fun w σ => ∀ σ' b y k, Later w σ σ' → Released w σ' b y k →
  (Complete w σ b → ¬ Waits w σ b → Released w σ b y k) ∧ ∀ y' k', Released w σ b y' k' → (y', k') = (y, k)
/-- **The order of a step.** A block that is released in a step waited before it, so its slot is open, and its pick is admissible. A block that begins to wait completes in this step. A complete block stays
complete, and if it does not wait it never waits later, so a block opens a slot once. -/
def Order : Prop := Reached fun w σ => ∀ σ' b, (Step w σ σ' →
  (∀ y k, Released w σ' b y k → ¬ Released w σ b y k → Waits w σ b ∧ Admissible w.format.1 w.format.2.1 (w.pick b y k)) ∧ (Waits w σ' b → ¬ Waits w σ b → ¬ Complete w σ b)) ∧
  (Later w σ σ' → Complete w σ b → Complete w σ' b ∧ (¬ Waits w σ b → ¬ Waits w σ' b))
/-- **Witness.** Two honest members with one pool, two lanes and `U = 12,500` open their secrets and reach a release while another block waits. **Controls.** With rule (N3) dropped, or with answers that wait for no other score, two blocks
wait on one lane. -/
def Runs : Prop := ∃ c, Admissible 49 4476 c ∧ let w (drops hears : Bool) : World Bool Unit := ⟨fun _ => .univ, fun _ => (), fun _ _ _ => c, (49, 4476, 556), 1, 2, 12500, true, fun _ => 2 ^ 14, 2 ^ 14, drops, hears⟩
  (∃ σ, Later (w true true) start σ ∧ Listed (w true true) σ 0 ∧ Released (w true true) σ (0, 0) 0 0 ∧ Waits (w true true) σ (0, 1)) ∧
  ∀ x ∈ [w false true, w true false], ∃ σ, Later x start σ ∧ Waits x σ (0, 0) ∧ Waits x σ (0, 2)

end SetCounts.Rules
