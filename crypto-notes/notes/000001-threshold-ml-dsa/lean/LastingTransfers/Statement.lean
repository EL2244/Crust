import Common.Dist
/-! # Tags on a link: the check tree by tree, and the count of paths

Lemmas 3 and 4 of proofs/lasting-transfers.md (section 5), with the remark after Lemma 4.

*The check (Lemma 3).* A verifier holds a digit `d` for each of `m` trees. The prover enters a column `x` into a tree and
holds tags `M` on it, and the verifier gets the keys `M - x d`. A `Tree` holds this with the public form `e`. `F` is any
field, finite where a chance is stated, and that file takes `Fq`. Blocks lie in a vector space `V` over `F`, which is `F^k` there. Digits, tags and keys lie in
a vector space `K` over `F`: the check never multiplies two of them, so that file's field over `F_q` is one case. A claim on weights fixes all trees first, then
draws the weights, and lets values and
tags be chosen last.

*Paths (Lemma 4).* The adversary is a program with any draws, and only the host reads the key. The program asks for tests
and learns their verdicts until the first failure. It also names sets of keys, and each name is answered as a miss. A
call to an oracle that names one key, and that gets a fresh value, is such a move. `Told` shows that a name which learns
whether it hit has the same chance of a hit.

What a reader must accept as modelling:
* The functionality for tags is not run as a game. The claims read three of its rules as given: keys are `M - x d`, an
  honest prover's masks are uniform and apart from weights, blocks and named keys, and the tags between two honest ends
  are uniform. That the protocol realizes it (Theorem 2) is not in Lean, and neither are Theorems 1 and C.
* Weights are exactly uniform and apart from the trees and the reference. No coin and no hash is in the model.
* In (e) the tags on one block are uniform and apart from all else, in all trees. `Complete` shows that a test on
  equal views passes for all tags, so its verdict shows nothing. The step from there to a whole session is not in Lean.
* A use of Lemma 4 must show that nothing else reads the key, and must name its event as a set of keys. All other coins
  of the game, those of honest parties among them, are draws of the program. Programs are classical.
* A check is one move with one verdict. If the place of the first column that fails shows, each column is a move of its own,
  and the count stays. Verdicts come one at a time, and the first failure ends the tests of all provers. The host gives
  this, and it stands for the duties (K7) and (T6).
* Each bound on weights or tags is for one check, and each bound on paths is for one fresh key. Sums over checks, links,
  verifiers and sessions are the caller's, and so is the step from digits as residues to digits as numbers below 256.
  Corruption is static. -/
noncomputable section
namespace LastingTransfers
open Classical Common
open scoped ENNReal

/-- The chance of the event `E` under the distribution `p`. -/
def chance {α : Type} (p : PMF α) (E : α → Prop) : ℝ≥0∞ := p.toOuterMeasure {a | E a}
/-- A set that holds all digits, or at most one. -/
def Narrow {α : Type} (I : Set α) : Prop := I = Set.univ ∨ I.Subsingleton
/-- A key: one digit from each of `m` sets. -/
abbrev Key {m : ℕ} (D : Fin m → Type) : Type := (t : Fin m) → D t
/-- The share of a set among all keys. -/
def share {m : ℕ} {D : Fin m → Type} [∀ t, Fintype (D t)] [∀ t, Nonempty (D t)] (E : Set (Key D)) : ℝ≥0∞ :=
  chance (unif (Key D)) (· ∈ E)

/-! ## The check, tree by tree -/

/-- One tree of a pair, on the blocks `B` and `s` mask blocks. -/
structure Tree (F K V B : Type) [Field F] [AddCommGroup V] [Module F V] (s : ℕ) where
  /-- the public form -/
  e : V →ₗ[F] F
  /-- the column: what the prover entered, masks included -/
  x : B ⊕ Fin s → F
  /-- the prover's tags -/
  M : B ⊕ Fin s → K

section Check
variable {F K V W B : Type} [Field F] [AddCommGroup K] [Module F K] [AddCommGroup V] [Module F V] [AddCommGroup W]
  [Module F W] [Fintype B] {m s : ℕ}

/-- Combination `r` of blocks and mask blocks, or of a column, tags or keys: mask `r` plus the blocks under the weights. -/
def comb (ω : Fin s → B → F) (v : B ⊕ Fin s → W) (r : Fin s) : W := v (.inr r) + ∑ b, ω r b • v (.inl b)

namespace Tree
variable (T : Tree F K V B s) (ω : Fin s → B → F) (y : Fin s → V) (τ : Fin s → K)
/-- The verifier's keys under the digit `d`. -/
def key (d : K) (p : B ⊕ Fin s) : K := T.M p - T.x p • d
/-- The verifier's test of this tree, on its weights, keys and digit and on the shown values and tags. -/
def Passes (d : K) : Prop := ∀ r, τ r = comb ω (T.key d) r + T.e (y r) • d
/-- The column fits the shown values. -/
def Fits : Prop := ∀ r, comb ω T.x r = T.e (y r)
/-- The column encodes the blocks and mask blocks `v`. -/
def Encodes (v : B ⊕ Fin s → V) : Prop := ∀ p, T.x p = T.e (v p)
/-- The gap `δ` between a shown value and the column. -/
def gap (r : Fin s) : F := T.e (y r) - comb ω T.x r
/-- The digit `β` of a column that does not fit, computed at some row with a gap. It reads the prover's view alone. -/
def digit : K :=
  if h : ∃ r, T.gap ω y r ≠ 0 then (T.gap ω y h.choose)⁻¹ • (τ h.choose - comb ω T.M h.choose) else 0
/-- The tag on `v` that the simulator names. It reads the prover's view and `v` alone. -/
def tagOn (v : B ⊕ Fin s → V) (p : B ⊕ Fin s) : K := T.M p + (T.e (v p) - T.x p) • T.digit ω y τ
/-- The tree with the tag `u` on block `b`. -/
def fresh (b : B) (u : K) : Tree F K V B s := { T with M := Function.update T.M (.inl b) u }
end Tree

/-- What (b) says at the weights `ω`, if the shown values are the combinations of `v`. The columns that fit are those that
encode `v`, and on a pass the named tags are true tags on `v` under the verifier's keys and digits. -/
def Binds (T : Fin m → Tree F K V B s) (ω : Fin s → B → F) (v : B ⊕ Fin s → V) : Prop :=
  (∀ t, (T t).Fits ω (comb ω v) ↔ (T t).Encodes v) ∧
  ∀ (τ : Fin m → Fin s → K) (d : Fin m → K), (∀ t, (T t).Passes ω (comb ω v) (τ t) (d t)) →
    ∀ t p, (T t).tagOn ω (comb ω v) (τ t) v p = (T t).key (d t) p + (T t).e (v p) • d t
/-- The weight of `v`, as a count: the lists of digits from the sets `S t` on the trees whose column encodes `v`. -/
def weight (S : Fin m → Finset K) (T : Fin m → Tree F K V B s) (v : B ⊕ Fin s → V) : ℕ :=
  ∏ t with (T t).Encodes v, (S t).card
end Check

/-- **(a) Each check is a test.** A column that fits passes for all digits or for none, and any other passes for `β` at most.
So on each set `S` of digits a tree passes on a narrow set, as `Move.check` below asks. Tree, weights, values and tags fix it. -/
def IsTest : Prop :=
  ∀ (F K V B : Type) [Field F] [AddCommGroup K] [Module F K] [AddCommGroup V] [Module F V] [Fintype B] (s : ℕ)
    (T : Tree F K V B s) (ω : Fin s → B → F) (y : Fin s → V) (τ : Fin s → K),
    (T.Fits ω y → (∀ d, T.Passes ω y τ d) ∨ ∀ d, ¬ T.Passes ω y τ d) ∧
    (¬ T.Fits ω y → ∀ d, T.Passes ω y τ d → d = T.digit ω y τ) ∧
    ∀ S : Set K, Narrow {d : S | T.Passes ω y τ d}

/-- **(b) Against a reference** `v` that stands before the weights, the check binds but for `m q^-s`. -/
def Reference : Prop :=
  ∀ (F K V B : Type) [Field F] [Fintype F] [AddCommGroup K] [Module F K] [AddCommGroup V] [Module F V] [Fintype B] (m s : ℕ)
    (T : Fin m → Tree F K V B s) (v : B ⊕ Fin s → V),
    chance (unif (Fin s → B → F)) (fun ω => ¬ Binds T ω v) ≤ m / (Fintype.card F : ℝ≥0∞) ^ s

/-- **(c) With no reference,** for the identity and `n` verifiers on one list of weights and values. But for
`C(mn, 2) q^-s`, each list of values `y`, which the prover picks after the weights, has a vector `v` with these combinations
that binds at each verifier. It is any column that fits, so it moves with `y`, and it is not determined if no column fits. A
verifier with no column that fits passes for one key at most, under all weights. -/
def NoReference : Prop :=
  ∀ (F K B : Type) [Field F] [Fintype F] [AddCommGroup K] [Module F K] [Fintype B] (n m s : ℕ)
    (T : Fin n → Fin m → Tree F K F B s), (∀ h t, (T h t).e = .id) →
    chance (unif (Fin s → B → F)) (fun ω => ¬ ∀ y, ∃ v, comb ω v = y ∧ ∀ h, Binds (T h) ω v) ≤
      (m * n).choose 2 / (Fintype.card F : ℝ≥0∞) ^ s ∧
    ∀ h ω y (τ : Fin m → Fin s → K), (∀ t, ¬ (T h t).Fits ω y) →
      {d : Fin m → K | ∀ t, (T h t).Passes ω y (τ t) (d t)}.Subsingleton

/-- **(d) An honest prover** with blocks `x` and uniform masks `μ`, on one list of weights toward `n` corrupt verifiers that
named the keys `k` and digits `d`. Its tags are `k + e(v) d`. Values and tags have the distribution on the right, which draws
uniform values and reads no block. -/
def HonestProver : Prop :=
  ∀ (F K V B : Type) [Field F] [AddCommGroup K] [Module F K] [AddCommGroup V] [Module F V] [Fintype V] [Fintype B] (n m s : ℕ)
    (e : Fin n → Fin m → V →ₗ[F] F) (k : Fin n → Fin m → B ⊕ Fin s → K) (d : Fin n → Fin m → K) (x : B → V)
    (ω : Fin s → B → F),
    (unif (Fin s → V)).map (fun μ => (comb ω (Sum.elim x μ),
      fun h t => comb ω fun p => k h t p + e h t (Sum.elim x μ p) • d h t)) =
    (unif (Fin s → V)).map fun y => (y, fun h t r => comb ω (k h t) r + e h t (y r) • d h t)

/-- On equal views the test of an honest prover's tree passes, for all tags and digits. -/
def Complete : Prop :=
  ∀ (F K V B : Type) [Field F] [AddCommGroup K] [Module F K] [AddCommGroup V] [Module F V] [Fintype B] (s : ℕ)
    (T : Tree F K V B s) (v : B ⊕ Fin s → V) (ω : Fin s → B → F) (d : K),
    T.Encodes v → T.Passes ω (comb ω v) (comb ω T.M) d

/-- **(e) Two honest ends on split views.** The prover forms its tags under `ω`, and the verifier tests on `ω'` and `y'`. If
the weights differ on a block `b` whose tags `u` are uniform, all trees pass with chance at most `|K|^-m`. On the same
weights all pass exactly if each digit is zero whose form sees the change of the values. -/
def SplitViews : Prop :=
  ∀ (F K V B : Type) [Field F] [AddCommGroup K] [Module F K] [Fintype K] [AddCommGroup V] [Module F V] [Fintype B] (m s : ℕ)
    (T : Fin m → Tree F K V B s) (v : B ⊕ Fin s → V) (ω : Fin s → B → F) (y' : Fin s → V) (d : Fin m → K),
    (∀ t, (T t).Encodes v) →
    (∀ ω' r b, ω r b ≠ ω' r b → chance (unif (Fin m → K)) (fun u => ∀ t,
      ((T t).fresh b (u t)).Passes ω' y' (comb ω ((T t).fresh b (u t)).M) (d t)) ≤ 1 / (Fintype.card K : ℝ≥0∞) ^ m) ∧
    ((∀ t, (T t).Passes ω y' (comb ω (T t).M) (d t)) ↔ ∀ t, (∃ r, (T t).e (y' r - comb ω v r) ≠ 0) → d t = 0)

/-- **One early value.** Let `v₀` have most weight at one verifier. If another vector `v` binds,
the keys that pass have a share of at most the square root of one guess. `Witness.roots` gives its figures at six and at nine coordinates. This
binds one verifier alone: another one may pass for all keys on another vector, so a caller waits for all of them. -/
def Heaviest : Prop :=
  ∀ (F K B : Type) [Field F] [AddCommGroup K] [Module F K] [Fintype B] (m s : ℕ) (T : Fin m → Tree F K F B s)
    (S : Fin m → Finset K) [∀ t, Nonempty (S t)] (v₀ v : B ⊕ Fin s → F) (ω : Fin s → B → F) (τ : Fin m → Fin s → K),
    (∀ t, (T t).e = .id) → (∀ z, weight S T z ≤ weight S T v₀) → v ≠ v₀ → Binds T ω v →
    share {d : Key fun t => S t | ∀ t, (T t).Passes ω (comb ω v) (τ t) (d t)} ^ 2 ≤ 1 / ∏ t, ((S t).card : ℝ≥0∞)

/-! ## Paths -/

/-- The moves against a key. -/
inductive Move {m : ℕ} (D : Fin m → Type) : Type
  /-- a test that restricts one digit to any set -/
  | digit (t : Fin m) (I : Set (D t))
  /-- a test as in Lemma 3 (a), with one narrow set for each digit -/
  | check (I : (t : Fin m) → Set (D t)) (narrow : ∀ t, Narrow (I t))
  /-- names a set of keys -/
  | name (E : Set (Key D))

/-- What a run leaves: the verdicts in their order, all named keys, and those named before any failure. -/
structure Log {m : ℕ} (D : Fin m → Type) where
  verdicts : List Bool := []
  named : Set (Key D) := ∅
  early : Set (Key D) := ∅

section Paths
variable {m : ℕ} {D : Fin m → Type}
/-- Marks the tests on one digit. -/
def Move.isDigit : Move D → Bool | .digit .. => true | _ => false
/-- Gives the verdict `b` if no test has failed. After a failure it says no, and reads nothing. -/
def Log.test (s : Log D) (b : Prop) : Bool × Log D :=
  if false ∈ s.verdicts then (false, s) else (decide b, { s with verdicts := s.verdicts ++ [decide b] })
/-- The host that holds the key `d`. -/
def host (d : Key D) : Move D → Log D → PMF (Bool × Log D)
  | .digit t I, s => pure (s.test (d t ∈ I))
  | .check I _, s => pure (s.test (∀ t, d t ∈ I t))
  | .name E, s => pure (false, { s with named := s.named ∪ E, early := if false ∈ s.verdicts then s.early else s.early ∪ E })
/-- The same host, but a name learns whether it hit. -/
def tells (d : Key D) : Move D → Log D → PMF (Bool × Log D)
  | .name E, s => (host d (.name E) s).map fun r => (decide (d ∈ E), r.2)
  | x, s => host d x s
/-- An adversary. -/
abbrev Adversary (D : Fin m → Type) := Prog (Move D) (fun _ => Bool) Unit
/-- The log of a run under the key `d`. -/
def run (A : Adversary D) (d : Key D) : PMF (Log D) := (lawWith (host d) A {}).map Prod.snd
/-- A uniform key, and the log of a run under it. -/
def game [∀ t, Fintype (D t)] [∀ t, Nonempty (D t)] (A : Adversary D) : PMF (Key D × Log D) :=
  (unif (Key D)).bind fun d => (run A d).map (d, ·)
end Paths

/-- **A check is a move.** For digits from any sets `S t`, the sets on which the trees pass are narrow, and under each key the
verdict of the move on these sets is the verdict of the whole check. -/
def IsMove : Prop :=
  ∀ (F K V B : Type) [Field F] [AddCommGroup K] [Module F K] [AddCommGroup V] [Module F V] [Fintype B] (m s : ℕ)
    (T : Fin m → Tree F K V B s) (ω : Fin s → B → F) (y : Fin s → V) (τ : Fin m → Fin s → K) (S : Fin m → Set K),
    ∃ narrow, ∀ (d : Key fun t => S t) l, host d (.check (fun t => {a | (T t).Passes ω y (τ t) a}) narrow) l =
      pure (l.test (∀ t, (T t).Passes ω y (τ t) (d t)))

/-- **Lemma 4, the count.** Fix all other coins (the program draws nothing), and let `n` bound the single-digit tests in all,
over all digits and provers. For one list toward `T - 1` provers proofs/lasting-transfers.md takes `n = (T - 1) m`. Checks are not counted. Then
all keys together give at most `n + m + 1` logs. The verdicts fix the log, so a path names its sets. -/
def Paths : Prop :=
  ∀ (m n : ℕ) (D : Fin m → Type) (A : Adversary D), A.Calls Move.isDigit n → NoDraw A →
    {s | ∃ d, s ∈ (run A d).support}.encard ≤ n + m + 1 ∧ Set.InjOn Log.verdicts {s | ∃ d, s ∈ (run A d).support}

/-- **Lemma 4, an event.** If each run names a share of at most `ε`, the key lies there with chance at most `(n + m + 1) ε`. -/
def Named : Prop :=
  ∀ (m n : ℕ) (D : Fin m → Type) [∀ t, Fintype (D t)] [∀ t, Nonempty (D t)] (A : Adversary D) (ε : ℝ≥0∞),
    A.Calls Move.isDigit n → (∀ d, ∀ s ∈ (run A d).support, share s.named ≤ ε) →
    chance (game A) (fun r => r.1 ∈ r.2.named) ≤ (n + m + 1) * ε

/-- **Lemma 4, before any failure.** If each run names a share of at most `ε` before its first failure, the key lies there with
chance at most `ε`, for any number of tests. -/
def Early : Prop :=
  ∀ (m : ℕ) (D : Fin m → Type) [∀ t, Fintype (D t)] [∀ t, Nonempty (D t)] (A : Adversary D) (ε : ℝ≥0∞),
    (∀ d, ∀ s ∈ (run A d).support, share s.early ≤ ε) → chance (game A) (fun r => r.1 ∈ r.2.early) ≤ ε

/-- **Names that tell a hit** gain nothing: under each key the chance of a hit, and of a hit before any failure, stays. So
`Named` and `Early` carry over, with their premises read on the runs in which each name is answered as a miss. The count of
`Paths` does not. -/
def Told : Prop :=
  ∀ (m : ℕ) (D : Fin m → Type) (A : Adversary D) (d : Key D),
    chance (lawWith (tells d) A {}) (fun r => d ∈ r.2.named) = chance (run A d) (fun s => d ∈ s.named) ∧
    chance (lawWith (tells d) A {}) (fun r => d ∈ r.2.early) = chance (run A d) (fun s => d ∈ s.early)

/-- **One early value, as a chance** for one key. Let each run name, before its first failure, only keys that pass one check in
which another vector binds than one of most weight. The key lies there with at most the square root of one guess. -/
def HeaviestOnce : Prop :=
  ∀ (F K B : Type) [Field F] [AddCommGroup K] [Module F K] [Fintype B] (m s : ℕ) (S : Fin m → Finset K)
    [∀ t, Nonempty (S t)] (A : Adversary fun t => S t),
    (∀ d, ∀ l ∈ (run A d).support, l.early = ∅ ∨ ∃ (T : Fin m → Tree F K F B s) (v₀ v : B ⊕ Fin s → F) (ω : Fin s → B → F)
      (τ : Fin m → Fin s → K), (∀ t, (T t).e = .id) ∧ (∀ z, weight S T z ≤ weight S T v₀) ∧ v ≠ v₀ ∧ Binds T ω v ∧
        l.early ⊆ {k | ∀ t, (T t).Passes ω (comb ω v) (τ t) (k t)}) →
    chance (game A) (fun r => r.1 ∈ r.2.early) ^ 2 ≤ 1 / ∏ t, ((S t).card : ℝ≥0∞)

/-! ## Numbers -/

/-- **The key of one link:** 32 bytes and 32 tests on trees in all. `Q` named keys in a run hit with chance at most `65 Q 2^-256`. -/
def LinkKey : Prop :=
  ∀ (A : Adversary fun _ : Fin 32 => Fin 256) (Q : ℕ), A.Calls Move.isDigit 32 →
    (∀ d, ∀ s ∈ (run A d).support, s.named.encard ≤ Q) → chance (game A) (fun r => r.1 ∈ r.2.named) ≤ 65 * Q / 2 ^ 256

/-- **Sums under public `g t`** turn tags on one vector `x` into `M = K + Δ x`, for `Δ = ∑ g t d t`. This holds for the tags
of a prover with `x` in all trees, and for the named tags of any prover after a pass in which `x` binds. -/
def Sums : Prop :=
  ∀ (F E B : Type) [Field F] [AddCommGroup E] [Module F E] [Fintype B] (m s : ℕ) (T : Fin m → Tree F F F B s)
    (x : B ⊕ Fin s → F) (g : Fin m → E) (d : Fin m → F),
    ((∀ t, (T t).x = x) → ∀ p, ∑ t, (T t).M p • g t = ∑ t, (T t).key (d t) p • g t + x p • ∑ t, d t • g t) ∧
    ∀ ω (τ : Fin m → Fin s → F), (∀ t, (T t).e = .id) → Binds T ω x → (∀ t, (T t).Passes ω (comb ω x) (τ t) (d t)) →
      ∀ p, ∑ t, (T t).tagOn ω (comb ω x) (τ t) x p • g t = ∑ t, (T t).key (d t) p • g t + x p • ∑ t, d t • g t

/-- Three digits for each of `c` coordinates, of 256, 256 and 127 values. -/
abbrev Digit (c : ℕ) (t : Fin (c * 3)) : Type := Fin ((if t.modNat = 2 then 126 else 255) + 1)
/-- The key `Δ`, where digit `j` of coordinate `i` has the weight `256^j b i`. -/
def joined {E : Type} [AddCommGroup E] [Module Fq E] {c : ℕ} (b : Fin c → E) (d : Key (Digit c)) : E :=
  ∑ t, ((d t).val : Fq) • ((256 : Fq) ^ t.modNat.val • b t.divNat)

/-- One key among all lists of digits. -/
def blind (c : ℕ) : ℝ≥0∞ := 1 / (256 * 256 * 127) ^ c

/-- **A blind guess of `Δ`,** with no test before it. For independent `b i`, such as a basis of an extension field, the map to `Δ`
is one to one. A guess holds with chance at most `2^-137.9` for six coordinates and `2^-206.8` for nine. -/
def Guess : Prop :=
  (∀ (E : Type) [AddCommGroup E] [Module Fq E] (c : ℕ) (b : Fin c → E), LinearIndependent Fq b →
    Function.Injective (joined b) ∧ ∀ v, share {d | joined b d = v} ≤ blind c) ∧
  blind 6 ≤ 2 ^ (-137.9 : ℝ) ∧ blind 9 ≤ 2 ^ (-206.8 : ℝ)

/-- **One guess of `Δ` after tests.** Before any failure it holds as a blind guess does. After a failure the count of paths comes
in, with `m = 3c`. -/
def GuessAfterTests : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module Fq E] (c : ℕ) (b : Fin c → E) (A : Adversary (Digit c)), LinearIndependent Fq b →
    ((∀ d, ∀ s ∈ (run A d).support, ∃ v, s.early ⊆ {k | joined b k = v}) →
      chance (game A) (fun r => r.1 ∈ r.2.early) ≤ blind c) ∧
    ∀ n : ℕ, A.Calls Move.isDigit n → (∀ d, ∀ s ∈ (run A d).support, ∃ v, s.named ⊆ {k | joined b k = v}) →
      chance (game A) (fun r => r.1 ∈ r.2.named) ≤ (n + 3 * c + 1) * blind c

end LastingTransfers
