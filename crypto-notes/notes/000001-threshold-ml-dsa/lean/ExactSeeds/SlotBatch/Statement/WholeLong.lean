import ExactSeeds.SlotBatch.Statement.WholeClaims
import SeedEngine.Keyed.Statement.Counter
/-! # The whole protocol on slots: long streams and long covers

These are the claims of `Joined.Statement.WholeLong` on slots. The function `F` gives long streams: a function `F₀` gives one key for each part of
a label, and a generator expands it. The term `setTerms` then splits into terms for `F₀` and one term of a generator for each long part.

**What differs from `Joined`.** Covers may be long too, with a generator of their own. The file proofs/seed-engine-packed.md takes covers from `F` and not from a cipher, and
this is the case with no long part of a cover. In key generation and batches a label of covers holds an element for each bundle of all rounds.

**Departures from proofs/exact-on-slots.md.** The counts hold each start of a batch and each step by each party, where proofs/seed-engine.md counts batches that
are joined. They hold each long part at the full length of its type, all attempts that a batch may have, and each key of the
family that misses `C`, where proofs/exact-on-slots.md counts `M - κ` keys. The figure is for covers from `F`, and it is no instance of the estimate of that file.
Its lengths are premises, which `ThreeParts` of `Statement.LongMet` meets
among 25 holders with `f` = 8 for batches of 36 attempts. By hand, if all parts of a seed come from the cipher, they hold no batch above 26 attempts on the code of specs/yedoma.md for `f` = 12. At the set-up shown the term for long covers passes 1 from `2⁶⁵` reads under one key.
The terms for the cipher number `111 · 2⁶⁶` at the sizes of the figure, and each is one run of the forger.
The term under pair keys is not split, no form for a moved deployment is stated, and the game has no cap on started names. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common
open SlotRuns (Engine)
open SeedEngine.Keyed (Parts Counter Distinct expanded expanding toLabel prf prg prp)
open SeedEngine.Setup.Setting (Serves Wire wiredSimulator setSolver setTerms hiddenSets)
open scoped BigOperators

namespace Suite
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Y : S.Keyring) {P : SeedEngine.Setup.Setting}
/-- The labels of seeds in key generation and in batches. -/
def Keyring.OfBatch (z : P.Dg × Y.keying.Label) : Prop :=
  Y.keying.Seeded z.2 ∨ ∃ U kid rid V, z.2 = .inr (.inl U, ⟨kid, .inl (.seed rid V)⟩)
/-- The labels of seeds in runs. -/
def Keyring.OfRun (z : P.Dg × Y.keying.Label) : Prop := ∃ U kid x V, z.2 = .inr (.inl U, ⟨kid, .inr (.seed x V)⟩)
/-- The labels of covers in key generation, batches and runs. -/
def Keyring.OfCover (z : P.Dg × Y.keying.Label) : Prop := (∃ r g B, z.2 = .inl (.cover r g B)) ∨
  ∃ V kid, (∃ r g B, z.2 = .inr (.inr (.inr V), ⟨kid, .inl (.cover r g B)⟩)) ∨ ∃ r g B, z.2 = .inr (.inr (.inr V), ⟨kid, .inr (.cover r g B)⟩)
/-- The hidden keys for covers, and a bound on the reads under one of them: one for each step of key generation or of a batch, and two for
each act of a run. -/
def coverKeys (S : Suite Γ G) : Finset S.E.KeyName := {a ∈ hiddenSets {S.E.plus} | a.isRight}
def coverReads (m : SeedEngine.Setting.Counts) (n : Counts) : ℕ :=
  m.steps + m.tests + (n.batch.steps + n.batch.tests + 2 * (n.steps + n.approvals))
variable {W : P.Wiring} in
/-- The forger asks for at most `s₀` starts of key generation and `s₁` starts of batches, and a batch has at most `size` attempts. -/
structure Attacker.Starts (B : S.Attacker W) (s₀ s₁ size : ℕ) : Prop where
  keys : B.Calls (Acts.mark fun | .inr (.start ..) => true | _ => false) s₀
  batches : B.Calls (Acts.mark (onKeys fun | .inr (.start ..) => true | _ => false)) s₁
  size : ∀ A x y, (S.J A).order x = some y → y.r.attempts.length ≤ size
variable (P) in
/-- Base labels, with at most `c` for each label of a seed or of covers. `F₀` gives a value at each of them, `first` expands it at the long parts of
batches, `second` at those of runs, and `third` at those of covers. Elsewhere they take uniform values to uniform values, as the identity does. -/
structure Keyring.Long (c : ℕ) where
  π : Parts (P.Dg × Y.keying.Label) fun z => Y.keying.Ans z.2
  (Y₀ Y₁ Y₂ : π.B → Type)
  [fin₀ : ∀ b, Fintype (Y₀ b)] [some₀ : ∀ b, Nonempty (Y₀ b)] [fin₁ : ∀ b, Fintype (Y₁ b)] [some₁ : ∀ b, Nonempty (Y₁ b)]
  [fin₂ : ∀ b, Fintype (Y₂ b)] [some₂ : ∀ b, Nonempty (Y₂ b)]
  F₀ : Y.keying.Key → (b : π.B) → Y₀ b
  first : (b : π.B) → Y₀ b → Y₁ b
  second : (b : π.B) → Y₁ b → Y₂ b
  third : (b : π.B) → Y₂ b → π.Z b
  (batch run cover : π.B → Prop)
  parts : ∀ z i, (batch (π.part z i) → Y.OfBatch z) ∧ (run (π.part z i) → Y.OfRun z) ∧ (cover (π.part z i) → Y.OfCover z)
  count : ∀ z, Y.OfBatch z ∨ Y.OfRun z ∨ Y.OfCover z → π.count z ≤ c
  plain : ∀ b, (¬ batch b → expanded first b = unif _) ∧ (¬ run b → expanded second b = unif _) ∧
    (¬ cover b → expanded third b = unif _)
attribute [instance] Keyring.Long.fin₀ Keyring.Long.some₀ Keyring.Long.fin₁ Keyring.Long.some₁ Keyring.Long.fin₂ Keyring.Long.some₂
namespace Keyring.Long
variable {Y} {c : ℕ} (L : Y.Long P c)
/-- The function of the protocol. -/
def F : P.Dg → Y.keying.Fn := fun x k l => L.π.joined (fun k b => L.third b (L.second b (L.first b (L.F₀ k b)))) k (x, l)
variable (T : Serves S.E Y.keying P) (W : P.Wiring) (A : SeedEngine.Setup.Setting.Joint Y.keying P (Wire W) Wire.Ans Prop)
/-- The solver for the key `a` on base labels, the same below the generator of covers, and below that of runs. -/
def outer (a : S.E.KeyName) := (setSolver T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} a A).via L.π.asking
def middle (a : S.E.KeyName) := (L.outer T W A a).via (expanding L.third)
def inner (a : S.E.KeyName) := (L.middle T W A a).via (expanding L.second)
/-- One term for `F₀` under the seed of `C⁺` and under each hidden key for covers. -/
def terms : ℝ := ∑ a ∈ hiddenSets {S.E.plus}, prf S.E.oracle L.F₀ ((L.inner T W A a).via (expanding L.first))
end Keyring.Long
end Suite
open Suite

/-- **The long labels are counted.** A solver asks for at most one new label of a seed for each start of key generation or of a batch,
and for at most `size` new labels of runs for each start of a batch. -/
def LongLabels : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) (C : Finset G.H)
    (cap s₀ s₁ size : ℕ) (strong : Bool) (B : S.Attacker W), B.Starts s₀ s₁ size → ∀ a,
  let D := setSolver T S.X F Wire.opens (wiredSimulator W) {S.E.plus} a (whole Y W H C cap strong B)
  Distinct Y.OfBatch (s₀ + s₁) D ∅ ∧ Distinct Y.OfRun (size * s₁) D ∅
/-- **The reads of covers by all parties are counted.** A solver for a hidden key for covers asks its challenge at most `coverReads` times. -/
def CoverLabels : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) (C : Finset G.H)
    (cap pairs : ℕ) (strong : Bool) (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (n : Counts), B.Keeps m n pairs →
  ∀ a ∈ coverKeys S, (setSolver T S.X F Wire.opens (wiredSimulator W) {S.E.plus} a (whole Y W H C cap strong B)).Calls Sum.isRight
    (coverReads m n)
/-- **Long streams in the whole game.** The term for `F` is the terms for `F₀`, and one term of a generator for each long part. -/
def WholeLong : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (W : P.Wiring) (C : Finset G.H) (cap s₀ s₁ size c pairs : ℕ)
    (strong : Bool) (B : S.Attacker W) (L : Y.Long P c) (k : SeedEngine.Setting.Counts) (n : Counts), B.Starts s₀ s₁ size →
    B.Keeps k n pairs →
  let A := whole Y W H C cap strong B
  setTerms T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} A = L.terms T W A +
    ∑ m ∈ range (c * (s₀ + s₁)), prg L.first S.E.oracle (toLabel L.first L.batch m (L.inner T W A (.inl S.E.plus))) +
    ∑ m ∈ range (c * (size * s₁)), prg L.second S.E.oracle (toLabel L.second L.run m (L.middle T W A (.inl S.E.plus))) +
    ∑ a ∈ coverKeys S, ∑ m ∈ range (c * coverReads k n), prg L.third S.E.oracle (toLabel L.third L.cover m (L.outer T W A a))
/-- **A cipher in counter mode as all three generators,** with at most `b₁` blocks at a long part of a batch, `b₂` at one of a run and `b₃` at one of
covers. Each term of a generator is a term for the cipher, up to the square of the blocks over twice the number of values of a block. For
blocks of 128 bits, three parts, `2⁶⁶` starts, 36 attempts in a batch, 3,495,254 and `2¹³` blocks, and no block for covers, these squares sum to less
than `4 · 10⁻⁶`. -/
def WholeCipher : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (W : P.Wiring) (C : Finset G.H) (cap s₀ s₁ size c pairs : ℕ)
    (strong : Bool) (B : S.Attacker W) (L : Y.Long P c) (k : SeedEngine.Setting.Counts) (n : Counts), B.Starts s₀ s₁ size →
    B.Keeps k n pairs →
    ∀ (Blk κ : Type) [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ] (enc : κ → Equiv.Perm Blk)
    (C₁ : Counter {l // L.batch l} (fun l => L.Y₁ l) Blk) (C₂ : Counter {l // L.run l} (fun l => L.Y₂ l) Blk)
    (C₃ : Counter {l // L.cover l} (fun l => L.π.Z l) Blk) (b₁ b₂ b₃ : ℕ), (∀ l, C₁.len l ≤ b₁) → (∀ l, C₂.len l ≤ b₂) →
    (∀ l, C₃.len l ≤ b₃) → (∀ l : {l // L.batch l}, expanded L.first l = (unif κ).map (C₁.gen enc l)) →
    (∀ l : {l // L.run l}, expanded L.second l = (unif κ).map (C₂.gen enc l)) →
    (∀ l : {l // L.cover l}, expanded L.third l = (unif κ).map (C₃.gen enc l)) →
  let A := whole Y W H C cap strong B
  let gap := |setTerms T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} A - (L.terms T W A +
    ∑ m ∈ range (c * (s₀ + s₁)), prp S.E.oracle enc ((toLabel L.first L.batch m (L.inner T W A (.inl S.E.plus))).via C₁.atLong) +
    ∑ m ∈ range (c * (size * s₁)), prp S.E.oracle enc ((toLabel L.second L.run m (L.middle T W A (.inl S.E.plus))).via C₂.atLong) +
    ∑ a ∈ coverKeys S, ∑ m ∈ range (c * coverReads k n),
      prp S.E.oracle enc ((toLabel L.third L.cover m (L.outer T W A a)).via C₃.atLong))|
  gap ≤ c * (s₀ + s₁) * (b₁ * (b₁ - 1) / 2 / Fintype.card Blk) + c * (size * s₁) * (b₂ * (b₂ - 1) / 2 / Fintype.card Blk) +
    #(coverKeys S) * (c * coverReads k n * (b₃ * (b₃ - 1) / 2 / Fintype.card Blk)) ∧
  (Fintype.card Blk = 2 ^ 128 → c ≤ 3 → s₀ + s₁ ≤ 2 ^ 66 → size ≤ 36 → b₁ ≤ 3495254 → b₂ ≤ 2 ^ 13 → b₃ = 0 → gap < 4 / 10 ^ 6)
end ExactSeeds.SlotBatch.Joined
