import ExactSeeds.Joined.Statement.WholeClaims
import SeedEngine.Keyed.Statement.Counter
/-! # The whole protocol: long streams

The term `setTerms` in `Suite.once` is for any function `F`. Here `F` gives long streams at the labels of seeds: a function `F₀` gives one key for
each part of such a label, and a generator expands it. The term then splits into terms for `F₀` and one term of the generator for each
long part that an honest party reads under the seed of `C⁺`. Batches, with key generation among them, and runs may have generators and
lengths of their own.

**Departures from `proofs/yedoma.md`.** The count holds each start of a batch by each party, where `proofs/seed-engine.md` counts batches that are joined.
It holds each long part at the full length of its type, and all attempts that a batch may have. So the figure is an upper bound, and
no instance of the estimate of `2⁻³⁶` to `2⁻³³` in `proofs/yedoma.md`. The lengths in the figure are premises, which `ThreeParts` of `Statement.LongMet` meets
among nine holders for batches of 32 attempts. Seeds grow with the code. By hand, if all parts of a seed come from the cipher, these lengths hold no batch
above 31, 27 and 18 attempts on the codes of `specs/yedoma.md` for `f` = 5, 6 and 7, above 16 for `f` = 8 and above 11 for `f` = 12. There the clause for any lengths applies. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common
open Shares (Engine)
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
variable {W : P.Wiring} in
/-- The forger asks for at most `s₀` starts of key generation and `s₁` starts of batches, and a batch has at most `size` attempts. -/
structure Attacker.Starts (B : S.Attacker W) (s₀ s₁ size : ℕ) : Prop where
  keys : B.Calls (Acts.mark fun | .inr (.start ..) => true | _ => false) s₀
  batches : B.Calls (Acts.mark (onKeys fun | .inr (.start ..) => true | _ => false)) s₁
  size : ∀ A x y, (S.J A).order x = some y → y.r.attempts.length ≤ size
variable (P) in
/-- Base labels, with at most `c` for each label of a seed. `F₀` gives a value at each of them, `first` expands it at the long parts of batches,
and `second` at those of runs. Elsewhere they take uniform values to uniform values, as the identity does. -/
structure Keyring.Long (c : ℕ) where
  π : Parts (P.Dg × Y.keying.Label) fun z => Y.keying.Ans z.2
  (Y₀ Y₁ : π.B → Type)
  [fin₀ : ∀ b, Fintype (Y₀ b)] [some₀ : ∀ b, Nonempty (Y₀ b)] [fin₁ : ∀ b, Fintype (Y₁ b)] [some₁ : ∀ b, Nonempty (Y₁ b)]
  F₀ : Y.keying.Key → (b : π.B) → Y₀ b
  first : (b : π.B) → Y₀ b → Y₁ b
  second : (b : π.B) → Y₁ b → π.Z b
  (batch run : π.B → Prop)
  parts : ∀ z i, (batch (π.part z i) → Y.OfBatch z) ∧ (run (π.part z i) → Y.OfRun z)
  count : ∀ z, Y.OfBatch z ∨ Y.OfRun z → π.count z ≤ c
  plain : ∀ b, (¬ batch b → expanded first b = unif _) ∧ (¬ run b → expanded second b = unif _)
attribute [instance] Keyring.Long.fin₀ Keyring.Long.some₀ Keyring.Long.fin₁ Keyring.Long.some₁
namespace Keyring.Long
variable {Y} {c : ℕ} (L : Y.Long P c)
/-- The function of the protocol. -/
def F : P.Dg → Y.keying.Fn := fun x k l => L.π.joined (fun k b => L.second b (L.first b (L.F₀ k b))) k (x, l)
variable (T : Serves S.E Y.keying P) (W : P.Wiring) (A : SeedEngine.Setup.Setting.Joint Y.keying P (Wire W) Wire.Ans Prop)
/-- The solver for the key `a` on base labels, and the same below the generator of runs. -/
def outer (a : S.E.KeyName) := (setSolver T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} a A).via L.π.asking
def inner (a : S.E.KeyName) := (L.outer T W A a).via (expanding L.second)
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
/-- **Long streams in the whole game.** The term for `F` is the terms for `F₀`, and one term of a generator for each long part. -/
def WholeLong : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (W : P.Wiring) (C : Finset G.H) (cap s₀ s₁ size c : ℕ)
    (strong : Bool) (B : S.Attacker W) (L : Y.Long P c), B.Starts s₀ s₁ size →
  let A := whole Y W H C cap strong B
  setTerms T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} A = L.terms T W A +
    ∑ m ∈ range (c * (s₀ + s₁)), prg L.first S.E.oracle (toLabel L.first L.batch m (L.inner T W A (.inl S.E.plus))) +
    ∑ m ∈ range (c * (size * s₁)), prg L.second S.E.oracle (toLabel L.second L.run m (L.outer T W A (.inl S.E.plus)))
/-- **A cipher in counter mode as both generators,** with at most `b₁` blocks at a long part of a batch and `b₂` at one of a run. Each term
of a generator is a term for the cipher, up to the square of the blocks over twice the number of values of a block. For blocks of
128 bits, three parts, `2⁶⁶` starts, 32 attempts in a batch, `3 · 2¹⁹` blocks in a batch and `2¹³` in a run, these squares sum to less than `2⁻²⁰`. -/
def WholeCipher : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (W : P.Wiring) (C : Finset G.H) (cap s₀ s₁ size c : ℕ)
    (strong : Bool) (B : S.Attacker W) (L : Y.Long P c), B.Starts s₀ s₁ size →
    ∀ (Blk κ : Type) [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ] (enc : κ → Equiv.Perm Blk)
    (C₁ : Counter {l // L.batch l} (fun l => L.Y₁ l) Blk) (C₂ : Counter {l // L.run l} (fun l => L.π.Z l) Blk) (b₁ b₂ : ℕ),
    (∀ l, C₁.len l ≤ b₁) → (∀ l, C₂.len l ≤ b₂) → (∀ l : {l // L.batch l}, expanded L.first l = (unif κ).map (C₁.gen enc l)) →
    (∀ l : {l // L.run l}, expanded L.second l = (unif κ).map (C₂.gen enc l)) →
  let A := whole Y W H C cap strong B
  let gap := |setTerms T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} A - (L.terms T W A +
    ∑ m ∈ range (c * (s₀ + s₁)), prp S.E.oracle enc ((toLabel L.first L.batch m (L.inner T W A (.inl S.E.plus))).via C₁.atLong) +
    ∑ m ∈ range (c * (size * s₁)), prp S.E.oracle enc ((toLabel L.second L.run m (L.outer T W A (.inl S.E.plus))).via C₂.atLong))|
  gap ≤ c * (s₀ + s₁) * (b₁ * (b₁ - 1) / 2 / Fintype.card Blk) + c * (size * s₁) * (b₂ * (b₂ - 1) / 2 / Fintype.card Blk) ∧
  (Fintype.card Blk = 2 ^ 128 → c ≤ 3 → s₀ + s₁ ≤ 2 ^ 66 → size ≤ 32 → b₁ ≤ 3 * 2 ^ 19 → b₂ ≤ 2 ^ 13 → gap < 1 / 2 ^ 20)
end ExactSeeds.Joined
