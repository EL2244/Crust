import ExactSeeds.SlotSpecified.Statement.Claims
import ExactSeeds.Joined.Statement.LongForm
/-! # The whole protocol on slots, on the engine as specified: long streams, counted by use

`Long` counts each label of a seed at the length of the longest stream. Here batches, with key generation among them, and runs have counts of parts
and lengths of their own. The count holds each ask to start by each party, all attempts that a batch may have, and each long part at the full length of
its type. So the price is an upper bound, and no instance of the estimate for AES in `proofs/exact-on-slots.md`. The lengths are premises, which `Statement.Met` meets at
one cut. The terms for `F₀` and for the cipher carry no figure, and the term under pair keys is not split. Covers have no long part. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open ExactSeeds.Joined (Cut)
open SeedEngine.Keyed (Parts Counter expanded expanding toLabel prf prp)
open SeedEngine.Specified (setSolver)
open SeedEngine.Setup.Setting (Serves hiddenSets)
open scoped BigOperators

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Z : Paging S) (P : SeedEngine.Setup.Setting)
variable {Z P} in
/-- The label is one of a run. -/
def InRun (z : P.Dg × Z.top.short.Label) : Prop := ∃ a kid y, z.2 = .inr (a, ⟨kid, .inr y⟩)
/-- A label has parts, and `F₀` answers each part. The map `first` is counter mode at the long parts of batches, and `second` at those of runs, within
the cut. Only labels of seeds have long parts. At other parts both maps take uniform values to uniform values, as the identity does. -/
structure Uses where
  π : Parts (P.Dg × Z.top.short.Label) fun z => Z.top.short.Ans z.2
  (Y₀ Y₁ : π.B → Type)
  [fin₀ : ∀ b, Fintype (Y₀ b)] [some₀ : ∀ b, Nonempty (Y₀ b)] [fin₁ : ∀ b, Fintype (Y₁ b)] [some₁ : ∀ b, Nonempty (Y₁ b)]
  F₀ : Z.top.short.Key → (b : π.B) → Y₀ b
  first : (b : π.B) → Y₀ b → Y₁ b
  second : (b : π.B) → Y₁ b → π.Z b
  (batch run : π.B → Prop)
  (Blk κ : Type)
  [blk : Fintype Blk] [blk' : Nonempty Blk] [key : Fintype κ] [key' : Nonempty κ]
  enc : κ → Equiv.Perm Blk
  C₁ : Counter {b // batch b} (fun b => Y₁ b) Blk
  C₂ : Counter {b // run b} (fun b => π.Z b) Blk
  cut : Cut
  batches : ∀ z i, batch (π.part z i) → Z.top.OfSeed z.2 ∧ ¬ InRun z ∧ π.count z ≤ cut.c₁
  runs : ∀ z i, run (π.part z i) → Z.top.OfSeed z.2 ∧ InRun z ∧ π.count z ≤ cut.c₂
  blocks : (∀ b, C₁.len b ≤ cut.b₁) ∧ ∀ b, C₂.len b ≤ cut.b₂
  plain : ∀ b, (¬ batch b → expanded first b = unif _) ∧ (¬ run b → expanded second b = unif _)
  cipher : (∀ b : {b // batch b}, expanded first b = (unif κ).map (C₁.gen enc b)) ∧
    ∀ b : {b // run b}, expanded second b = (unif κ).map (C₂.gen enc b)
attribute [instance] Uses.fin₀ Uses.some₀ Uses.fin₁ Uses.some₁ Uses.blk Uses.blk' Uses.key Uses.key'

namespace Uses
variable {Z P} (L : Uses Z P)
/-- The function on labels. -/
def fn : P.Dg → Z.top.short.Fn := fun x k l => L.π.joined (fun k b => L.second b (L.first b (L.F₀ k b))) k (x, l)
variable {B : Type} {RB : B → Type} (T : Serves S.E Z.top.short P) (opens : B → Option (P.Id × P.H × P.Terms)) (V : P.Simulator B RB)
  (A : SeedEngine.Specified.Joint Z.top P B RB Prop)
/-- The solver for the key `a` on parts, and the same below the generator of runs. -/
def outer (a : S.E.KeyName) := (setSolver T S.X (filling Z.fill₀) L.fn opens V {S.E.plus} a A).via L.π.asking
def inner (a : S.E.KeyName) := (L.outer T opens V A a).via (expanding L.second)
/-- One term for `F₀` under each hidden seed and key for covers, and the terms for the cipher, for `n₁` labels of batches and `n₂` labels of runs. -/
def terms (n₁ n₂ : ℕ) : ℝ :=
  ∑ a ∈ hiddenSets {S.E.plus}, prf Z.Y₀.oracle L.F₀ ((L.inner T opens V A a).via (expanding L.first)) +
    ∑ m ∈ range (L.cut.c₁ * n₁), prp Z.Y₀.oracle L.enc ((toLabel L.first L.batch m (L.inner T opens V A (.inl S.E.plus))).via L.C₁.atLong) +
    ∑ m ∈ range (L.cut.c₂ * n₂), prp Z.Y₀.oracle L.enc ((toLabel L.second L.run m (L.outer T opens V A (.inl S.E.plus))).via L.C₂.atLong)
end Uses

/-- **Long streams from a cipher, by use.** Take the counts of `Long`. The terms for `F` under seeds differ from the terms for `F₀` and for the cipher by at
most the square of the blocks over twice the number of values of a block, for each part of each counted label. At `2⁶⁶` starts and blocks of 128 bits this
is at most the price of the cut. -/
def ByUse : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (P : SeedEngine.Setup.Setting)
    (T : Serves S.E Z.top.short P) (L : Uses Z P) (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms))
    (V : P.Simulator B RB) (C : Finset G.H) (cap s₀ s₁ size : ℕ) (strong : Bool) (A : Attacker Z P RB),
    A.Calls (fun | .start .. => true | _ => false) s₀ → A.Calls (Act.asks fun | .start .. => true | _ => false) s₁ →
    (∀ M x y, (S.J M).order x = some y → y.r.attempts.length ≤ size) →
  let gap := |seedTerms H C cap strong T L.fn opens V A - L.terms T opens V (whole H C cap strong A) (s₀ + s₁) (size * s₁)|
  gap ≤ L.cut.c₁ * (s₀ + s₁) * (L.cut.b₁ * (L.cut.b₁ - 1) / 2 / Fintype.card L.Blk) +
    L.cut.c₂ * (size * s₁) * (L.cut.b₂ * (L.cut.b₂ - 1) / 2 / Fintype.card L.Blk) ∧
  (Fintype.card L.Blk = 2 ^ 128 → s₀ + s₁ ≤ 2 ^ 66 → gap ≤ L.cut.price size)
end ExactSeeds.SlotBatch.Joined.Specified
