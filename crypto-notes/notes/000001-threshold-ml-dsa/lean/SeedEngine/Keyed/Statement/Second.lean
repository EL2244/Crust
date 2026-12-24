import SeedEngine.Keyed.Statement.Worlds

/-! # The engine on seeds: another set

The remark *Another set* of `proofs/seed-engine.md`. A proof for a signer may need an event under `C⁺` and another event under a second
set, such as a false tag at an honest member of `C⁺`. The engine with keys does not read the set of the proof. So both seeds become
uniform streams in one hop, and Theorem 1 applies under each set.

**Departure from the remark.** It bounds the second event in the middle game of the proof of Theorem 1 and pays `ε_run` once. Here each set
has its own ideal world, so `ε_run` and the price of reading are paid twice (`TwoSetsAtSize`). The PRF terms are paid once. A second
seed adds one term for whole streams, and with long streams also the terms of the generator for each start (`LongParts`). With `f`
corrupt holders the two sets are one.

**Not covered.** The claims move each event to an ideal world and do not bound it there. Events read the result of the environment
only, so an event on true values must be computed from results. No claim joins two sets to the set-up beyond `TwoSetsPartly`. -/
noncomputable section
namespace SeedEngine.Keyed
open Finset Function Classical Common Setting

/-- A set for the proof, with the premises of `Keyed.Realizes` that read it. -/
structure Choice {G : Setting} (X : G.Profile) where
  chosen : G.Chosen
  M : G.Program → G.Matching
  ok : @Setting.Ok G chosen
  rules : @Profile.Ok G chosen X M

namespace Choice
variable {G : Setting} {X : G.Profile} (c : Choice X)

/-- The ideal world for this set. -/
def world : Env G.Call (Call.Ans G) := @ideal G c.chosen X c.M

/-- The bound `ε_run` with the price of reading. -/
def cost (N : Counts) (k link m : ℕ) (δ : ℝ) (apart : ℕ) : ℝ := bound X N k link + @readCost G c.chosen N m δ apart
end Choice

/-- **A further set exists.** Among `2f + 1` holders or more there is a set of `f` holders that includes `C` and meets `C⁺` in `C` only. So each
honest holder lies outside one of the two. -/
def FurtherSet : Prop := ∀ (G : Setting) [G.Chosen], G.corrupt ⊆ G.plus.1 → 2 * G.f + 1 ≤ Fintype.card G.H →
  ∃ U : G.Sets, U.1 ∩ G.plus.1 = G.corrupt ∧ ∀ v ∉ G.corrupt, v ∉ G.plus.1 ∨ v ∉ U.1

/-- **A second choice.** Let each set that includes `C` be a choice. Then each choice has a second one such that each honest holder lies
outside one of the two sets, and both seeds together cost at most one term more. -/
def SecondChoice : Prop := ∀ (G : Setting) (X : G.Profile),
  2 * G.f + 1 ≤ Fintype.card G.H → (∀ U : G.Sets, G.corrupt ⊆ U.1 → ∃ c : Choice X, c.chosen.plus = U) →
  ∀ c : Choice X, ∃ c' : Choice X, (∀ v ∉ G.corrupt, v ∉ c.chosen.plus.1 ∨ v ∉ c'.chosen.plus.1) ∧
    #(hiddenKeys {c.chosen.plus, c'.chosen.plus}) ≤ #(hiddenKeys {c.chosen.plus}) + 1

/-- **The engine with keys does not read the set of the proof.** The exposed run is one program under any two sets, and so the worlds on
keys and the PRF terms agree. This is the real run, which reads `S`, and not the middle game of `proofs/seed-engine.md`. -/
def SameRun : Prop := ∀ (G : Setting) (c c' : G.Chosen) (X : G.Profile) (K : G.Keying) (S : Finset G.Sets) (F : K.Fn),
  (∀ (α : Type) (A : K.Holder α), @exposed G c K α X S F A = @exposed G c' K α X S F A ∧
    @keyed G c K α X S F A = @keyed G c' K α X S F A ∧ ∀ T, @partly G c K α X S F T A = @partly G c' K α X S F T A) ∧
  ∀ T A, @terms G c K X S F T A = @terms G c' K X S F T A

/-- **Two events under two sets.** Let both seeds be hidden. The chance of `E` or `E'` with the engine on keys is at most the chance of `E` in the
ideal world of the first set, the chance of `E'` in that of the second, the cost of each, and one sum of PRF terms. For an event `W` and a
bad event, take `W` without the bad event and `W` with it: the terms are then those of `W`. -/
def TwoSets : Prop := ∀ (G : Setting) (X : G.Profile) (K : G.Keying) (δ : ℝ) (apart : ℕ), K.Reads X δ apart →
  ∀ (c c' : Choice X) (k link : ℕ), 1 ≤ k → (∀ r ∈ X.used, k ≤ residues (G.ring r).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (F : K.Fn) (S : Finset G.Sets), c.chosen.plus ∈ S → c'.chosen.plus ∈ S →
  ∀ (α : Type) (A : K.Holder α) (E E' : α → Prop) (N : Counts) (m : ℕ), N.Keeps A → A.Calls (KCall.mark Call.reads) m →
    let B := (fun a => E a ∨ E' a) <$> A
    (@keyed G c.chosen K _ X S F B True).toReal ≤
      (streamed S F c.world (E <$> A) True).toReal + (streamed S F c'.world (E' <$> A) True).toReal +
        c.cost N k link m δ apart + c'.cost N k link m δ apart + |@terms G c.chosen K X S F ∅ B|

/-- **The same with some keys ideal from the start,** as pair keys are after a set-up. It joins the set-up only if `F` ignores the
name of the set-up. -/
def TwoSetsPartly : Prop := ∀ (G : Setting) (X : G.Profile) (K : G.Keying) (δ : ℝ) (apart : ℕ), K.Reads X δ apart →
  ∀ (c c' : Choice X) (k link : ℕ), 1 ≤ k → (∀ r ∈ X.used, k ≤ residues (G.ring r).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (F : K.Fn) (S : Finset G.Sets), c.chosen.plus ∈ S → c'.chosen.plus ∈ S → ∀ T ⊆ hiddenKeys S,
  ∀ (α : Type) (A : K.Holder α) (E E' : α → Prop) (N : Counts) (m : ℕ), N.Keeps A → A.Calls (KCall.mark Call.reads) m →
    let B := (fun a => E a ∨ E' a) <$> A
    (@partly G c.chosen K _ X S F T B True).toReal ≤
      (streamed S F c.world (E <$> A) True).toReal + (streamed S F c'.world (E' <$> A) True).toReal +
        c.cost N k link m δ apart + c'.cost N k link m δ apart + |@terms G c.chosen K X S F T B|

/-- **The same with `F` as an oracle,** for at most `n` calls of `F` by the environment. -/
def TwoSetsOracle : Prop := ∀ (G : Setting) (X : G.Profile) (K : G.Keying) (δ : ℝ) (apart : ℕ), K.Reads X δ apart →
  ∀ (c c' : Choice X) (k link : ℕ), 1 ≤ k → (∀ r ∈ X.used, k ≤ residues (G.ring r).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (S : Finset G.Sets), c.chosen.plus ∈ S → c'.chosen.plus ∈ S →
  ∀ (α : Type) (A : K.Caller α) (E E' : α → Prop) (N : Counts) (m n : ℕ), N.KeepsLeft A →
    A.Calls (KCall.markLeft Call.reads) m → A.Calls Sum.isRight n →
    (atRandom (@keyed G c.chosen K _ X S) ((fun a => E a ∨ E' a) <$> A) True).toReal ≤
      (atRandom (streamed S · c.world) (E <$> A) True).toReal + (atRandom (streamed S · c'.world) (E' <$> A) True).toReal +
        c.cost N k link m δ apart + c'.cost N k link m δ apart + n / Fintype.card K.Key

/-- **At the sizes and under the premises of `OracleAtSize`,** the price of both sets is under `2⁻¹¹⁹ + 3 · 2⁻¹²⁸`. -/
def TwoSetsAtSize : Prop := ∀ (G : Setting) (X : G.Profile) (K : G.Keying) (δ : ℝ), K.Reads X δ 1 → ∀ (c c' : Choice X) (l : ℕ),
  G.Sized l → G.Rings l X.used → Fintype.card K.Key = 2 ^ 256 → ∀ (S : Finset G.Sets), c.chosen.plus ∈ S → c'.chosen.plus ∈ S →
  ∀ (α : Type) (A : K.Caller α) (E E' : α → Prop) (N : Counts) (m : ℕ), N.KeepsLeft A → N.Capped X →
    A.Calls (KCall.markLeft Call.reads) m → @perStep G c.chosen * m * δ ≤ 1 / 2 ^ 129 → A.Calls Sum.isRight (2 ^ 128) →
    (atRandom (@keyed G c.chosen K _ X S) ((fun a => E a ∨ E' a) <$> A) True).toReal <
      (atRandom (streamed S · c.world) (E <$> A) True).toReal + (atRandom (streamed S · c'.world) (E' <$> A) True).toReal +
        (1 / 2 ^ 119 + 3 / 2 ^ 128)

end SeedEngine.Keyed
