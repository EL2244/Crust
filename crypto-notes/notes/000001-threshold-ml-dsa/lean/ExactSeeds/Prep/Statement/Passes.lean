import ExactSeeds.Prep.Statement.Matching
import SeedEngine.Statement.Honest
/-! # An honest batch passes

The environment is that of `SeedEngine.Statement.Honest`. It runs the first batch of the game, which carries no part. The coordinator
is honest, and corrupt holders run honest code. The first claim says that all honest targets get a result. The second says which
parts and attempts give output, by the distribution of openings. How often these fill a part depends on the numbers of lines. -/
noncomputable section
namespace ExactSeeds.Prep.Design
open Classical Finset
open Common hiding shown
open SeedEngine.Setting (Plan Counts real bound conditioned sampler)
open scoped BigOperators

/-- A bound on all calls of the batch but private replies, which the bound of the engine does not count. It grows with the number
of rounds and not with the number of places. One number serves for hashes, steps, salts and tests, so it is far above the number of
tests that the batch makes. `Statement.Tests` counts them apart. -/
def counted {G : SeedEngine.Setting} [G.Chosen] (p : G.Plan) : Counts :=
  let n := Fintype.card G.H
  let m := 2 + Fintype.card ((s : G.S) × G.Las s) + 4 * n + (p.prog.last + 1) * ((n + 1) * (2 + n * SeedEngine.parts G.deep))
  ⟨m, m, m, m, 1⟩
/-- **An honest batch passes.** Let the coordinator reply at sum places with the sum of the messages. On the engine all honest
targets get a result, but for the chance that the coin of a level meets a node. Over the preparation they do so but for this
chance and the bound of the engine at these counts, with either draw after a spoil. -/
def Passes : Prop := ∀ (N : ℕ) (D : Design N) (h : D.Sound) (π : D.Picker), D.Ok → ∀ X : D.setting.Profile, π.Serves X →
  ∀ k, 1 ≤ k → (∀ c ∈ X.used, k ≤ SeedEngine.residues (D.setting.ring c).Λ) →
  ∀ p : D.setting.Plan, p.Fits X → (p.rule = fun _ _ m => ∑ j, m j) →
    (counted p).Bound (p.run X) ∧
    mean ((real X).law (p.run X)) (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) ≤ p.prog.nodeChance ∧
    ∀ d, d = conditioned π.matching ∨ d = sampler tools →
      mean ((π.world h X d).law (p.run X)) (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) ≤
        p.prog.nodeChance + .ofReal (bound X (counted p) k 1)
/-- **It gives output as often as the openings allow.** Take any wish `want` on the set of parts and attempts that give output. All honest
targets get a result whose public values meet the wish, but for the chances above and the chance that uniform openings miss it. -/
def Outputs : Prop := ∀ (N : ℕ) (D : Design N) (h : D.Sound) (π : D.Picker), D.Ok → ∀ X : D.setting.Profile, π.Serves X →
  ∀ k, 1 ≤ k → (∀ c ∈ X.used, k ≤ SeedEngine.residues (D.setting.ring c).Λ) →
  ∀ p : D.setting.Plan, p.Fits X → (p.rule = fun _ _ m => ∑ j, m j) → ∀ want : (Part → ℕ → Prop) → Prop,
    let r := π.reading.req p.prog
    let short := mean (Batch.openings D.batch r) fun o => ind (¬ want (o.Gives D.batch 0 r))
    let fails (x : D.setting.Dg × D.setting.Replies × (D.setting.H → Option D.setting.Result)) :=
      ind (¬ ∀ j, p.Honest j → ∃ out ∈ x.2.2 j, want (π.reading.gives p.prog out.shown))
    mean ((real X).law (p.run X)) fails ≤ p.prog.nodeChance + short ∧
    ∀ d, d = conditioned π.matching ∨ d = sampler tools →
      mean ((π.world h X d).law (p.run X)) fails ≤ p.prog.nodeChance + short + .ofReal (bound X (counted p) k 1)
end ExactSeeds.Prep.Design
