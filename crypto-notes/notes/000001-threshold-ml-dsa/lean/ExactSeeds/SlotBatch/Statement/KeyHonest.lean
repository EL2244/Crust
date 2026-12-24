import ExactSeeds.SlotBatch.Statement.KeyEngine
import SeedEngine.Statement.Honest
/-! # Key generation on slots: an honest run gives a key

This is the claim `Passes` of `Prep.Statement.KeyHonest`, whose header gives the model, for the programs of `Statement.KeyProgram`.
An order may name no slot, and then no point goes out. `Joined.Suite.Fits` asks for the sharings that runs read. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Key.Design
open Classical Finset Common KeyBatch
open SeedEngine (Setting)
open SeedEngine.Setting (Counts real)

/-- All honest targets have passed with one digest, one seed and the value `t = A s₁ + s₂` of one key with coefficients in `[-4, 4]`. On each
sharing that the program gives out, they hold points of degree `f` of the residue of its coefficient, in the slot of the sharing. -/
def Keyed (D : Design) (p : D.setting.Plan) (out : D.base.H → Option D.setting.Result) : Prop :=
  ∃ (d : D.base.Dg) (rho : Rho) (s : Pair) (y : D.setting.Outs), size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧
    (∀ k x, p.prog.out k x ≠ none → (D.kind k).pts.Shares ((D.kind k).slot x.2) Set.univ D.base.f (y k x)
      (D.reading.wire p.prog (sharings s) k x)) ∧
    ∀ j, p.Honest j → ∃ r ∈ out j, r.digest = d ∧ D.reading.shows p.prog r.shown = (rho, image (D.expandA rho) s) ∧
      ∀ k x, p.prog.out k x ≠ none → (r.held k x).map (·.point) = some (y k x j)
/-- The chance that an honest run gives no key in the world `W`. -/
def misses {D : Design} (X : D.setting.Profile) (p : D.setting.Plan) (W : Env D.setting.Call (Setting.Call.Ans _)) : ENNReal :=
  mean (W.law (p.run X)) fun r => ind (¬ D.Keyed p r.2.2)

/-- **An honest run gives a key,** but for the chance of a node and the chance that the openings before the seed do not suffice. At the
counts of `KeyBatch.Enough` the second chance is at most `2^-69`. -/
def Passes : Prop := ∀ (D : Design) (π : D.Picker) (X : D.setting.Profile), D.Ok → π.Serves X → ∀ p : D.setting.Plan, p.Fits X →
  misses X p (real X) ≤ p.prog.nodeChance + mean (openings D.c D.g) (fun o => ind (¬ o.Full)) ∧
  (D.c = 6308 → D.g = 630 → misses X p (real X) ≤ p.prog.nodeChance + 1 / 2 ^ 69)
end ExactSeeds.SlotBatch.Prep.Key.Design
