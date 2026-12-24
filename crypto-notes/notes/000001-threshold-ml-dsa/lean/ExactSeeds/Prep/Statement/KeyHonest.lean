import ExactSeeds.Prep.Statement.KeyEngine
import SeedEngine.Statement.Honest
/-! # An honest run of key generation gives a key

The environment of `SeedEngine.Statement.Honest` follows the protocol. It names any known streams, runs the honest code for the corrupt
holders and adds messages as an honest coordinator does. The run is the first one of the game. All honest targets then pass with points
of one key, unless the coin of a level meets a node, or the cubes or the kept coefficients do not suffice. -/
noncomputable section
namespace ExactSeeds.Prep.Key.Design
open Classical Finset Common KeyBatch
open SeedEngine (Setting)
open SeedEngine.Setting (Counts real)

/-- All honest targets have passed with one digest, one seed, the value `t = A s₁ + s₂` of one key with coefficients in `[-4, 4]`, and
points of degree `f` of its residues modulo `q` and modulo `p`. -/
def Keyed (D : Design) (p : D.setting.Plan) (out : D.base.H → Option D.setting.Result) : Prop :=
  ∃ (d : D.base.Dg) (rho : Rho) (s : Pair) (y : D.setting.Outs), size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧
    (∀ k ≠ .bit, ∀ x, (D.kind k).pts.Shares ((D.kind k).slot D.base.base) Set.univ D.base.f (y k x)
      (D.reading.wire p.prog (sharings s) k x)) ∧
    ∀ j, p.Honest j → ∃ r ∈ out j, r.digest = d ∧ D.reading.shows p.prog r.shown = (rho, image (D.expandA rho) s) ∧
      ∀ k ≠ .bit, ∀ x, (r.held k x).map (·.point) = some (y k x j)
/-- The chance that an honest run gives no key in the world `W`. -/
def misses {D : Design} (X : D.setting.Profile) (p : D.setting.Plan) (W : Env D.setting.Call (Setting.Call.Ans _)) : ENNReal :=
  mean (W.law (p.run X)) fun r => ind (¬ D.Keyed p r.2.2)

/-- **An honest run gives a key,** but for the chance of a node and the chance that the openings before the seed do not suffice. At the
counts of `KeyBatch.Enough` the second chance is at most `2^-69`. -/
def Passes : Prop := ∀ (D : Design) (π : D.Picker) (X : D.setting.Profile), D.Ok → π.Serves X → ∀ p : D.setting.Plan, p.Fits X →
  misses X p (real X) ≤ p.prog.nodeChance + mean (openings D.c D.g) (fun o => ind (¬ o.Full)) ∧
  (D.c = 6308 → D.g = 630 → misses X p (real X) ≤ p.prog.nodeChance + 1 / 2 ^ 69)
/-- **Such a run exists.** For each function in place of ExpandA, a design among nine holders with four corrupt meets the premises
of `AtSize`, and a plan with five honest targets fits it. The run gives no key with chance at most `2^-68`, on the engine and on the ideal
step under both simulators. The claim does not fix the form of ties modulo 1021. Its proof takes quotients of 43 bits. -/
def Plays : Prop := ∀ expandA, ∃ (D : Design) (π : D.Picker) (X : D.setting.Profile) (p : D.setting.Plan), D.Ok ∧ π.Serves X ∧
  D.expandA = expandA ∧ Fintype.card D.base.H = 9 ∧ D.base.f = 4 ∧ #D.base.corrupt = 4 ∧ D.setting.Paired 256 ∧
  D.setting.Rings 256 X.used ∧ p.Fits X ∧ #{j | p.Honest j} = 5 ∧
  misses X p (real X) ≤ 1 / 2 ^ 68 ∧ misses X p (π.world X) ≤ 1 / 2 ^ 68
end ExactSeeds.Prep.Key.Design
