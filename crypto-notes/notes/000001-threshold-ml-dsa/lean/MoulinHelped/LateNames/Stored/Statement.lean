import MoulinHelped.LateNames.More.Statement
/-! # Helped Moulin over ideal channels with tests of a verdict and late names: all stored shares fit one key

`KeyConsistent` in `LateNames/More` reads the sharings that an honest party has reported, and `StoredShares` there gives one value at 0 with true tags for all stored
shares, with no valid key and no common public key. The claim here joins the two for each share that an honest party has stored, reported or not. For each key generation there
is a key, in range, which passes the key test and has the image t. All sharings that descend from this key generation have one seed ρ and one public vector t, and
the shares of members in each lie on polynomials of degree at most f through one value. This value holds the key with its autocorrelation modulo P and s1 modulo q, one
tag key and true tags.

The bound is that of `KeyConsistent`, for adversaries with any number of oracle calls and tests of a verdict: 2^-329 for each run and 2^-146 for each key that the caps
allow. No hardness assumption enters. The tag key is not claimed to be other than 0, uniform or hidden, and tags 0 under the tag key 0 are true. The claim does not say that each honest member of a committee has stored, or that each holder is a member. At most f shares at
distinct holders bind nothing by their values, and the key is fixed only from f + 1 shares on (`Binds`). A key generation sets the key number and a resharing keeps it,
which is what descent means here. No witness or control runs in this game (`Sealed/Keys/Stored/Control` has them under the layer). All limits of `LateNames/Model/Game` hold here too. -/
noncomputable section
namespace MoulinHelped
open MoulinMajority
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

/-- Stored shares, each with its holder and its public part. -/
abbrev Kept (G : Setup) := List (Party G × KeyInfo × Vals)
/-- The key k is in range, passes the key test and has the image t under A. The value u holds k with true tags. The shares in l that members hold under this
public part lie on polynomials of degree at most f through u. -/
def Kept.Fits (l : Kept G) (A : Mat) (key : KeyInfo) (k : Pair) (u : Vals) : Prop := let r := (G.params key.committee).row
  InRange k ∧ Moulin.Proof.Passes r k ∧ Common.image A k = key.t ∧ cut (2944, 1280) u = keyAndGram r k ∧
    byCoef (369, 81) (fun b => shareBlock u b * tagKey u - tagAt u b) = 0 ∧ ∃ c, c 0 = u ∧
    ∀ j ∈ G.members key.committee, ∀ v, (j, key, v) ∈ l → v = curve (G.f key.committee) c (G.point j)
/-- For the key number of some share x, no single key and value fit all sharings under the seed of x. -/
def Kept.Torn (l : Kept G) (A : Shared.Gauss.Key → Mat) : Prop :=
  ∃ x ∈ l, ¬ ∃ k u, ∀ y ∈ l, y.2.1.keyNo = x.2.1.keyNo → y.2.1.rho = x.2.1.rho ∧ l.Fits (A x.2.1.rho) y.2.1 k u
/-- The test, with the matrix of each seed from ExpandA. -/
def Kept.torn (l : Kept G) : X Bool := do
  let m ← (l.map (·.2.1.rho)).mapM fun ρ => (ρ, ·) <$> call (Ora.a ρ)
  pure (decide (l.Torn fun ρ => (m.lookup ρ).getD 0))

namespace LateNames
/-- All shares that honest members stored fit one key for each key generation. -/
def StoredConsistent : Prop := ∀ (G : Setup) (α : Type) (A : Adversary G α), G.Ok →
  (gameLate fun _ s => Kept.torn s.stored).chance A ≤ G.maxRuns / 2 ^ 329 + G.maxKeys / 2 ^ 146
/-- If the shares are not torn, each key number has a key and a value with true tags such that any f + 1 shares of members in one sharing under this number
interpolate to this value, which holds the key. -/
def Binds : Prop := ∀ (G : Setup) (l : Kept G) A, G.Ok → ¬ l.Torn A → ∀ x ∈ l, ∃ k u, InRange k ∧ Common.image (A x.2.1.rho) k = x.2.1.t ∧
  byCoef (369, 81) (fun b => shareBlock u b * tagKey u - tagAt u b) = 0 ∧
  ∀ (key : KeyInfo) (s : Finset (Party G)) (v : Party G → Vals), key.keyNo = x.2.1.keyNo → s ⊆ G.members key.committee → G.f key.committee < #s →
    (∀ j ∈ s, (j, key, v j) ∈ l) → (key.rho, key.t) = (x.2.1.rho, x.2.1.t) ∧ Moulin.Proof.Passes (G.params key.committee).row k ∧
      through G.point s v 0 = u ∧ cut (2944, 1280) u = keyAndGram (G.params key.committee).row k
/-- If the list is not torn, one key meets `State.Consistent` for each sharing under a key number that all honest members hold. That a report gives this
premise is in `KeyConsistent` alone. -/
def GivesReported : Prop := ∀ (G : Setup) (s : State G) A, ¬ Kept.Torn s.stored A → ∀ x ∈ s.stored, ∃ k, ∀ y ∈ s.stored, y.2.1.keyNo = x.2.1.keyNo →
  (∀ j ∈ G.members y.2.1.committee \ G.corrupt, ∃ v, (j, y.2.1, v) ∈ s.stored) → s.Consistent (A y.2.1.rho) y.2.1 k
end LateNames
end MoulinHelped
