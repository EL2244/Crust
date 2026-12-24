import Refine.LargeEngine.Statement.Side
/-! # The levels of the specification fold the inner product

Claims on the functions of the specification alone. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program

/-- The inner product of X and Y at the holder, when l levels are folded: groups, stars and whole entries. -/
def Sided.total (P : Plan) (pts : List Vector) (me : ℕ) {ρ : Ring} (S : Sided ρ) (l : ℕ) : Chk ρ :=
  let L := layout P.steps.val ρ; let n := S.rows.groups.length; let before := if l = 0 then 1 else L.blocks[0]!
  let groups := ∑ e' ∈ range before, (if l = 0 then 1 else S.first.getD e' 0) • ∑ e ∈ range before, ∑ j ∈ range (if l = 0 then n else farIn L),
    let (x, y) := (e * farIn L + j, e' * farIn L + j)
    if x < n ∧ y < n then (S.group x).2.2 • tensor ρ ((S.group x).1.mul ρ (S.group y).2.1) else 0
  let stars := ∑ k ∈ range L.stars, (S.star P pts k).1 • tensor ρ ((S.star P pts k).2.1.times ρ (elem ρ (S.star P pts k).2.2))
  pairing ρ (atMe P me S.values .Out) ((if l < L.stay then groups else 0) + if l = 0 then stars else 0) +
    ∑ a ∈ range S.s.length, pairing ρ (S.left P me a) (S.y.getD a 0)

/-- **A level folds the inner product.** The values of its polynomial at the nodes of the blocks add up to the product before the level, and
the product after it is the form of the cross terms at the coin. No claim reads Z or the masks. -/
def Folds : Prop := Words64 → ∀ P pts me (ρ : Ring) (S : Sided ρ) l, Formed P → ρ ≠ .Huge → Staged P S l True →
  l < (layout P.steps.val ρ).blocks.length → let b := (layout P.steps.val ρ).blocks[l]!
  ∑ m ∈ range b, S.valueAt P pts me l m = S.total P pts me l ∧
  ∀ sums g y x, S.takeLevel P pts me l sums g = some y → drawChk ρ (coinsOf ρ "large-engine/coin" g) = some x →
    y.2.total P pts me (l + 1) = ∑ m ∈ range b, ∑ m' ∈ range b, (basisAt ρ b x.1).getD m 0 * (basisAt ρ b x.1).getD m' 0 * S.cross P pts me l m m'

/-- **The levels leave one entry,** which Open and Blind read. -/
def OneLeft : Prop := Words64 → ∀ P pts me (ρ : Ring) test g (S : ℕ → Sided ρ), Formed P → Sided.start P pts me ρ test g = some (S 0) →
  let n := (layout P.steps.val ρ).blocks.length
  (∀ l < n, ∃ sums g ok, ((S l).level P pts me test l).2.takeLevel P pts me l sums g = some (ok, S (l + 1))) →
  (S n).s.length = 1 ∧ (S n).y.length = 1 ∧ (S n).rows.groups = []

end Refine.LargeEngine
