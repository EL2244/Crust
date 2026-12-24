import Rust.MoulinBlock.Funs
import Refine.MoulinUnaided.Statement.Core
import Block.Joined.Statement.Outputs
/-! # The two parameter sets of blocks

A key for blocks has the key set 5 or 6. Each names one parameter set of the code and one kit of the model. -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_block
open MoulinTracked.Signer (Kit lines18)
open _root_.Block (wide18 Joined.Params Joined.kit)

/-- The window of the rejection test at each size. -/
def window : Size → ℕ × ℕ | .small => (lines18.lo, lines18.hi) | .large => (wide18.lo, wide18.hi)
/-- The model's set, its kit and its row. Scales, lifts and dithers are those of a batch of this size. -/
@[reducible] def setOf (k : Size) : Joined.Params := ⟨k, (window k).1, (window k).2, k.row.d₁, k.row.d₂⟩
@[reducible] def kitOf (k : Size) : Kit := @Joined.kit (setOf k)
def rowOf (k : Size) : Moulin.Row := @MoulinTracked.Signer.row (kitOf k)
/-- The size of the set under which a key signs. It names the model's set where a claim reads blocks. -/
class Grade where size : Size
@[reducible] instance [g : Grade] : Joined.Params := setOf g.size
/-- The code's set. -/
def ParamsAre (p : moulin_core.params.Params) : Size → Prop
  | .small => suite.SMALL = ok p
  | .large => suite.LARGE = ok p

/-- These are the sets and kits of which the model's theorems speak. -/
def Sets : Prop := setOf .small = .small ∧ setOf .large = .large ∧ kitOf .small = lines18 ∧ kitOf .large = wide18
/-- Each set of the code is the set of a batch of its size with another number and the kit's window. The key set 5 gives the
small one to up to 40 signers, the key set 6 the large one to up to 128, and all else is refused. The thresholds of the noise
are the model's. The suite names the profile D18 of moulin-lines and six stacks to a group, which Sums and Programs hold to the
model. The numbers that name the sets are free here, since no call of a block reads them. -/
def Constants : Prop :=
  (∀ k, ∃ p b, ParamsAre p k ∧ MoulinUnaided.ParamsAre b k ∧ p = { b with id := p.id, window := p.window } ∧
    nats p.window.val = [(rowOf k).lo, (rowOf k).hi]) ∧
  (∀ (s : U8) (n : Usize), suite.params s n ⦃ o => match o with
    | some p => s.val = 5 ∧ n.val ≤ 40 ∧ ParamsAre p .small ∨ s.val = 6 ∧ n.val ≤ 128 ∧ ParamsAre p .large
    | none => ¬ (s.val = 5 ∧ n.val ≤ 40 ∨ s.val = 6 ∧ n.val ≤ 128) ⦄) ∧
  suite.NOISE ⦃ t => nats t.val = List.ofFn lines18.threshold ⦄ ∧
  suite.Eighteen.Insts.Moulin_blockSuiteSuite.PROFILE = moulin_lines.profile.D18 ∧
  suite.Eighteen.Insts.Moulin_blockSuiteSuite.STACKS.val = 6
end Refine.MoulinBlock
