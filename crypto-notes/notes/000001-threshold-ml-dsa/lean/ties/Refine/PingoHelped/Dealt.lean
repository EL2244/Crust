import Refine.PingoHelped.Proof.Dealt.Forms
import Refine.PingoHelped.Proof.Dealt.Small
import Refine.PingoHelped.Proof.Dealt.Provers
import Refine.PingoHelped.Proof.Dealt.Desk
import Refine.PingoHelped.Proof.Dealt.Rules
import Refine.PingoHelped.Proof.Dealt.Key
import Refine.PingoHelped.Proof.Dealt.Own.Calls
import Refine.PingoHelped.Proof.Dealt.Steps.Pool
import Refine.PingoHelped.Proof.Dealt.Steps.Link
import Refine.PingoHelped.Proof.Dealt.Steps.Block
import Refine.PingoHelped.Proof.Dealt.Steps.Prove
import Refine.PingoHelped.Proof.Dealt.Steps.Answer
/-! # The module dealt of glaze-helped meets its claims

The claims (Statement/Dealt*.lean) say that the translated code computes a Lean text of the specification on dealt masks, on both rows for
25 holders. No claim joins this text to a game, bounds an adversary, or says that honest parties pass a test or reach a signature.

**Outside.** The engine with its relay, make and drafts of a deal, and matrix are not translated. They are fields of the class Dealing. The
laws on them (MeetsDeals and Matrices) are premises. They ask for no panic, for a value that depends on the arguments alone, and for
lengths and sizes. They say nothing on what these calls compute, so zero masks, an empty listing and a zero matrix meet them. The relay has no law. The code
has two programs for matrix, by the target of the build, and the engine refuses when memory is refused. The laws hide both. The
floating-point call of the rotation (Proposes) and the end of each queue of the rounding within 2^56 turns on all seeds (Prompt) are premises as in Refine.Pingo. black_box
and ct::open are read as the identity, Drop and the wiping of the stack as no step, memory::Wiped of pingo as Box, the macro emptied! as its vector, and the allocator never refuses. -/
namespace Refine.PingoHelped.Dealt

theorem fields : Forms ∧ Residues ∧ Elements ∧ Binary := ⟨forms, residue_calls, elements, binary⟩
theorem proofs : Bodies ∧ Folds ∧ Points ∧ SmallPoints ∧ Provers := ⟨bodies, folds', points, smallPoints, provers⟩
theorem dealing : Deals ∧ Hashes ∧ Names := ⟨deals, hashes', names'⟩
theorem desk : Opens ∧ Pools ∧ Blocks ∧ Keeps ∧ Combines ∧ OwnSteers := ⟨opens, pools, blocks, keeps, combines, ownSteers⟩
theorem session : Opens' ∧ Coins ∧ Roots ∧ Tosses ∧ Links ∧ Readies ∧ Closes ∧ Commits ∧ Reveals ∧ Scores ∧ Proves ∧ Answers :=
  ⟨opens', coins, roots, tosses, links, readies, closes, commits', reveals, scores, proves', answers⟩
theorem rules : Once ∧ Roles := ⟨once, roles⟩
theorem draws : Attempts ∧ Drawing ∧ Shaping := ⟨Far.attempts, Far.drawing, Far.shapings⟩
theorem ownCalls : OwnCalls := Far.ownCalls
theorem keys : Glues ∧ Stores := ⟨Ky.glues', Ky.stores⟩

end Refine.PingoHelped.Dealt
