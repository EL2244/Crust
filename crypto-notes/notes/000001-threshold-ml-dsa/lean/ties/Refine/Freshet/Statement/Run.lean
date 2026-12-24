import Refine.Freshet.Statement.Live
import Refine.Freshet.Statement.RunData
/-!
# One whole view on the translated calls

Four parties load their holdings by the inner load and vote twice. A receiver gathers the votes into a notarization and then into a finalization,
which the verifier takes. Each call reads the bytes that the calls before it returned. The hashes and ML-DSA are the crate's own.
The dealer and the signing by identity keys lie outside the run, and their results are given as values.
-/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Result Common Rust freshet Case
open Refine.RangeKeys (A32 Wide)
open Code (slice)

namespace Run
variable {α σ : Type}
/-- The value of a call. A refusal counts as a failure, here and in the next two. -/
def value (r : Result (core.result.Result α Abort)) : Result α := r >>= fun
  | .Ok a => ok a
  | .Err _ => fail .panic
/-- The reply and the next state. -/
def step (r : Result (core.result.Result α Abort × σ)) : Result (α × σ) := r >>= fun
  | (.Ok a, y) => ok (a, y)
  | (.Err _, _) => fail .panic
/-- What a receiver finds. -/
def found (r : Result (Option α × σ)) : Result α := r >>= fun
  | (some a, _) => ok a
  | (none, _) => fail .panic
/-- The parties, in the order in which a receiver trusts them. -/
def order : Slice Usize := .from [1#usize, 2#usize, 3#usize, 4#usize] (by scalar_tac)
/-- A receiver takes the vote of each party. -/
def gather (add : σ → Usize → Slice U8 → Result (core.result.Result Unit Abort × σ)) (start : σ)
    (votes : List (alloc.vec.Vec U8 × holding.Holding)) : Result σ :=
  (order.val.zip votes).foldlM (fun y v => (·.2) <$> step (add y v.1 v.2.1.deref)) start

/-- The votes, the head with its signers, the finalization with the voters whose share missed, and the verdict. -/
structure Shown where
  (first : List Bytes) (head : Bytes) (signers : List ℕ) (second : List Bytes) (finalization : Bytes) (missed : List ℕ) (verdict : Bool)
/-- The view, under the receiver's coins. -/
def view [Ext] (coins : A32) : Result Shown := do
  let M := slice message
  let s ← value (setting.Setting.new 4#usize)
  let m ← value (members.Members.new s (.repeat 61#usize 102#u8) (slice keys))
  let T ← value (table.Table.decode s (slice Case.table))
  let held ← holdings.mapM fun b => value (holding.Holding.load T ⟨⟨slice b⟩⟩)
  let first ← held.mapM fun h => step (h.notarize T M)
  let rows ← notarization.Rows.new s T.tab M
  let rows ← gather (·.add s) rows first
  let (head, who) ← found (notarization.Rows.open rows s order)
  let list ← members.head s who.deref
  let o ← value (notarization.Claim.check s m M (slice (bytes head.val ++ bytes list.val ++ signatures)))
  let second ← first.mapM fun v => step (v.2.finalize T M o)
  let shares ← finalization.Shares.new s T.tab M
  let shares ← gather (·.add s) shares second
  let (final, missed) ← found (shares.assemble T o coins order)
  let front ← card.front T.tab T.terms
  let k ← value (card.Carded.check s m 2#usize (slice (bytes front.val ++ vouches)))
  let verdict ← k.verify M final.deref
  ok ⟨first.map (bytes ·.1.val), bytes head.val, nats who.val, second.map (bytes ·.1.val), bytes final.val, nats missed.val, verdict⟩
end Run

/-- **A view reaches a signature.** With the crate's own hashes, any calls in the place of ML-KEM and any coins, no call fails or
refuses. The votes, the head and the finalization are those of the test vector, and the verifier says true. -/
def Reaches : Prop := Wide → ∀ K Q coins,
  @Run.view (made K Q) coins = ok ⟨first, head, [1, 2, 3], second, Case.finalization, [], true⟩

end Refine.Freshet
