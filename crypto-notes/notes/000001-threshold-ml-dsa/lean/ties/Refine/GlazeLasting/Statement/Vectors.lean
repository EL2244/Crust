import Refine.GlazeLasting.Statement.Ring
import Refine.GlazeLasting.Statement.Sponges
/-! # The public vectors of a session (section 2 of specs/glaze-lasting.md) -/
noncomputable section
namespace Refine.GlazeLasting.Ring
open Aeneas Aeneas.Std Rust glaze_lasting
open Common (Bytes)
open Glaze (Runs)

/-- The vectors a_j of a session. -/
def vectors (store sid : Bytes) (samples rank : ℕ) : Option (List (List ZQ)) :=
  (List.range samples).mapM fun j => drawsQ (Glaze.stream Glaze.cshake "glaze-lasting/vector" [store, sid, Glaze.two j]) (256 * rank)
class Drawn : Prop where
  new : ∀ (store sid : Std.Array U8 64#usize) (samples rank : Usize), samples.val ≤ 64 → 1 ≤ rank.val → rank.val ≤ 64 →
    Runs (ring.Vectors.new store sid samples rank) (vectors (bytes store.val) (bytes sid.val) samples.val rank.val) fun r A =>
      IsVectors r rank.val A ∧ A.length = samples.val

/-- **Vectors::new holds the draws of the text**, and runs without end just where a draw does. -/
def DrawnClaim : Prop := ∀ [Arith.Laws] [Quad.Laws] [Many.Laws], Drawn
end Refine.GlazeLasting.Ring
