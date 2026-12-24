import Refine.Gauss.Proof.Width
/-! # The loop that forms the table gives it

The model's table is a default table if its loop gives none. At each variance that the crate takes, the default plays no part. -/
namespace Refine.Gauss
open Rime.Lemmas.Sampler

/-- At each allowed variance the loop gives the table of blk. -/
def Ends : Prop := ∀ v, Allowed v →
  (tableLoop (initState (weights v.1 v.2))).map (fun st => (st.thr, st.al)) = some ((blk v.1 v.2).thr, (blk v.1 v.2).al)

theorem tableEnds : Ends := fun _ h => (blk_table h).1
end Refine.Gauss
