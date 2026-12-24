import Refine.Nunatak.Statement.Meets
import Refine.Nunatak.Proof.Total.Answers
/-! # Calls that return meet the laws of the engine -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Engine

/-- The table that reads each digest under the plan of its name and each MAC under the plan of its key. -/
def oneTable [nunatak.Ext] (tr : Bytes) (atName : Sid → Plan) (atKey : B32 → Plan) : (z : Call gfField etaMac) → z.Reply
  | .digest salt s x => answersOf tr (atName s) (fun _ _ => 0) (.digest salt s x)
  | .mac k x => answersOf tr (atKey k) (fun _ _ => 0) (.mac k x)
  | z => answersOf tr (atKey 0) (fun _ _ => 0) z
theorem lawsMet : LawsMet := fun D => ⟨⟨_, seeded D⟩, fun tr atName atKey hn hk =>
  ⟨oneTable tr atName atKey, fun p => let a := answers D tr p fun _ _ => 0; ⟨a.sid, a.first, a.head, a.later, a.weights⟩,
    fun s => let a := digests D tr (hn s) (fun _ _ => 0) s; ⟨a.dealt, a.level⟩,
    fun k => ⟨sealsOne D tr (hk k) (fun _ _ => 0) k, sealsTwo D tr (hk k) (fun _ _ => 0) k⟩⟩⟩

end Refine.Nunatak.Engine
