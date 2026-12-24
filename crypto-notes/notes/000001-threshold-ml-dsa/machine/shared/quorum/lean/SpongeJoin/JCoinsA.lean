import Moulin.JCoinsA
import SpongeJoin.JFaceDef
/-! What depends on ML-KEM or on the pad in Moulin/JCoinsA, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora.Blk
open Threshold.Moulin.Blk
open Skel Skel.Prog Skel.Dist E2E E2E.RO MM Classical
open Threshold.Orc (budget_map map_bind' none_le strict)

theorem asks_askE (E : Env) (pad : Tbl) (p : XQ) : Asks (fun z => ¬ Own z) (askE E pad p) := by
  unfold askE
  cases answerT E pad p with
  | inl y => trivial
  | inr z =>
    refine ⟨?_, fun _ => trivial⟩
    unfold route
    split
    · exact id
    · split <;> exact id
end Threshold.Moulin.Ora.Blk
