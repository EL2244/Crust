import Common.Hops.Statement.Boxes
import Graupel.Proof.Gauss.Core.CallBase
open Common.Hop
noncomputable section
namespace Graupel.Proof.Signer.W.Chain.SetAt
open Classical Function Common Graupel.Proof.Hops
open Graupel.Proof.Hops.Core.Anew (unif_fin)

theorem write_map {ι X Y : Type} [i : DecidableEq X] (y : ι → X) (o : ι → Y) (L : List ι) (T : X → Option Y) :
    Redraw.write T (L.map y) (fun k => o (L[k.val]'(by simpa using k.2))) =
      L.foldl (fun T j => update T (y j) (some (o j))) T := by
  obtain rfl : i = Classical.decEq X := Subsingleton.elim _ _
  induction L generalizing T with
  | nil => rfl
  | cons a L ih => exact ih _
theorem unif_write {n : ℕ} (T : Bytes → Option Out) (y : Fin n → Bytes) :
    (unif (Fin ((List.finRange n).map y).length → Out)).map (Redraw.write T ((List.finRange n).map y)) =
      (unif (Fin n → Out)).map fun o => (List.finRange n).foldl (fun T j => update T (y j) (some (o j))) T := by
  let e : Fin ((List.finRange n).map y).length → Fin n := fun i => (List.finRange n)[i.val]'(by simpa using i.2)
  have he : Injective e := fun i j h => Fin.ext ((List.nodup_finRange n).getElem_inj_iff.1 h)
  refine (congrArg (PMF.map _) (unif_fin he).symm).trans ((PMF.map_comp ..).trans ?_)
  exact congrArg (PMF.map · _) (funext fun o => write_map y o _ T)

end Graupel.Proof.Signer.W.Chain.SetAt
