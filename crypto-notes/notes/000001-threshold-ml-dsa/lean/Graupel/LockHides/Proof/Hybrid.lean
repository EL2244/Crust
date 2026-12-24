import Graupel.LockHides.Proof.Sided
import Graupel.LockHides.Proof.Games
/-! # Each reduction stands between two hybrids -/
noncomputable section
namespace Graupel.Lock
open Classical Function Common Common.Hop
open scoped ENNReal
variable {S : Setting} (G : Table S) (real : Bool) (m : Fin 5)
theorem has_solver (T : Tables) (B : Caller (Call.Reply S)) : Has ((problem S.N real).chance ((reduction S m).run B))
    fun G => avg lockSecret fun D => avg secrets fun D' => Hop.val (solverLaw G real m) (fun b _ => indB b) (B ())
      ((.start, update D' m 0, fun _ => none), D) := by
  unfold problem
  rw [comp_on, chance_on]
  refine (has_sided T _ _).congr fun G => ?_
  refine (fixed_play ..).trans ((congrArg (avg · _) (?_ : _ = lockSecret.bind fun D => secrets.map fun D' =>
    ((), (.start, update D' m 0, fun _ => none), D))).trans ?_)
  · exact congrArg _ (funext fun D => rfl)
  refine (avg_then ..).trans (congrArg _ (funext fun D => (avg_push ..).trans (congrArg _ (funext fun D' => ?_))))
  refine val_congr (fun x s => ?_) (fun b s => pure_true b) _ _
  refine (fixed_map ..).trans ((congrArg _ ((fixed_told ..).trans (told_serve _ (b := replies G real s.2) ?_ _))).trans
    ((PMF.map_comp ..).trans (congrArg _ (told_code _ (planting S m) x s.1))))
  rintro (_ | z)
  · rfl
  · exact (PMF.pure_bind ..).trans (PMF.pure_map (·, s.2) (look G (fun _ => none) z)).symm
variable {D : LockSecret}
theorem has_hybrid (T : Tables) (fits : S.Fits) (B : Caller (Call.Reply S)) :
    Has ((problem S.N real).chance ((reduction S m).run B)) fun G => worth (secrets.map fun s => (.start, s, fun _ => none))
      (middle G (outcome S (turn m + (!real).toNat))).serve B :=
  (has_solver real m T B).congr fun G => by
    rw [worth, avg_push, ← late_eq real fits]
    refine Eq.trans (congrArg _ (funext fun D => congrArg _ (funext fun D' => ?_))) (mean_each_update (fun _ => lockSecret) m fun D =>
      Hop.val (middle G (late (S := S) real m)).serve (fun b _ => indB b) (B ()) (.start, D, fun _ => none)).symm
    rw [← early_eq G real m _ _ fun _ _ _ _ => (0, 0), ← val_proj (fin := fun b _ => indB b) (seen real m) (fun _ _ => rfl)
      (solverLaw_eq G real m), seen]
    simp only [update_idem, update_self]
    rfl
end Graupel.Lock
