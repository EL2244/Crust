import Refine.MoulinMajorityFull.Proof.JoinNoRiskRuns
import Refine.MoulinMajorityFull.Proof.JoinPointsLocalPieces
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables)

theorem allQ_digest (S : List Point) (k : PK) (m : Bytes) :
    AllQ (Within S) (digest (fun y => query (.ora (.h y))) k m).run := by
  unfold digest
  refine allQ_prg_bind (allQ_query (.ora (.h k.encode)) ?_) fun o =>
    allQ_prg_bind (allQ_query (.ora (.h (take 64 o ++ m))) ?_) fun _ => allQ_prg_pure _
  · intro h; simp only [Risky, encode_len] at h; omega
  · intro h; simp only [Risky, List.length_append, take_len] at h; omega

theorem allR_store (S : List Point) (d : Duty G) (key : KeyInfo) (share : Vals) (H : Here G) :
    AllQ (Within S) (Run.prog (store d key share) H) := by
  unfold store
  apply allR_get_bind
  refine allR_lift_bind _ _ _ (allQ_query _ (fun h => h.elim)) fun A => ?_
  refine allR_lift_bind _ _ _ (allQ_hashAt S _ _) fun image => ?_
  refine allR_lift_bind _ _ _ (allQ_hashAt S _ _) fun close => ?_
  refine allR_lift_bind _ _ _ (allQ_hashAt S _ _) fun rh => ?_
  refine allR_lift_bind _ _ _ (allQ_query (.lacks _) trivial) fun lacks => ?_
  refine allR_lift_bind _ _ _ (allQ_need _ _) fun _ => ?_
  refine allR_lift_bind _ _ _ (allQ_query (.create _ _) trivial) fun made => ?_
  refine allR_lift_bind _ _ _ (allQ_need _ _) fun _ => ?_
  exact allR_set_bind _ _ _ (allR_pure _ _) |> fun h => by simpa using h

def servePts (d : Duty G) (keep : OutputShares) (x : Ask) (H : Here G) (l : Line) : List Point :=
  match x with
  | .offsets .. => pointsAsked X (Run.prog (serve d keep x) H) l
  | _ => []

theorem pointsIn_serve (d : Duty G) (keep : OutputShares) (x : Ask) (H : Here G) (l : Line) :
    PointsIn X (Run.prog (serve d keep x) H) l (servePts X d keep x H l) := by
  cases x with
  | matrix rho => exact pointsIn_of_allQ X (allR_lift _ _ (allQ_query _ fun h => h.elim)) l
  | weights rid ω => exact pointsIn_of_allQ X (allR_lift _ _ (allQ_query _ fun h => h.elim)) l
  | spend key A m => exact pointsIn_of_allQ X (allR_lift _ _ (allQ_digest _ _ _)) l
  | offsets r A mu wt => exact fun z hz _ => hz
  | store key share => exact pointsIn_of_allQ X (allR_store _ d key _ H) l
  | report _ => exact pointsIn_of_allQ X (allR_pure _ _) l
end Refine.MoulinMajorityFull
