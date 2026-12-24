import MoulinMajority.Proof.Packed.FindRunDeal
import MoulinMajority.Witness.PackedCoordinator.RunCalm
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G) (rH : ℕ → Broadcast G) (T : Table G) (δ : Row → ℕ → Pair)

abbrev γH : ℕ → Broadcast G := γOf t rH T (dithOf t δ)
abbrev oH : Party G → PartyState G := oOf t rH T (dithOf t δ)
abbrev sd (n : ℕ) : Party G → Message G := said t (γH t rH T δ) (oH t rH T δ) n
def pastAt (n : ℕ) : RoundLog G :=
  { rounds := (List.range n).map fun m => (sd t rH T δ (m + 1), ({ broadcast := γH t rH T δ (m + 1) } : View G)) }
def hv (n : ℕ) : View G :=
  { broadcast := γH t rH T δ (n + 1), priv := fun j => ⟨fun _ => none, fun d _ => (pastAt t rH T δ n).gives t (n + 1) (sd t rH T δ (n + 1)) d j, ∅⟩ }

theorem pastAt_get {n m : ℕ} (hm : m < n) :
    (pastAt t rH T δ n).rounds[m]? = some (sd t rH T δ (m + 1), ({ broadcast := γH t rH T δ (m + 1) } : View G)) := by
  simp [pastAt, List.getElem?_map, List.getElem?_range hm]

variable {t rH T δ}

theorem pastAt_gives {n : ℕ} (hn : 1 ≤ n) (b : Bool) (j : Party G) :
    (pastAt t rH T δ n).gives t (n + 1) (sd t rH T δ (n + 1)) b j = due t (γH t rH T δ) (oH t rH T δ) (n + 1) b j := by
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · exact congrFun (congrFun (gives_two _ _ _) b) j
  · have := (readsAlike G t (pastAt t rH T δ n) (past t (γH t rH T δ) (oH t rH T δ)) (n + 1) (sd t rH T δ (n + 1))
      (said t (γH t rH T δ) (oH t rH T δ) (n + 1)) (by omega) (fun _ i _ => ?_) (fun h4 => ?_) fun i _ => ⟨rfl, rfl⟩).2
    · exact congrFun (congrFun this b) j
    · rw [pastAt_get t rH T δ (show 1 < n by omega)]; rfl
    · rw [pastAt_get t rH T δ (show 2 < n by omega)]; rfl

theorem hv_alike : Alike t rH T δ (hv t rH T δ) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ hn b j => pastAt_gives hn b j⟩
end MoulinMajority.Packed.CoordinatorWitness.Run
