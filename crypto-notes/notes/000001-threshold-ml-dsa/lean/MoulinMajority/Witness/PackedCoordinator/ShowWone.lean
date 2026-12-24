import MoulinMajority.Proof.Packed.FindRunDeal
import MoulinMajority.Witness.Packed.True
import MoulinMajority.Witness.PackedCoordinator.ShowMoved
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G) (rH : ℕ → Broadcast G) (T : Table G) (δ : Row → ℕ → Pair) (i : Party G) (Δ : Vals)

abbrev γW : ℕ → Broadcast G := γM t rH T (dithOf t δ) i Δ
abbrev oW : Party G → PartyState G := oM t rH T (dithOf t δ) i Δ
abbrev sW (n : ℕ) : Party G → Message G := saidM t (γW t rH T δ i Δ) (oW t rH T δ i Δ) i 11 Δ n
def pastW (n : ℕ) : RoundLog G :=
  { rounds := (List.range n).map fun m => (sW t rH T δ i Δ (m + 1), ({ broadcast := γW t rH T δ i Δ (m + 1) } : View G)) }
def namedC : Party G → Option (PairStreams × PairStreams) := fun k => if k ∈ G.corrupt then some 0 else none
def hvW (n : ℕ) : View G :=
  { broadcast := γW t rH T δ i Δ (n + 1), priv := fun j => ⟨namedC, fun d _ => (pastW t rH T δ i Δ n).gives t (n + 1)
              (sW t rH T δ i Δ (n + 1)) d j, ∅⟩ }

theorem pastW_get {n m : ℕ} (hm : m < n) :
    (pastW t rH T δ i Δ n).rounds[m]? = some (sW t rH T δ i Δ (m + 1), ({ broadcast := γW t rH T δ i Δ (m + 1) } : View G)) := by
  simp [pastW, List.getElem?_map, List.getElem?_range hm]

variable {t rH T δ i Δ}

theorem pastW_gives {n : ℕ} (hn : 1 ≤ n) (b : Bool) (j : Party G) :
    (pastW t rH T δ i Δ n).gives t (n + 1) (sW t rH T δ i Δ (n + 1)) b j =
      dueM t (γW t rH T δ i Δ) (oW t rH T δ i Δ) i 11 Δ (n + 1) b j := by
  unfold dueM
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · exact congrFun (congrFun (Wit.gives_two _ _ _) b) j
  · have := (readsAlike G t (pastW t rH T δ i Δ n) (pastM t (γW t rH T δ i Δ) (oW t rH T δ i Δ) i 11 Δ) (n + 1)
      (sW t rH T δ i Δ (n + 1)) (saidM t (γW t rH T δ i Δ) (oW t rH T δ i Δ) i 11 Δ (n + 1)) (by omega)
      (fun _ k _ => ?_) (fun h4 => ?_) fun k _ => ⟨rfl, rfl⟩).2
    · exact congrFun (congrFun this b) j
    · rw [pastW_get t rH T δ i Δ (show 1 < n by omega)]; rfl
    · rw [pastW_get t rH T δ i Δ (show 2 < n by omega)]; rfl

variable (t rH T δ i Δ) in
structure MAlike (Vw : ℕ → View G) : Prop where
  r : ∀ n, (Vw n).broadcast = γW t rH T δ i Δ (n + 1)
  named : ∀ n j, ((Vw n).priv j).named = namedC
  bad : ∀ n j, ((Vw n).priv j).spoiled = ∅
  handed : ∀ n, 1 ≤ n → ∀ b j, ((Vw n).priv j).received b j = dueM t (γW t rH T δ i Δ) (oW t rH T δ i Δ) i 11 Δ (n + 1) b j

theorem hvW_alike : MAlike t rH T δ i Δ (hvW t rH T δ i Δ) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ hn b j => pastW_gives hn b j⟩

variable {Vw : ℕ → View G}

theorem MAlike.honest (hA : MAlike t rH T δ i Δ Vw) : HonestViews Vw :=
  ⟨hA.bad, fun n j k hk => by rw [hA.named]; simp [namedC, hk]⟩
end MoulinMajority.Packed.CoordinatorWitness.Show
