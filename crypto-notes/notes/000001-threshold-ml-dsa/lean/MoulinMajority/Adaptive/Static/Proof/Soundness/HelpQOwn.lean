-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.HelpQOwn`.
import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Adaptive.Static.Proof.Soundness.FamBump
import MoulinMajority.Adaptive.Static.Proof.Soundness.HelpQBlind
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan}

theorem Stop.blind_ownQ (hρ : Fitting ρ) {I : SessionId G} (hIt : I.1.Ok) (hk0 : I.1.slots = 0) (hn : I.1.receivers = ∅)
    {shift : Vals →ₗ[Twin] Table G} (hsh : Stop.ShiftOk I.1 false shift) {a' : PrepRun G} (ht : a'.transcript.task = I.1)
    (hC : a'.party ∉ G.corrupt) (hK : ∀ j ∈ a'.transcript.task.parties \ G.corrupt, j ≠ a'.party → a'.own.1.named j = none) (T : Table G) (δ : Kq) :
    Stop.BlindQ (ρ I.1) I.1 a'.party ((Stop.soloCrew I.1 (ρ I.1) a').holds T a'.party)
      ((Stop.soloCrew I.1 (ρ I.1) a').holds (T + shift (Stop.spike (ρ I.1) 3 (0, δ))) a'.party) := by
  set S := Stop.soloCrew I.1 (ρ I.1) a'
  set D := shift (Stop.spike (ρ I.1) 3 (0, δ))
  have hD : ∀ u, u ≠ .point false → u ≠ .deal false → ∀ i j, D i j u = 0 := fun u h1 h2 i j => hsh.1 _ i j u h1 h2
  have hkeys := fun u (h1 : u ≠ .point false) (h2 : u ≠ .deal false) j => Stop.holds_keys_off S T D (hD u h1 h2) a'.party j
  have hsub : I.1.dealers.toFinset ⊆ I.1.parties := fun j hj =>
    Stop.mem_old_of_seats hn (b := false) (by simpa [Task.holders] using hj)
  have hsub' : (I.1.holders false).toFinset ⊆ I.1.parties := fun j hj => Stop.mem_old_of_seats hn (List.mem_toFinset.1 hj)
  have hK' : ∀ j ∈ I.1.parties \ G.corrupt, j ≠ a'.party → a'.own.1.named j = none := ht ▸ hK
  have key := hsh.2 S rfl (hρ I.1 hIt hk0) (Stop.keyed_solo hK' hsub hsub') T (Stop.spike (ρ I.1) 3 (0, δ))
  refine ⟨fun j u h1 h2 => hkeys u h1 h2 j, hk0, rfl, rfl, fun b => ?_, ?_, fun n => ?_⟩
  · cases b
    · exact (key.1 a'.party hC).1
    · funext j
      simp only [Plan.entry, PartyState.curve, (hkeys (.point true) (by decide) (by decide) _).1,
        (hkeys (.deal true) (by decide) (by decide) _).1]
  · exact Stop.points_congr_keys (fun j => (hkeys (.point true) (by decide) (by decide) j).1)
      (fun j => (hkeys (.point true) (by decide) (by decide) j).2) (fun j => (hkeys (.deal true) (by decide) (by decide) j).2) rfl
  · by_cases hs : a'.party ∈ I.1.holders false
    · have hp : Plan.points I.1 (ρ I.1) a'.party (S.holds (T + D) a'.party) false =
          Plan.points I.1 (ρ I.1) a'.party (S.holds T a'.party) false +
            vanishing (I.1.land false) a'.party • cut (Plan.count I.1 (ρ I.1) false) (Stop.spike (ρ I.1) 3 (0, δ)) :=
        (key.1 a'.party hC).2 hs
      rw [hp]
      simp [cut, Stop.spike]
    · simp [Plan.points, hs]
end MoulinMajority.Adaptive
