import ExactSeeds.Proof.ReduceSimGo
import ExactSeeds.Proof.ReduceSimSpoil
import ExactSeeds.Proof.ReduceSimMark
import ExactSeeds.Proof.ReduceSimLow
import ExactSeeds.Proof.ReduceSimRelease
/-! # The simulator and the online game give the answers of the nonces -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
variable {X : Ctx}

theorem simStep (ok : X.Ok) (e : Rho → Mat) : ∀ x, SimStep X e x
  | .go b r z named => simStep_go e b r z named
  | .spoil b r => simStep_spoil e b r
  | .settle a msg => simStep_settle e a msg
  | .shift a side c δ => simStep_shift e a side c δ
  | .mark a side w c v => simStep_mark e a side w c v
  | .low a g w c P => simStep_low ok e a g w c P
  | .release a c => simStep_release ok e a c

theorem toSim_of (hK : Orderly) : ToSim := fun _ e ok =>
  under_of_coupled hK SimRel₂ simRel_empty fun x L s t w al R => simStep ok e x L s t w al R

theorem simStable_of (_hK : Orderly) : SimStable := fun X e ok => by
  refine ⟨fun L t => ∃ s, SimRel₂ L s t, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨(0, fun _ => none), simRel_empty⟩,
    fun L t _ ⟨_, R⟩ => R.log⟩
  · rintro x L t w al ⟨s, R⟩ r hr
    obtain ⟨r₀, q, R'⟩ := coupled_right (simStep ok e x L s t w al R) r hr
    exact ⟨r₀.2, q ▸ R'⟩
  · rintro L t a m w - ⟨s, R⟩ h
    exact (R.top a m w h).1
  · rintro L t a side c δ v - ⟨s, R⟩ h
    have q : t.1.shifted a side = some (v, δ) := by rw [R.shifted, h]; rfl
    simp only [simValues, q, lawWith_pure]
  · rintro L t a side w c v φ - ⟨s, R⟩ h
    have q : t.1.marked a side = some φ := by rw [R.marked, h]; rfl
    simp only [simValues, q, lawWith_pure]
  · rintro L t a g w c P - ⟨s, R⟩ - r hr k V h
    obtain ⟨p, q, e⟩ := R.shown a k V h
    simp only [simValues, q, lawWith_pure, PMF.mem_support_pure_iff] at hr
    rw [hr]; exact e
  · rintro L t a g m w V mm - ⟨s, R⟩ h1 h2 h3
    exact R.whole a g m w V mm h2 h1 h3
  · rintro L t a m w z - ⟨s, R⟩ - h
    have q : t.1.response a = some z := (R.response a).trans h
    simp only [simValues, q, lawWith_pure]
end ExactSeeds.Proof.Reduce
