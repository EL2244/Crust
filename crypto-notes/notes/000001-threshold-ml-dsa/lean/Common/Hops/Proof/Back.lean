import Common.Hops.Statement.Back
import Common.Hops.Proof.PassTop
import Common.Hops.Proof.PassMeets
import Quantum.Witness.HideControls
/-! # The way back in the game Hide: proofs -/
noncomputable section
namespace Common.Hop.Pass
open Classical

theorem backPasses : BackPasses := by
  rintro I Q α I' Q' α' R R' L o o' c A v n₀ h ⟨s₀⟩ u hv k n μ hμ Q'' X R'' Y W f
  have e : W.run (framed (L.run A)) = ((relay L s₀).comp W).run (framed A) := by rw [run_comp, run_relay]
  rw [e]; exact hv (c k) (n + k * n₀) μ hμ Q'' X R'' Y _ (fits_layer s₀ h u W f)
theorem backMeets : BackMeets := by
  intro I Q α R o
  refine ⟨fun A q h k n μ _ Q' X R' Y W f Z V C out ok _ hid => ?_, fun A q d h hA k n μ _ Q' X R' Y W f => ?_⟩
  · have c := relayed.1 _ _ _ _ _ W _ _ _ _ k n q f (relayed.2 _ _ _ _ A o q h)
    have b := Hide.countedHidden _ _ _ _ _ _ _ C _ out _ μ ok hid c
    refine chains.1 _ _ _ ?_
    have := (abs_le.1 b).1
    simp only [Gains.counted]; push_cast at this; linarith
  · obtain ⟨⟨-, -, -, -, fr, -⟩, -⟩ := Quantum.allClaims
    obtain ⟨e, caps⟩ := fr _ _ _ _ A o 1 q d h
    rw [← e] at f ⊢
    simpa [Gains.quantum] using Quantum.Hiding.returnsBy _ _ _ _ _ 1 q d h k n μ (caps hA) Q' X R' Y W f
theorem backHides : BackHides := by
  intro Q X R Y B v n μ hμ hB looks
  have e : (fun c : Hide.Call Q X => (!c matches .send _) && !(c matches .ask _)) = (· matches .look _) := by
    funext c; cases c <;> rfl
  have := hB 1 n μ hμ _ _ _ _ (unframe _) (fits_unframe (fun _ h => h) (e ▸ looks))
  rwa [run_unframe] at this
end Common.Hop.Pass
