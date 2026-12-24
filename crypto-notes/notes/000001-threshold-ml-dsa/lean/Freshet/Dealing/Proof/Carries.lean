import Freshet.Dealing.Proof.CarriesReal
import Freshet.Dealing.Proof.CarriesLazy
import Freshet.Dealing.Proof.Counts
/-! # What the reduction carries (proofs of `VotesCarry`, `RestCarries` and `PassCarries`)

The steps of the proof of `Simulates` hold for each event that reads no holding and that related ends carry to a test of
the views game. -/
set_option exponentiation.threshold 600
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting}
theorem carried (hb : BadStep) (hG : G.Fit) {E : Ending G → Prop} {W : Test G} (h1 : RealLazy.Blind E)
    (h2 : LazyViews.Ends E W) (h3 : ∀ e, LazyViews.Sourced e.a e.s → E e → Nonempty (Fin G.U)) (𝒜 : Adversary G)
    (qh qm : ℕ) (hh : ∀ i, (𝒜 i).Calls Move.isHash qh) (hm : ∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) :
    chance 𝒜 E ≤ (tested (Views.step G.views) W (toViews 𝒜)).toReal + lossDeal G (qh + qm * G.perMove) := by
  have a := RealLazy.real_le_lazy hG.1 h1 𝒜
  have b := LazyViews.lazy_le_tested hG h2 h3 𝒜
  have c := hb G hG 𝒜 qh qm hh hm
  have e0 : ∀ n : ℕ, ((n : ℝ≥0∞) * (n * (1 / 2 ^ 512))).toReal = (n : ℝ) ^ 2 / 2 ^ 512 := fun n => by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
    ring
  have d := toReal_le_add (ne_top_of_le_ne_top ENNReal.one_ne_top (tested_le_one _ _ _))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)))
    (tested_naming W (playing 𝒜) _ (playingDraws G 𝒜 qh qm hh hm))
  rw [e0] at d
  have hK : G.K + 3 ≤ G.perMove := by
    have h0 : G.K ≤ G.V := Nat.le_mul_of_pos_right _ hG.1.2.2.2.2.2.2.2.1
    exact le_trans (by omega : _ ≤ G.V + G.K * G.D + 8) (Nat.le_mul_of_pos_left _ (by positivity))
  have hn : qh + (G.K + 3) * qm ≤ qh + qm * G.perMove := by rw [Nat.mul_comm]; gcongr
  have e : ((qh + (G.K + 3) * qm : ℕ) : ℝ) ^ 2 / 2 ^ 512 ≤ ((qh + qm * G.perMove : ℕ) : ℝ) ^ 2 / 2 ^ 512 := by gcongr
  unfold toViews
  linarith

theorem votesCarry_of (hb : BadStep) : VotesCarry := fun G hG 𝒜 qh qm hh hm => by
  have h := carried hb hG (fun _ _ _ _ _ _ e => e) LazyViews.ends_consented (fun _ _ ⟨κ, _⟩ => ⟨κ⟩) 𝒜 qh qm hh hm
  have e := congrArg ENNReal.toReal
    (tested_not (Views.step G.views) (fun ok s M => ok ∧ Views.fewFinal s M) (toViews 𝒜))
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (tested_le_one _ _ _))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (tested_le_one _ _ _)), ENNReal.toReal_one] at e
  rw [chance_eq_tested]
  linarith
theorem passCarries_of (hb : BadStep) : PassCarries := fun G hG 𝒜 qh qm hh hm => by
  rw [chance_eq_tested]
  exact carried hb hG (fun _ _ _ _ _ _ e => e) (LazyViews.ends_passed hG)
    (fun _ hs ⟨_, _, _, h⟩ => let ⟨κ, _⟩ := hs _ _ h; ⟨κ⟩) 𝒜 qh qm hh hm
theorem restCarries_of (hb : BadStep) : RestCarries := fun G hG 𝒜 qh qm hh hm => by
  rw [chance_eq_tested]
  exact carried hb hG (fun _ _ _ _ _ _ e => e) (LazyViews.ends_rest hG)
    (fun _ hs ⟨⟨_, _, _, h⟩, _⟩ => let ⟨κ, _⟩ := hs _ _ h; ⟨κ⟩) 𝒜 qh qm hh hm
end Freshet.Dealing
