import Rime.BoundSessions.Proof.Game.Base.ClosedLayers
import Rime.BoundSessions.Proof.Identity.Game.BaseTop
import Rime.Proof.Identity.Game.Closed
open Rime.BoundSessions.Identity
namespace Rime.BoundSessions.Identity
export Rime.Identity (hedged)
end Rime.BoundSessions.Identity
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit HonestParty Hop calls)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Model.Closed
export Rime.Model.Closed (Lin eps)
end Rime.BoundSessions.Model.Closed
namespace Rime.BoundSessions.Model.Identity
export Rime.Model.Identity (Rarely euf_le_one price_le)
end Rime.BoundSessions.Model.Identity
namespace Rime.BoundSessions.Bound
export Rime.Bound (Fit)
end Rime.BoundSessions.Bound
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.BoundSessions.Model.Identity
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Bound Rime.BoundSessions.Keygen Rime.BoundSessions.Identity Rime.BoundSessions Rime.BoundSessions.Model.Closed

theorem keys_le (H : Identity.Hop) {G : Setting} {T : Signer G} {C' ld w N Q δ d f} {v : Gains} (fit : Keygen.Fit T C' ld w)
    (cap : G.W.qRun ≤ 2 ^ 64) (u : Rarely G.W.identity δ) (L : Lin v f) (lo : 2 ^ 86 ≤ Q) (hf : f 1 (calls G w N) ≤ Q)
    {B : Attacker T} (b : v.Bounds Call.isOra B) (n : Sends Call.isOra B N) (h : Hedged B) :
    ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run B)) ≤
      ∑ i, hedged G.W.identity (forger T i d B) + G.n * ((N + 4) * δ + (1 + G.W.qRun / 2 ^ 22) * eps Q) := by
  have ε : 0 ≤ eps Q := by unfold eps; positivity
  have δ0 := u.1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (N + 4) * δ + (1 + G.W.qRun / 2 ^ 22) * eps Q := ⟨_, rfl⟩
  have c0 : eps Q ≤ c := by
    have : 0 ≤ (N + 4 : ℝ) * δ := by positivity
    have : 0 ≤ (G.W.qRun / 2 ^ 22 : ℝ) * eps Q := by positivity
    rw [hc]; linarith
  have card : (Fintype.card (HonestParty G) : ℝ) ≤ G.n := by exact_mod_cast (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le
  rw [← hc]
  refine le_trans (sum_le_sum (g := fun i => hedged G.W.identity (forger T i d B) + c) fun i _ => ?_) ?_
  · have x0 : 0 ≤ hedged G.W.identity (forger T i d B) := ENNReal.toReal_nonneg
    by_cases hQ : Q ≤ 2 ^ 256
    · exact hc ▸ (H G T C' ld w B v N δ d fit b n h u.1 u.2 i).trans (price_le ⟨lo, hQ⟩ L cap hf u.1 x0)
    · have : (2 : ℝ) ^ 256 ≤ Q := by exact_mod_cast (not_le.1 hQ).le
      have : 1 ≤ eps Q := by unfold eps; linarith only [this]
      linarith only [euf_le_one G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run B)), x0, c0, this]
  · rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right card (ε.trans c0))
theorem both_keys (H : Identity.Hop) {G : Setting} {T : Signer G} {C' ld w N Q δ d f x} {v : Gains} (fit : Keygen.Fit T C' ld w)
    (cap : G.W.qRun ≤ 2 ^ 64) (u : Rarely G.W.identity δ) (L : Lin v f) (lo : 2 ^ 86 ≤ Q) (hf : f 1 (calls G w (2 * N)) ≤ Q)
    {B : Attacker T} (b : v.Bounds Call.isOra B) (n : Sends Call.isOra B (2 * N)) (h : Hedged B)
    (k : ∑ i, hedged G.W.identity (forger T i d B) + ∑ i, hedged G.W.identity (forger T i d ((Whole.toRec T).run B)) ≤ x) :
    ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run B)) +
      ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run ((Whole.toRec T).run B))) ≤
      x + 2 * G.n * ((2 * N + 4) * δ + (1 + G.W.qRun / 2 ^ 22) * eps Q) := by
  have a := keys_le (d := d) H fit cap u L lo hf b n h
  have a' := keys_le (d := d) H fit cap u L lo hf (rec_pass b n).1 (rec_pass b n).2 (rec_hedged h)
  push_cast at a a'
  linarith only [a, a', k]
end Rime.BoundSessions.Model.Identity
