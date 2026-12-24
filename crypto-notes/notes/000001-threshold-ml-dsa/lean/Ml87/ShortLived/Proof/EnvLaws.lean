import Ml87.ShortLived.Proof.EnvSteps
import Ml87.ShortLived.Proof.Laws
-- A copy of `ShortLived.Proof.EnvLaws` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Exact Gaussians in the game of `Env` with set points

As in `ShortLived.Proof.Laws`: one share and at most one nonce for each slot. A write draws nothing. -/
noncomputable section
namespace ShortLived.Env.Steps
open Common Classical Finset Function ShortLived.Steps ShortLived.Plan
open scoped ENNReal
variable {S : Signer} {W : Widths} {share nonce : PMF Pair}

theorem below_stepE {κ : ℝ≥0∞} (hn : RatioLe κ S.nonce nonce) (a : Rho × Mat) (x : Env.Move S.X S.Off)
    (g : Setting S) (F : x.Reply × Setting S → Prg Prop) (F' : x.Reply × Setting (resampled S share nonce) → Prg Prop)
    (c : ∀ r g', Below (κ ^ freeSlots g') (F (r, g')) (F' (r, restate share nonce g'))) :
    Below (κ ^ freeSlots g) (setStepE S a x g >>= F) (setStepE (resampled S share nonce) a x (restate share nonce g) >>= F') := by
  cases x with
  | core m => exact below_step hn a m g F F' c
  | program x v => exact c () ⟨g.st, write x v g.table⟩

theorem laws : Laws := fun S W eS μ fit α fin 𝒜 => by
  have h0 : 0 ≤ 1 + eS := by linarith [fit.widths.1]
  refine pr_of_below (pow_nonneg h0 _) ?_
  rw [ENNReal.ofReal_pow h0, pow_succ']
  refine Below.right _ fun a => Below.sample fit.share fun s => ?_
  have := below_serve (κ := .ofReal (1 + eS)) (restate (gauss₂ W.s1 W.s2) (gauss₂ W.y1 W.y2)) freeSlots (below_stepE fit.nonce a)
    (fin := fun r => (fin r.1 r.2.st.t (Env.digests r.2.st.sessions)).via (look r.2.table))
    (fin' := fun r => (fin r.1 r.2.st.t (Env.digests r.2.st.sessions)).via (look r.2.table))
    (fun _ _ => Below.of_eq rfl (one_le_pow₀ fit.share.one_le)) (𝒜 a) ⟨⟨s, none, 0, fun _ => none⟩, fun _ => none⟩
  simp only [freeSlots, filter_true, card_range] at this
  exact this
end ShortLived.Env.Steps
