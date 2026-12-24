import Ml87.Glaze.Game.Proof.Generated.SignsAfterKey
-- A copy of `Glaze.Game.Witness.OtherKey` at the constants of ML-DSA-87.
/-! # Control: a positive chance of signing does not show that the shares fit the key

The claims that Glaze signs with a positive chance follow one path, on a constant hash. Exact draws reach each nonce, so the second part of one
nonce can make up for any public key. The same network therefore signs with a positive chance when the shares are those of another key. Such
a claim shows that some run passes all steps. The claim that rests on the fit of shares and key is the rate of `Statement/Signing`, from a measured share. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest
open Finset hiding image

/-- The chance of a valid signature under the public key `k`, in the game of `Job.signs₃` after a set-up that hands out the deal `d` and the
pair keys `K` and publishes `k` in place of the key of `d`. -/
def Job.signsBeside {Γ : Setting} (J : Job Γ) (Qa Qs Qr : ℕ) (C : Finset (Party Γ.ρ)) (last : Party Γ.ρ) (k : Public) (d : Deal Γ.ρ)
    (K : Party Γ.ρ → Party Γ.ρ → B32) : ℝ := (world₃ Γ).env.Pr do
  let state (i) : (scheme₃ Γ).State := ((dealt k d K i, fun _ => none), 0, fun _ => none)
  let r ← (J.network₃ last ((k, d.estimate ∅), fun i => if i ∈ C then some (state i) else none)).serve (model₃ Γ Qa Qs Qr).answer
    ⟨⟨(k, d.estimate ∅), C.toList.map .corrupt⟩, state, {}⟩
  r.1.elim (pure False) (accepts (world₃ Γ).hash 75 k.pk J.M)
/-- **The shares of one key sign under each other key** with a positive chance: `Signs₃` with any vector `t` in place of the image of the deal. -/
def OtherKeySigns : Prop := ∀ (Γ : Setting) Qa Qs Qr C (J : Job Γ) last r, Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.R = .spec → Γ.Δ.Sound r → J.Fits Qa Qs → 0 < J.B →
  #J.S ≤ Qr → last ∈ J.S → last ∉ C → ∀ a : Rho × Mat, Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 a.2 →
  ∀ d ∈ (given (deal Γ.ρ) Γ.Δ.pass).support, ∀ t K, 0 < J.signsBeside Qa Qs Qr C last (a, t) d K

open Game.Run Prem Game.Path in
theorem Witness.otherKeySigns : OtherKeySigns := fun Γ Qa Qs Qr C J last _ row sized spec sound fits B cap hl good a even d hd t K => by
  obtain ⟨G, sup, σ, valid, m⟩ := Generated.After.signs_from (k := (a, t)) row sized spec fits cap B hl good even
    (sound.check d (given_passes (fun z => by simpa [z] using sound.rate) hd) J.S fits.1 fits.2.2.2.2) K
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 m
  have e₃ : (world₃ Γ).env = .random laws₃ :=
    congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl (.inl _)) => rfl | .inr (.inl (.inr _)) => rfl | .inr (.inr _) => rfl)
  rw [Job.signsBeside, e₃]
  refine ENNReal.toReal_pos (pos_of_fixed_random sup _ _ (mem_fixed_seq r ((Run.fixed_serve ..).symm ▸ hr) ?_)) (PMF.apply_ne_top _ _)
  rw [e, Option.elim_some]
  exact (congrArg (True ∈ ·.support) valid).mpr ((PMF.mem_support_pure_iff ..).2 rfl)

end Glaze.Game
