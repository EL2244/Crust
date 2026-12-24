import Wrapped.Proof.Step
import Nunatak.Proof.StrongMask.OneCallFit
/-! # One attempt of the strong hybrid, for any preprocessing with the properties

As in the ordinary step of the generic core, but the test may read the signer's answer too, where the attempt shows an
accepted outcome. Where the attempt shows no accepted outcome, the test reads no answer, so a discarded answer of the signer
costs nothing here. The proof is the one for the two-of-three signer, on any preprocessing with the four properties. -/
noncomputable section
namespace Stateless
open Classical Finset Function Common.Regularity
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- **One attempt of the strong hybrid.** The true attempt and the probe on a uniform sample are at most the simulated
attempt and the probe on the true masks, up to Gyre's statistical term and `2^-299`, for every test of what the attempt
shows and of the signer's answer that reads the answer only where the attempt shows an accepted outcome. -/
theorem Wrapped.Prep.strongStep (P : Wrapped.Prep) (hm : P.Masks) (hu : P.Uniform) (hf : P.Fit) (hr : P.Rare)
    (H : Bytes → Out) (L : ℕ) (a : Rho × Mat) (s : Pair) (k : P.Kn) (g : P.Pub) (x : P.Arg) (msg : Bytes)
    (ψ : (P.View × Option P.Rel) × Option Sig → ℝ≥0∞) (hs : Gyre.Online.Short s) (hL : 6 ≤ L) (hψ : ∀ z, ψ z ≤ 1)
    (hnone : ∀ v σ, ψ ((v, none), some σ) = ψ ((v, none), none)) :
    let mu := Gyre.Online.muOf H (PK.of a (image a.2 s)) msg
    mean (P.real H a.2 s k g x mu) ψ + mean (unif (Vec 6 Fq)) (fun b =>
        mean (law (P.probe H a.2 s k g x mu b : Gyre.Online.Closed _)) fun r => ψ (r.1, none)) ≤
      mean (law (P.simulated H L a.2 (image a.2 s) k g x (Stock.sign (fixedHash H) 55 L a s msg) mu :
          Gyre.Online.Closed _)) ψ +
        mean P.masks (fun e => mean (law (P.probe H a.2 s k g x mu (image a.2 e) : Gyre.Online.Closed _))
          fun r => ψ (r.1, none)) + .ofReal (Gyre.Online.stepLoss a.2) := by
  intro mu
  have hflat : mean (unif (Vec 6 Fq)) (fun b =>
      mean (law (P.probe H a.2 s k g x mu b : Gyre.Online.Closed _)) fun r => ψ (r.1, none)) =
        mean (law (P.failing H k g (image a.2 s) mu 128 : Gyre.Online.Closed _)) fun v => ψ ((v, none), none) :=
    P.flat_eq H (fun z => ψ (z.1, none)) hu a.2 s 0 k g x msg mu
  have htrue : mean P.masks (fun e => mean (law (P.probe H a.2 s k g x mu (image a.2 e) : Gyre.Online.Closed _))
      fun r => ψ (r.1, none)) =
        Gyre.Online.acceptedBy (P.real H a.2 s k g x mu) (fun _ => 1) *
            mean (law (P.failing H k g (image a.2 s) mu 127 : Gyre.Online.Closed _)) (fun v => ψ ((v, none), none)) +
          mean (P.real H a.2 s k g x mu) (fun r => if r.2.isSome then 0 else ψ (r.1, none)) :=
    P.true_eq H (fun z => ψ (z.1, none)) hm a.2 s 0 k g x msg mu
  have hsim : mean (law (P.simulated H L a.2 (image a.2 s) k g x (Stock.sign (fixedHash H) 55 L a s msg) mu :
      Gyre.Online.Closed _)) ψ =
        mean (Gyre.Online.callOnce H L a.2 s mu (fun σ => sample (P.fit H a.2 (image a.2 s) k g x σ))
          ((·, none) <$> P.failing H k g (image a.2 s) mu 128)) ψ :=
    congrArg (fun p => mean p ψ) (P.law_simulated H L a s k g x msg)
  rw [hflat, htrue, hsim]
  set att := P.real H a.2 s k g x mu
  set fitK : Sig → Gyre.Online.Closed (Option (P.View × Option P.Rel)) := fun σ => sample (P.fit H a.2 (image a.2 s) k g x σ)
  set fail : Gyre.Online.Closed (P.View × Option P.Rel) := (·, none) <$> P.failing H k g (image a.2 s) mu 128
  set Y := mean (law (P.failing H k g (image a.2 s) mu 128 : Gyre.Online.Closed _)) fun v => ψ ((v, none), none)
  set Y' := mean (law (P.failing H k g (image a.2 s) mu 127 : Gyre.Online.Closed _)) fun v => ψ ((v, none), none)
  set P1 := Gyre.Online.acceptedBy att fun _ => 1
  set rej := mean att fun r => if r.2.isSome then 0 else ψ (r.1, none)
  have mass (x' : P.View × Option P.Rel) (σ : Sig) : att (x', some σ) =
      .ofReal Gyre.Online.kappa * (Gyre.Online.pass H a.2 s mu (some σ) * law (fitK σ) (some x')) := by
    rw [hf H a.2 s k g x mu x' σ hs.1 hs.2, Gyre.Online.law_sample]; rfl
  have hc := Nunatak.oneCallFit H L a.2 s mu fitK fail att ψ
    (fun z _ => if z.2.isSome then (1 : ℝ≥0∞) else 0) 0 hs hL mass hψ (fun z σ => ?_) ?_
  rotate_left
  · rcases z with ⟨v, _ | rel⟩
    · simp only [Option.isSome_none, Bool.false_eq_true, if_false, add_zero]
      exact le_of_eq (hnone v σ).symm
    · simp only [Option.isSome_some, if_true]
      exact (hψ _).trans le_add_self
  · refine le_of_eq (ENNReal.tsum_eq_zero.2 fun σ => ?_)
    rw [Gyre.Online.law_map, mean_map]
    simp
  have hfail : mean (law fail) (fun z => ψ (z, none)) = Y := by
    rw [Gyre.Online.law_map, mean_map]
  rw [hfail, zero_mul, add_zero] at hc
  set C := mean (Gyre.Online.callOnce H L a.2 s mu fitK fail) ψ
  have hsplit : mean att ψ = Gyre.Online.acceptedBy att ψ + rej := by
    rw [Gyre.Online.acceptedBy, ← mean_add]
    refine congrArg _ (funext fun r => ?_)
    rcases r with ⟨z, _ | σ⟩ <;> simp
  have hP1 : P1 ≤ 1 := mean_le_one _ fun r => by split_ifs <;> simp
  have hY : Y = (1 - P1) * Y + P1 * Y := by rw [← add_mul, tsub_add_cancel_of_le hP1, one_mul]
  have hnear : Y ≤ Y' + 2⁻¹ ^ 300 := P.failNear H k g (image a.2 s) mu hr fun v => hψ _
  have hf0 : 0 ≤ fine a.2 := by
    have := Gyre.Online.gapHolds H a.2 s mu hs
    linarith [abs_nonneg (Gyre.Online.signRate H a.2 s mu - Gyre.Online.simRate H (image a.2 s) mu)]
  have hl := Wrapped.stepLoss_le a.2 hf0
  calc mean att ψ + Y = (Gyre.Online.acceptedBy att ψ + (1 - P1) * Y) + rej + P1 * Y := by
        rw [hsplit]; conv_lhs => rw [hY]
        ring
    _ ≤ (C + .ofReal (min 1 (7 / 4 * fine a.2) + 1 / 2 ^ 300)) + rej + P1 * (Y' + 2⁻¹ ^ 300) :=
        add_le_add (add_le_add hc le_rfl) (mul_le_mul' le_rfl hnear)
    _ ≤ (C + .ofReal (min 1 (7 / 4 * fine a.2) + 1 / 2 ^ 300)) + rej + (P1 * Y' + 2⁻¹ ^ 300) := by
        rw [mul_add]
        exact add_le_add le_rfl (add_le_add le_rfl (mul_le_of_le_one_left' hP1))
    _ = C + (P1 * Y' + rej) + (.ofReal (min 1 (7 / 4 * fine a.2) + 1 / 2 ^ 300) + 2⁻¹ ^ 300) := by ring
    _ ≤ C + (P1 * Y' + rej) + .ofReal (Gyre.Online.stepLoss a.2) := add_le_add le_rfl hl

end Stateless
