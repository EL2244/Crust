import Nunatak.Proof.StrongMask.Last
import Nunatak.Proof.StrongMask.OneCallFit
/-! # One attempt of the strong hybrid

As in the ordinary form, but the rest of the run may read the signer's answer too, through the log and through the test
that the forgery is not the attempt's own triple. Where the attempt shows no accepted outcome, the rest reads no answer,
so a discarded answer of the signer costs nothing here. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- What the rest of a strong run reads of an attempt's result: what it shows, the signer's answer or the signature, and
whether opening it stops the run. -/
def keyS (r : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool) : (Shown × Option Sig) × Bool :=
  (r.2.2.1, r.2.2.2)

/-- One attempt of the strong hybrid. -/
def StrongStep : Prop := ∀ (H : Bytes → Out) (L : ℕ) (a : Rho × Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (msg : Bytes) (τ : ℕ) (ψ : (Shown × Option Sig) × Bool → ℝ≥0∞), Gyre.Online.Short s →
    6 ≤ L → (∀ z, ψ z ≤ 1) → (∀ v σ b, ψ (((v, none), some σ), b) = ψ (((v, none), none), b)) →
  let mu := Gyre.Online.muOf H (PK.of a (image a.2 s)) msg
  let onF (F : Body) := mean (law (lazy F τ J X none P msg mu)) fun r => ψ (keyS r)
  onF (realBody H a.2 s) + mean (unif (Vec 6 Fq)) (fun b => onF (probeBody H true a.2 s b)) ≤
    onF (simBody H L a s) + mean maskKey (fun e => onF (probeBody H true a.2 s (image a.2 e))) +
      .ofReal (Gyre.Online.stepLoss a.2)

theorem realS_eq (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece)
    (j : ℕ) (prev : Option ℕ) (msg mu : Bytes) (ψ : (Shown × Option Sig) × Bool → ℝ≥0∞) :
    mean (law (lazy (realBody H A s) j J X prev P msg mu)) (fun r => ψ (keyS r)) =
      mean (law (attempt (fixedHash H) A s J X (gOf X) P mu)) fun r => ψ (r, false) := by
  rw [law_lazy, attempt, Gyre.Online.law_bind, Gyre.Online.law_sample, mean_bind, mean_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [realBody, Gyre.Online.law_bind, Gyre.Online.law_sample, Gyre.Online.law_bind, Gyre.Online.law_sample, mean_bind,
    mean_bind]
  refine congrArg _ (funext fun p => ?_)
  rw [Gyre.Online.law_bind, mean_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [Gyre.Online.law_pure, mean_pure]
  rfl

theorem simS_eq (H : Bytes → Out) (L : ℕ) (a : Rho × Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (j : ℕ) (prev : Option ℕ) (msg : Bytes) (ψ : (Shown × Option Sig) × Bool → ℝ≥0∞) :
    mean (law (lazy (simBody H L a s) j J X prev P msg (Gyre.Online.muOf H (PK.of a (image a.2 s)) msg)))
        (fun r => ψ (keyS r)) =
      mean (Gyre.Online.callOnce H L a.2 s (Gyre.Online.muOf H (PK.of a (image a.2 s)) msg)
        (fit (fixedHash H) a.2 (image a.2 s) J X (gOf X) P)
        ((·, none) <$> failing (fixedHash H) (image a.2 s) (Gyre.Online.muOf H (PK.of a (image a.2 s)) msg) 128))
        fun r => ψ (r, false) := by
  rw [law_lazy, mean_bind]
  refine (mean_congr _ fun x hx => ?_).trans (mean_const _ _)
  rw [simBody, Gyre.Online.law_bind, mean_bind, simulated_update _ _ _ _ _ _ _ _ _ _ (redrawn_passes hx)]
  refine congrArg _ (funext fun r => ?_)
  rw [Gyre.Online.law_pure, mean_pure]
  rfl

/-- A probe shows no signature, so the rest reads only what it shows. -/
theorem probeS_eq (H : Bytes → Out) (A : Mat) (s : Pair) (b : Vec 6 Fq) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (j : ℕ) (prev : Option ℕ) (msg mu : Bytes) (ψ : (Shown × Option Sig) × Bool → ℝ≥0∞) :
    mean (law (lazy (probeBody H true A s b) j J X prev P msg mu)) (fun r => ψ (keyS r)) =
      mean (law (lazy (probeBody H true A s b) j J X prev P msg mu)) (fun r => ψ (((key r).1, none), (key r).2)) := by
  rw [law_lazy, mean_bind, mean_bind]
  refine congrArg _ (funext fun x => ?_)
  simp only [probeBody, Gyre.Online.law_map, mean_map, keyS, key]
  rw [mean_probe_true, mean_probe_true]

theorem strongStep (ho : OneLaw) (hu : UniformView) : StrongStep := by
  intro H L a s J X P msg τ ψ hs hL hψ hnone
  dsimp only
  set ψ' : Shown × Bool → ℝ≥0∞ := fun z => ψ ((z.1, none), z.2) with hψ'
  simp only [probeS_eq]
  rw [realS_eq, flat_eq hu _ _ _ _ _ _ _ _ _ _ ψ', simS_eq, true_eq _ _ _ _ _ _ _ _ _ _ ψ']
  set mu := Gyre.Online.muOf H (PK.of a (image a.2 s)) msg
  set att := law (attempt (fixedHash H) a.2 s J X (gOf X) P mu)
  set φ : Shown × Option Sig → ℝ≥0∞ := fun r => ψ (r, false) with hφ
  set Y := mean (law (failing (fixedHash H) (image a.2 s) mu 128)) fun v => ψ' ((v, none), false)
  set Y' := mean (law (failing (fixedHash H) (image a.2 s) mu 127)) fun v => ψ' ((v, none), false)
  set P1 := Gyre.Online.acceptedBy att fun _ => 1
  set rej := mean att fun r => if r.2.isSome then 0 else ψ' (r.1, false)
  have hc := oneCallFit H L a.2 s mu (fit (fixedHash H) a.2 (image a.2 s) J X (gOf X) P)
    ((·, none) <$> failing (fixedHash H) (image a.2 s) mu 128) att φ (fun x _ => if x.2.isSome then 1 else 0) 0 hs hL
    (mass_of_oneLaw ho H a.2 s J X P mu hs) (fun r => hψ _) (fun x σ => ?_) ?_
  rotate_left
  · rcases x with ⟨v, _ | rel⟩
    · simp only [hφ, Option.isSome_none, Bool.false_eq_true, if_false, add_zero]
      exact le_of_eq (hnone v σ false).symm
    · simp only [Option.isSome_some, if_true]
      exact (hψ _).trans le_add_self
  · refine le_of_eq ?_
    refine ENNReal.tsum_eq_zero.2 fun σ => ?_
    rw [Gyre.Online.law_map, mean_map]
    simp
  have hfail : mean (law ((·, none) <$> failing (fixedHash H) (image a.2 s) mu 128 : Closed Shown)) (fun x => φ (x, none)) = Y := by
    rw [Gyre.Online.law_map, mean_map]
  rw [hfail, zero_mul, add_zero] at hc
  set C := mean (Gyre.Online.callOnce H L a.2 s mu (fit (fixedHash H) a.2 (image a.2 s) J X (gOf X) P)
    ((·, none) <$> failing (fixedHash H) (image a.2 s) mu 128)) φ
  have hsplit : mean att φ = Gyre.Online.acceptedBy att φ + rej := by
    rw [Gyre.Online.acceptedBy, ← mean_add]
    refine congrArg _ (funext fun r => ?_)
    rcases r with ⟨x, _ | σ⟩
    · simp [hφ, hψ']
    · simp
  have hP1 : P1 ≤ 1 := mean_le_one _ fun r => by split_ifs <;> simp
  have hY : Y = (1 - P1) * Y + P1 * Y := by rw [← add_mul, tsub_add_cancel_of_le hP1, one_mul]
  have hnear : Y ≤ Y' + 2⁻¹ ^ 300 := failNearG H (image a.2 s) mu fun v => hψ _
  have hf0 : 0 ≤ fine a.2 := by
    have := Gyre.Online.gapHolds H a.2 s mu hs
    linarith [abs_nonneg (Gyre.Online.signRate H a.2 s mu - Gyre.Online.simRate H (image a.2 s) mu)]
  have hl := loss_le a.2 hf0
  calc mean att φ + Y = (Gyre.Online.acceptedBy att φ + (1 - P1) * Y) + rej + P1 * Y := by
        rw [hsplit]; conv_lhs => rw [hY]
        ring
    _ ≤ (C + .ofReal (min 1 (7 / 4 * fine a.2) + 1 / 2 ^ 300)) + rej + P1 * (Y' + 2⁻¹ ^ 300) :=
        add_le_add (add_le_add hc le_rfl) (mul_le_mul' le_rfl hnear)
    _ ≤ (C + .ofReal (min 1 (7 / 4 * fine a.2) + 1 / 2 ^ 300)) + rej + (P1 * Y' + 2⁻¹ ^ 300) := by
        rw [mul_add]
        exact add_le_add le_rfl (add_le_add le_rfl (mul_le_of_le_one_left' hP1))
    _ = C + (P1 * Y' + rej) + (.ofReal (min 1 (7 / 4 * fine a.2) + 1 / 2 ^ 300) + 2⁻¹ ^ 300) := by ring
    _ ≤ C + (P1 * Y' + rej) + .ofReal (Gyre.Online.stepLoss a.2) := add_le_add le_rfl hl

end Nunatak
