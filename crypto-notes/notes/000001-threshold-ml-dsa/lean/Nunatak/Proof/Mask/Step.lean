import Nunatak.Proof.Mask.Defer
import Common.Tools.Given
import Nunatak.Proof.Rare
/-! # One attempt of the hybrid

At one attempt whose hidden nonce piece is drawn when its message comes, the true attempt and the probe on a uniform
sample are compared with the simulated attempt and the probe on the true masks, as in Gyre's step. The true attempt's
accepted outcomes are stock passes that fit (`OneLaw`), so Gyre's one call of the stock signer shows them with their law. The
probe on a uniform sample shows a uniform view in place of a rejected one (`UniformView`), and then the first failing
view among 128, which the simulated attempt shows when it has no signature. The probe on the true masks shows the rejected
outcomes as they are and the first failing view among 127 in place of an accepted one; a uniform view passes with chance
under `157/1000`, so the two failing views are within `2^-300` of each other. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common.Regularity
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-! ## Draws of a hidden piece, and what does not read it -/

theorem redrawn_passes {J : Piece} {X : Piece → NoncePiece} {x : NoncePiece} (hx : x ∈ (redrawn J X).support) :
    gOf (update X J x) = gOf X :=
  given_passes (event_ne_zero_iff.2 ⟨X J, by simp, PMF.mem_support_uniformOfFintype _⟩) hx

theorem fit_update {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (A : Mat) (t : Vec 6 Fq) (J : Piece)
    (X : Piece → NoncePiece) (x : NoncePiece) (g : Vec 5 (ZMod 8)) (P : Piece → AttemptPiece) :
    fit hash A t J (update X J x) g P = fit hash A t J X g P := by
  have e : ∀ u, update (fun K => dither (update X J x K)) J u = update (fun K => dither (X K)) J u := fun u => by
    funext K; by_cases h : K = J
    · subst h; simp
    · simp [update_apply, h]
  funext σ
  simp only [fit, e]

theorem simulated_update {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (L : ℕ) (A : Mat) (t : Vec 6 Fq)
    (J : Piece) (X : Piece → NoncePiece) (x : NoncePiece) (P : Piece → AttemptPiece) (signer : Prog Q R (Option Sig))
    (mu : Bytes) (hx : gOf (update X J x) = gOf X) :
    simulated hash L A t J (update X J x) P signer mu = simulated hash L A t J X P signer mu := by
  simp only [simulated, hx, fit_update]

/-! ## The four answers at one attempt -/

theorem challengeOf_fixedG (H : Bytes → Out) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    challengeOf (fixedHash H) mu w1 = pure (ctOf H mu w1, cOf H mu w1) := rfl

/-- The true answer, once its hidden nonce piece is drawn, is the attempt. -/
theorem real_eq (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece)
    (j : ℕ) (prev : Option ℕ) (msg mu : Bytes) (ψ : Shown × Bool → ℝ≥0∞) :
    mean (law (lazy (realBody H A s) j J X prev P msg mu)) (fun r => ψ (key r)) =
      mean (law (attempt (fixedHash H) A s J X (gOf X) P mu)) fun r => ψ (r.1, false) := by
  rw [law_lazy, attempt, Gyre.Online.law_bind, Gyre.Online.law_sample, mean_bind, mean_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [realBody, Gyre.Online.law_bind, Gyre.Online.law_sample, Gyre.Online.law_bind, Gyre.Online.law_sample, mean_bind,
    mean_bind]
  refine congrArg _ (funext fun p => ?_)
  rw [Gyre.Online.law_bind, mean_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [Gyre.Online.law_pure, mean_pure]
  rfl

/-- The simulated answer does not read its hidden nonce piece, and is Gyre's one call of the stock signer. -/
theorem sim_eq (H : Bytes → Out) (L : ℕ) (a : Rho × Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (j : ℕ) (prev : Option ℕ) (msg : Bytes) (ψ : Shown × Bool → ℝ≥0∞) :
    mean (law (lazy (simBody H L a s) j J X prev P msg (Gyre.Online.muOf H (PK.of a (image a.2 s)) msg)))
        (fun r => ψ (key r)) =
      mean (Gyre.Online.callOnce H L a.2 s (Gyre.Online.muOf H (PK.of a (image a.2 s)) msg)
        (fit (fixedHash H) a.2 (image a.2 s) J X (gOf X) P)
        ((·, none) <$> failing (fixedHash H) (image a.2 s) (Gyre.Online.muOf H (PK.of a (image a.2 s)) msg) 128))
        fun r => ψ (r.1, false) := by
  rw [law_lazy, mean_bind]
  refine (mean_congr _ fun x hx => ?_).trans (mean_const _ _)
  rw [simBody, Gyre.Online.law_bind, mean_bind, simulated_update _ _ _ _ _ _ _ _ _ _ (redrawn_passes hx)]
  refine congrArg _ (funext fun r => ?_)
  rw [Gyre.Online.law_pure, mean_pure]
  rfl

/-! ## Failing views -/

/-- A uniform view, replaced by the first failing one among `n` if it passes, is the first failing one among `n + 1`. -/
theorem failStepG (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) (n : ℕ) :
    ((unif View).bind fun v => if Passes t (cOf H mu v.1) v then law (failing (fixedHash H) t mu n) else PMF.pure v) =
      law (failing (fixedHash H) t mu (n + 1)) := by
  rw [failing, failing, firstSome, Gyre.Online.law_map, Gyre.Online.law_map, Gyre.Online.law_bind,
    Gyre.Online.law_bind, Gyre.Online.law_sample, PMF.bind_bind, PMF.map_bind]
  refine congrArg _ (funext fun v => ?_)
  simp only [challengeOf_fixedG, pure_bind, Gyre.Online.law_pure, PMF.pure_bind]
  split_ifs
  · rfl
  · simp only [Option.elim_some, Gyre.Online.law_pure, PMF.pure_map, Option.getD_some]

/-- The chance that a uniform view passes, with its challenge from its high bits. -/
def viewRateG (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) : ℝ≥0∞ :=
  mean (unif View) fun v => ind (Passes t (cOf H mu v.1) v)

theorem failing_succG (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) (φ : View → ℝ≥0∞) (n : ℕ) :
    mean (law (failing (fixedHash H) t mu (n + 1))) φ =
      mean (unif View) fun v => if Passes t (cOf H mu v.1) v then mean (law (failing (fixedHash H) t mu n)) φ else φ v := by
  rw [← failStepG, mean_bind]
  refine congrArg _ (funext fun v => ?_)
  split_ifs
  · rfl
  · exact mean_pure _ _

theorem failing_nearG (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) {φ : View → ℝ≥0∞} (hφ : ∀ v, φ v ≤ 1) (n : ℕ) :
    mean (law (failing (fixedHash H) t mu (n + 1))) φ ≤
      mean (law (failing (fixedHash H) t mu n)) φ + viewRateG H t mu ^ n := by
  induction n with
  | zero => exact (mean_le_one _ hφ).trans (by rw [pow_zero]; exact le_add_self)
  | succ n ih =>
    rw [pow_succ']
    generalize viewRateG H t mu ^ n = e at ih ⊢
    rw [failing_succG H t mu φ (n + 1)]
    conv_rhs => rw [failing_succG H t mu φ n, viewRateG, ← mean_mul_const, ← mean_add]
    refine mean_mono _ fun v _ => ?_
    split_ifs with h
    · rw [ind_pos h, one_mul]; exact ih
    · exact le_self_add

/-- An attempt piece's dither is uniform when the piece is. -/
theorem mean_dither' (h : Vec 6 (Fin 16) → ℝ≥0∞) :
    mean (unif AttemptPiece) (fun p => h (dither'Of p)) = mean (unif (Vec 6 (Fin 16))) h := by
  rw [mean_unif_prod]
  refine (mean_congr _ fun m _ => ?_).trans (mean_const _ _)
  rw [mean_unif_prod]
  exact mean_const (unif (Vec 6 (Fin 18))) (mean (unif (Vec 6 (Fin 16))) h)

/-! ## The probes -/

theorem mean_probe_true (H : Bytes → Out) (A : Mat) (s : Pair) (b : Vec 6 Fq) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (mu : Bytes) (φ : (Shown × Option Sig) × Bool → ℝ≥0∞) :
    mean (law (probe (fixedHash H) true A s b J X P mu)) φ =
      mean (unif AttemptPiece) fun p => mean (law (outcome (fixedHash H) A s X (update (fun K => maskImage A (P K)) J b)
        (update (fun K => dither'Of (P K)) J (dither'Of p)) mu)) fun o =>
        if Passes (image A s) o.2.2 o.1 then mean (law (failing (fixedHash H) (image A s) mu 127)) (fun v => φ (((v, none), none), false))
        else φ (((o.1, none), none), false) := by
  rw [probe, Gyre.Online.law_bind, Gyre.Online.law_sample, mean_bind]
  refine congrArg _ (funext fun p => ?_)
  rw [Gyre.Online.law_bind, mean_bind]
  refine congrArg _ (funext fun o => ?_)
  obtain ⟨v, ct, c⟩ := o
  dsimp only
  split_ifs with h1 h2 <;> first
    | exact absurd rfl h1
    | simp only [Gyre.Online.law_bind, mean_bind, Gyre.Online.law_pure, mean_pure]

theorem mean_lazy_probe (H : Bytes → Out) (A : Mat) (s : Pair) (b : Vec 6 Fq) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (j : ℕ) (prev : Option ℕ) (msg mu : Bytes) (ψ : Shown × Bool → ℝ≥0∞) :
    mean (law (lazy (probeBody H true A s b) j J X prev P msg mu)) (fun r => ψ (key r)) =
      mean (redrawn J X) fun x => mean (unif AttemptPiece) fun p => mean (law (outcome (fixedHash H) A s (update X J x)
        (update (fun K => maskImage A (P K)) J b) (update (fun K => dither'Of (P K)) J (dither'Of p)) mu)) fun o =>
        if Passes (image A s) o.2.2 o.1 then mean (law (failing (fixedHash H) (image A s) mu 127)) (fun v => ψ ((v, none), false))
        else ψ ((o.1, none), false) := by
  rw [law_lazy, mean_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [probeBody, Gyre.Online.law_map, mean_map]
  exact mean_probe_true H A s b J (update X J x) P mu fun r => ψ (r.1.1, r.2)

/-- The probe on a uniform sample is the first failing view among 128. -/
theorem flat_eq (hu : UniformView) (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (j : ℕ) (prev : Option ℕ) (msg mu : Bytes) (ψ : Shown × Bool → ℝ≥0∞) :
    mean (unif (Vec 6 Fq)) (fun b => mean (law (lazy (probeBody H true A s b) j J X prev P msg mu)) fun r => ψ (key r)) =
      mean (law (failing (fixedHash H) (image A s) mu 128)) fun v => ψ ((v, none), false) := by
  set Y := mean (law (failing (fixedHash H) (image A s) mu 127)) fun v => ψ ((v, none), false)
  set G : View × Bytes × (Fin 256 → ℤ) → ℝ≥0∞ := fun o =>
    if Passes (image A s) o.2.2 o.1 then Y else ψ ((o.1, none), false) with hG
  have e1 : ∀ b, mean (law (lazy (probeBody H true A s b) j J X prev P msg mu)) (fun r => ψ (key r)) =
      mean (redrawn J X) fun x => mean (unif AttemptPiece) fun p => mean (law (outcome (fixedHash H) A s (update X J x)
        (update (fun K => maskImage A (P K)) J b) (update (fun K => dither'Of (P K)) J (dither'Of p)) mu)) G :=
    fun b => mean_lazy_probe H A s b J X P j prev msg mu ψ
  simp only [e1]
  rw [mean_comm]
  have e2 : ∀ x, (mean (unif (Vec 6 Fq)) fun b => mean (unif AttemptPiece) fun p => mean (law (outcome (fixedHash H) A s
      (update X J x) (update (fun K => maskImage A (P K)) J b) (update (fun K => dither'Of (P K)) J (dither'Of p)) mu)) G) =
      mean (unif (Vec 6 Fq × Vec 6 (Fin 16))) fun bu => mean (law (outcome (fixedHash H) A s (update X J x)
        (update (fun K => maskImage A (P K)) J (bu.1 + 0)) (update (fun K => dither'Of (P K)) J bu.2) mu)) G := by
    intro x
    rw [mean_unif_prod]
    refine congrArg _ (funext fun b => ?_)
    simp only [add_zero]
    exact mean_dither' fun u => mean (law (outcome (fixedHash H) A s (update X J x)
      (update (fun K => maskImage A (P K)) J b) (update (fun K => dither'Of (P K)) J u) mu)) G
  simp only [e2]
  have e3 := congrArg (mean · G) (hu H A s J X (gOf X) (fun K => maskImage A (P K)) (fun K => dither'Of (P K)) 0 mu)
  simp only [mean_bind, mean_map] at e3
  refine e3.trans ?_
  rw [show (128 : ℕ) = 127 + 1 from rfl, failing_succG]

theorem hidden_update (A : Mat) (P : Piece → AttemptPiece) (J : Piece) (p : AttemptPiece) :
    (fun K => maskImage A (update P J p K)) = update (fun K => maskImage A (P K)) J (maskImage A p) := by
  funext K; by_cases h : K = J
  · subst h; simp
  · simp [h]

theorem dither'_update (P : Piece → AttemptPiece) (J : Piece) (p : AttemptPiece) :
    (fun K => dither'Of (update P J p K)) = update (fun K => dither'Of (P K)) J (dither'Of p) := by
  funext K; by_cases h : K = J
  · subst h; simp
  · simp [h]

/-- The attempt, for a last value that reads of an accepted outcome only its view. -/
theorem mean_attempt_split (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (mu : Bytes) (f : Shown × Option Sig → ℝ≥0∞) (fa fr : View → ℝ≥0∞)
    (hf : ∀ v rel σ, f ((v, some rel), some σ) = fa v) (hg : ∀ v, f ((v, none), none) = fr v) :
    mean (law (attempt (fixedHash H) A s J X (gOf X) P mu)) f =
      mean (redrawn J X) fun x => mean (unif AttemptPiece) fun p => mean (law (outcome (fixedHash H) A s (update X J x)
        (update (fun K => maskImage A (P K)) J (maskImage A p)) (update (fun K => dither'Of (P K)) J (dither'Of p)) mu)) fun o =>
        if Passes (image A s) o.2.2 o.1 then fa o.1 else fr o.1 := by
  rw [attempt, Gyre.Online.law_bind, Gyre.Online.law_sample, mean_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [Gyre.Online.law_bind, Gyre.Online.law_sample, mean_bind]
  refine congrArg _ (funext fun p => ?_)
  rw [settle, Gyre.Online.law_bind, mean_bind, hidden_update, dither'_update]
  refine congrArg _ (funext fun o => ?_)
  obtain ⟨v, ct, c⟩ := o
  rw [Gyre.Online.law_pure, mean_pure]
  dsimp only
  split_ifs
  · exact hf _ _ _
  · exact hg _

/-- The probe on the true masks: rejected outcomes as they are, and the first failing view among 127 for an accepted one. -/
theorem true_eq (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece)
    (j : ℕ) (prev : Option ℕ) (msg mu : Bytes) (ψ : Shown × Bool → ℝ≥0∞) :
    mean maskKey (fun e => mean (law (lazy (probeBody H true A s (image A e)) j J X prev P msg mu)) fun r => ψ (key r)) =
      Gyre.Online.acceptedBy (law (attempt (fixedHash H) A s J X (gOf X) P mu)) (fun _ => 1) *
          mean (law (failing (fixedHash H) (image A s) mu 127)) (fun v => ψ ((v, none), false)) +
        mean (law (attempt (fixedHash H) A s J X (gOf X) P mu)) (fun r => if r.2.isSome then 0 else ψ (r.1, false)) := by
  set Y := mean (law (failing (fixedHash H) (image A s) mu 127)) fun v => ψ ((v, none), false)
  set G : View × Bytes × (Fin 256 → ℤ) → ℝ≥0∞ := fun o =>
    if Passes (image A s) o.2.2 o.1 then Y else ψ ((o.1, none), false) with hG
  have e1 : ∀ e : Pair, mean (law (lazy (probeBody H true A s (image A e)) j J X prev P msg mu)) (fun r => ψ (key r)) =
      mean (redrawn J X) fun x => mean (unif AttemptPiece) fun p => mean (law (outcome (fixedHash H) A s (update X J x)
        (update (fun K => maskImage A (P K)) J (image A e)) (update (fun K => dither'Of (P K)) J (dither'Of p)) mu)) G :=
    fun e => mean_lazy_probe H A s (image A e) J X P j prev msg mu ψ
  simp only [e1]
  rw [mean_comm]
  have e2 : ∀ x, (mean maskKey fun e => mean (unif AttemptPiece) fun p => mean (law (outcome (fixedHash H) A s
      (update X J x) (update (fun K => maskImage A (P K)) J (image A e)) (update (fun K => dither'Of (P K)) J (dither'Of p))
        mu)) G) =
      mean (unif AttemptPiece) fun p => mean (law (outcome (fixedHash H) A s (update X J x)
        (update (fun K => maskImage A (P K)) J (maskImage A p)) (update (fun K => dither'Of (P K)) J (dither'Of p)) mu)) G := by
    intro x
    rw [maskKey, mean_map', mean_unif_prod, mean_unif_prod]
    refine congrArg _ (funext fun m => ?_)
    rw [mean_unif_prod]
    refine congrArg _ (funext fun m' => ?_)
    exact mean_dither' fun u => mean (law (outcome (fixedHash H) A s (update X J x)
      (update (fun K => maskImage A (P K)) J (maskImage A (m, m', u))) (update (fun K => dither'Of (P K)) J u) mu)) G
  simp only [e2]
  rw [Gyre.Online.acceptedBy, mean_attempt_split H A s J X P mu _ (fun _ => 1) (fun _ => 0) (fun _ _ _ => rfl)
      (fun _ => rfl),
    mean_attempt_split H A s J X P mu _ (fun _ => 0) (fun v => ψ ((v, none), false)) (fun _ _ _ => rfl) (fun _ => rfl),
    ← mean_mul_const, ← mean_add]
  refine congrArg _ (funext fun x => ?_)
  rw [← mean_mul_const, ← mean_add]
  refine congrArg _ (funext fun p => ?_)
  rw [← mean_mul_const, ← mean_add]
  refine congrArg _ (funext fun o => ?_)
  rw [hG]; dsimp only
  split_ifs <;> simp

/-! ## The first failing view among 128 against 127 -/

theorem viewRate_boundG (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) : viewRateG H t mu ≤ .ofReal (157 / 1000) := by
  rw [viewRateG, mean_ind]
  refine (passes_le t fun v => cOf H mu v.1).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

set_option exponentiation.threshold 400 in
theorem failNearG (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) {φ : View → ℝ≥0∞} (hφ : ∀ v, φ v ≤ 1) :
    mean (law (failing (fixedHash H) t mu 128)) φ ≤ mean (law (failing (fixedHash H) t mu 127)) φ + 2⁻¹ ^ 300 := by
  refine (failing_nearG H t mu hφ 127).trans (add_le_add le_rfl ((pow_le_pow_left' (viewRate_boundG H t mu) 127).trans ?_))
  have e : (2⁻¹ : ℝ≥0∞) = .ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [e, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-! ## One call of the stock signer -/

/-- `OneLaw` on masses. -/
theorem mass_of_oneLaw (ho : OneLaw) (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (mu : Bytes) (hs : Gyre.Online.Short s) (x : Shown) (σ : Sig) :
    law (attempt (fixedHash H) A s J X (gOf X) P mu) (x, some σ) =
      .ofReal Gyre.Online.kappa * (Gyre.Online.pass H A s mu (some σ) * law (fit (fixedHash H) A (image A s) J X (gOf X) P σ) (some x)) := by
  have h := ho H A s J X (gOf X) P mu x σ hs.1 hs.2
  dsimp only at h
  rw [Gyre.Online.pr_eq_law, Gyre.Online.pr_eq_law] at h
  have l : law ((· = (x, some σ)) <$> attempt (fixedHash H) A s J X (gOf X) P mu) True =
      law (attempt (fixedHash H) A s J X (gOf X) P mu) (x, some σ) := by
    rw [← mean_ind_true, Gyre.Online.law_map, mean_map]; exact mean_ind_eq _ _
  have r : law (do
      let answer ← Stock.attempt (fixedHash H) 55 A s mu
      pure (answer = some σ ∧ (← fit (fixedHash H) A (image A s) J X (gOf X) P σ) = some x)) True =
      Gyre.Online.pass H A s mu (some σ) * law (fit (fixedHash H) A (image A s) J X (gOf X) P σ) (some x) := by
    rw [← mean_ind_true, Gyre.Online.law_bind, mean_bind, Gyre.Online.pass, ← mean_ind_eq, ← mean_mul_const]
    refine congrArg _ (funext fun o => ?_)
    rw [Gyre.Online.law_bind, mean_bind, ← mean_ind_eq, ← mean_mul]
    refine congrArg _ (funext fun f => ?_)
    rw [Gyre.Online.law_pure, mean_pure, ind_and]
  rw [l, r] at h
  have k0 : 0 ≤ Gyre.Online.kappa := by unfold Gyre.Online.kappa; positivity
  have fin : Gyre.Online.pass H A s mu (some σ) * law (fit (fixedHash H) A (image A s) J X (gOf X) P σ) (some x) ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ (x, some σ)), h, ENNReal.ofReal_mul k0, ENNReal.ofReal_toReal fin]

/-! ## The step -/

set_option exponentiation.threshold 400 in
theorem loss_le (A : Mat) (hf : 0 ≤ fine A) :
    ENNReal.ofReal (min 1 (7 / 4 * fine A) + 1 / 2 ^ 300) + 2⁻¹ ^ 300 ≤ .ofReal (Gyre.Online.stepLoss A) := by
  have hm : 0 ≤ min 1 (7 / 4 * fine A) := le_min zero_le_one (mul_nonneg (by norm_num) hf)
  have e : (2⁻¹ : ℝ≥0∞) ^ 300 = .ofReal (1 / 2 ^ 300) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, one_div, ENNReal.inv_pow]
  rw [e, ← ENNReal.ofReal_add (add_nonneg hm (by positivity)) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  unfold Gyre.Online.stepLoss
  have : (1 : ℝ) / 2 ^ 300 + 1 / 2 ^ 300 = 1 / 2 ^ 299 := by
    rw [← add_div, show (2 : ℝ) ^ 300 = 2 * 2 ^ 299 by rw [pow_succ']]; field_simp; norm_num
  linarith

/-- **One attempt of the hybrid.** -/
theorem maskStep (ho : OneLaw) (hu : UniformView) : MaskStep := by
  intro H L a s J X P msg τ ψ hs hL hψ
  dsimp only
  rw [real_eq, flat_eq hu, sim_eq, true_eq]
  set mu := Gyre.Online.muOf H (PK.of a (image a.2 s)) msg
  set att := law (attempt (fixedHash H) a.2 s J X (gOf X) P mu)
  set φ : Shown × Option Sig → ℝ≥0∞ := fun r => ψ (r.1, false) with hφ
  set Y := mean (law (failing (fixedHash H) (image a.2 s) mu 128)) fun v => ψ ((v, none), false)
  set Y' := mean (law (failing (fixedHash H) (image a.2 s) mu 127)) fun v => ψ ((v, none), false)
  set P1 := Gyre.Online.acceptedBy att fun _ => 1
  set rej := mean att fun r => if r.2.isSome then 0 else ψ (r.1, false)
  have hc := Gyre.Online.oneCall H L a.2 s mu (fit (fixedHash H) a.2 (image a.2 s) J X (gOf X) P)
    ((·, none) <$> failing (fixedHash H) (image a.2 s) mu 128) att φ (fun _ _ => 0) 0 hs hL
    (mass_of_oneLaw ho H a.2 s J X P mu hs) (fun r => hψ _) (fun x σ => by simp [hφ]) (fun x => by simp)
  have hfail : mean (law ((·, none) <$> failing (fixedHash H) (image a.2 s) mu 128 : Closed Shown)) (fun x => φ (x, none)) = Y := by
    rw [Gyre.Online.law_map, mean_map]
  rw [hfail, zero_mul, add_zero] at hc
  set C := mean (Gyre.Online.callOnce H L a.2 s mu (fit (fixedHash H) a.2 (image a.2 s) J X (gOf X) P)
    ((·, none) <$> failing (fixedHash H) (image a.2 s) mu 128)) φ
  have hsplit : mean att φ = Gyre.Online.acceptedBy att φ + rej := by
    rw [Gyre.Online.acceptedBy, ← mean_add]
    exact congrArg _ (funext fun r => by split_ifs <;> simp [hφ])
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
