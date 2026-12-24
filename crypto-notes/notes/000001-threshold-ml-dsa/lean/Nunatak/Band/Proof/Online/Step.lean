import Nunatak.Band.Statement
import Gyre.Online.Proof.OneCall
import Common.Tools.StatDist
import Common.Regularity.Main
/-! # One step of the hybrid: a true attempt against a simulated one

An accepted attempt is handled by the one-call simulator of `Gyre.Online`, which needs only that an accepted outcome has `κ₀` times the
chance of a stock pass that signs and fits (`OneLaw`). What an attempt shows before its last opening is within the gap of
the matrix of the simulated view, which reads no key. A rejected view is then drawn as the first simulated view that is
rejected among 128, and a simulated view passes with chance under `0.19` (`Rare`), so 128 of them all pass with chance under
`2^-301`. -/
noncomputable section
namespace Nunatak.Band.Chain
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open Gyre.Online (Closed law_ret law_pure law_draw law_bind' law_bind law_map law_sample pr_eq_law Short cOf ctOf
  challengeOf_fixed pass kappa callOnce acceptedBy oneCall le_one_ne_top)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable (H : Bytes → Out) (L : ℕ) (A : Mat) (s : Pair) (n : Named) (mu : Bytes)

/-! ## Outcomes -/

/-- An outcome shows `ψ` exactly when its verdict is a pass. -/
def Tied (o : Band.Shown) : Prop := o.1.pass = o.2.isSome

theorem shownOf_tied (t : Vec 6 Fq) (c : Fin 256 → ℤ) (J : Piece) (r : Piece → Nunatak.Protocol.ModPair) (ζ : Offsets)
    (w1 : Vec 6 (ZMod 16)) (uC : Vec 6 ℤ) : Tied (shownOf t c J r ζ w1 uC) := by
  unfold Tied shownOf
  dsimp only
  split_ifs with h <;> simp [h]

theorem mean_attempt_congr {F G : Band.Shown × Option Sig → ℝ≥0∞}
    (h : ∀ (o : Band.Shown) (σ : Sig), Tied o → F (o, o.2.map fun _ => σ) = G (o, o.2.map fun _ => σ)) :
    mean (law (Band.attempt (fixedHash H) A s n mu)) F = mean (law (Band.attempt (fixedHash H) A s n mu)) G := by
  unfold Band.attempt
  simp only [law_bind, law_sample, mean_bind]
  refine congrArg _ (funext fun x => congrArg _ (funext fun u => congrArg _ (funext fun ζ => ?_)))
  simp only [Band.settle, challengeOf_fixed, pure_bind, law_pure, mean_pure]
  exact h _ _ (shownOf_tied ..)

theorem mean_flat_congr (t : Vec 6 Fq) {F G : Band.Shown → ℝ≥0∞} (h : ∀ o, Tied o → F o = G o) :
    mean (law (Band.flat (fixedHash H) A t n mu)) F = mean (law (Band.flat (fixedHash H) A t n mu)) G := by
  unfold Band.flat
  simp only [law_bind, law_sample, mean_bind]
  refine congrArg _ (funext fun v => congrArg _ (funext fun ζ => ?_))
  simp only [challengeOf_fixed, law_pure, mean_pure]
  exact h _ (shownOf_tied ..)

/-! ## The first simulated view that is rejected -/

/-- The chance that a simulated view passes. -/
def flatRate (t : Vec 6 Fq) : ℝ≥0∞ := mean (law (Band.flat (fixedHash H) A t n mu)) fun x => ind (x.2 ≠ none)

/-- The mean of `ψ` at the first simulated view that is rejected, among `k`. -/
def atFirst (t : Vec 6 Fq) (ψ : Band.Shown → ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  mean (law (firstSome ((fun x : Band.Shown => if x.2 = none then some x else none) <$> Band.flat (fixedHash H) A t n mu) k))
    fun o => ψ (o.getD (⟨0, 0, none, (∅, ∅), none, false⟩, none))

variable {H A n mu}

theorem atFirst_succ (t : Vec 6 Fq) (ψ : Band.Shown → ℝ≥0∞) (k : ℕ) : atFirst H A n mu t ψ (k + 1) =
    mean (law (Band.flat (fixedHash H) A t n mu)) fun x => if x.2 = none then ψ x else atFirst H A n mu t ψ k := by
  rw [atFirst, firstSome, law_bind, mean_bind, law_map, mean_map]
  refine congrArg _ (funext fun x => ?_)
  split_ifs
  · simp only [Option.elim_some, law_pure, mean_pure, Option.getD_some]
  · rfl

theorem atFirst_near {t : Vec 6 Fq} {ψ : Band.Shown → ℝ≥0∞} (hψ : ∀ x, ψ x ≤ 1) (k : ℕ) :
    atFirst H A n mu t ψ (k + 1) ≤ atFirst H A n mu t ψ k + flatRate H A n mu t ^ k := by
  induction k with
  | zero => exact (mean_le_one _ fun _ => hψ _).trans (by rw [pow_zero]; exact le_add_self)
  | succ k ih =>
    rw [pow_succ']
    generalize flatRate H A n mu t ^ k = e at ih ⊢
    rw [atFirst_succ t ψ (k + 1)]
    conv_rhs => rw [atFirst_succ t ψ k, flatRate, ← mean_mul_const, ← mean_add]
    refine mean_mono _ fun x _ => ?_
    split_ifs with h
    · exact le_self_add
    · rw [ind_pos h, one_mul]; exact ih

theorem flatRate_le (hr : Band.Rare) (t : Vec 6 Fq) : flatRate H A n mu t ≤ .ofReal (19 / 100) := by
  have h := hr H A t n mu
  rw [pr_eq_law, ← mean_ind_true, law_map, mean_map] at h
  exact (ENNReal.le_ofReal_iff_toReal_le (le_one_ne_top (mean_le_one _ fun _ => ind_le_one _)) (by norm_num)).2 h

set_option exponentiation.threshold 400 in
theorem flatRate_pow (hr : Band.Rare) (t : Vec 6 Fq) : flatRate H A n mu t ^ 128 ≤ .ofReal (1 / 2 ^ 301) := by
  refine (pow_le_pow_left' (flatRate_le hr t) 128).trans ?_
  rw [← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-! ## The view before the last opening -/

variable (H A n mu)

theorem signerGap_nonneg : 0 ≤ Band.signerGap A := Real.iSup_nonneg fun _ => statDist_nonneg _ _
theorem dealerGap_nonneg : 0 ≤ Band.dealerGap A := Real.iSup_nonneg fun _ => statDist_nonneg _ _

theorem gapAt_le (hs : Short s) : Band.gapAt A H s n mu ≤ max (Band.signerGap A) (Band.dealerGap A) := by
  by_cases hJ : n.J = 2
  · refine le_trans ?_ (le_max_right _ _)
    unfold Band.dealerGap
    exact le_ciSup (f := fun p : (Bytes → Out) × {s : Pair // size s.1 ≤ 4 ∧ size s.2 ≤ 4} × {n : Named // n.J = 2} × Bytes =>
      Band.gapAt A p.1 p.2.1 p.2.2.1 p.2.2.2) ⟨1, Set.forall_mem_range.2 fun _ => statDist_le_one _ _⟩ (H, ⟨s, hs⟩, ⟨n, hJ⟩, mu)
  · refine le_trans ?_ (le_max_left _ _)
    unfold Band.signerGap
    exact le_ciSup (f := fun p : (Bytes → Out) × {s : Pair // size s.1 ≤ 4 ∧ size s.2 ≤ 4} × {n : Named // n.J ≠ 2} × Bytes =>
      Band.gapAt A p.1 p.2.1 p.2.2.1 p.2.2.2) ⟨1, Set.forall_mem_range.2 fun _ => statDist_le_one _ _⟩ (H, ⟨s, hs⟩, ⟨n, hJ⟩, mu)

theorem gap_le (hs : Short s) : statDist (law ((·.1.1) <$> Band.attempt (fixedHash H) A s n mu))
    (law ((·.1) <$> Band.flat (fixedHash H) A (image A s) n mu)) ≤ max (Band.signerGap A) (Band.dealerGap A) :=
  gapAt_le H A s n mu hs

/-- The test on what is shown before the last opening: `φ` if the attempt is rejected, and `Y` if it passes. -/
def early (φ : Band.Shown × Option Sig → ℝ≥0∞) (Y : ℝ≥0∞) (e : Seen) : ℝ≥0∞ := if e.pass then Y else φ ((e, none), none)

theorem early_real (φ : Band.Shown × Option Sig → ℝ≥0∞) (Y : ℝ≥0∞) :
    mean (law ((·.1.1) <$> Band.attempt (fixedHash H) A s n mu)) (early φ Y) =
      mean (law (Band.attempt (fixedHash H) A s n mu)) (fun r => if r.2.isSome then 0 else φ r) +
        acceptedBy (law (Band.attempt (fixedHash H) A s n mu)) (fun _ => 1) * Y := by
  rw [law_map, mean_map, acceptedBy, ← mean_mul_const, ← mean_add]
  refine mean_attempt_congr H A s n mu fun o σ ho => ?_
  obtain ⟨e, _ | z⟩ := o
  · have : e.pass = false := by simpa [Tied] using ho
    simp [early, this]
  · have : e.pass = true := by simpa [Tied] using ho
    simp [early, this]

theorem early_flat (φ : Band.Shown × Option Sig → ℝ≥0∞) :
    mean (law ((·.1) <$> Band.flat (fixedHash H) A (image A s) n mu))
      (early φ (atFirst H A n mu (image A s) (fun x => φ (x, none)) 128)) =
      atFirst H A n mu (image A s) (fun x => φ (x, none)) (128 + 1) := by
  rw [atFirst_succ _ _ 128]
  generalize atFirst H A n mu (image A s) (fun x => φ (x, none)) 128 = Y
  rw [law_map, mean_map]
  refine mean_flat_congr H A n mu _ fun o ho => ?_
  obtain ⟨e, _ | z⟩ := o
  · have : e.pass = false := by simpa [Tied] using ho
    simp [early, this]
  · have : e.pass = true := by simpa [Tied] using ho
    simp [early, this]

/-! ## The step -/

/-- `OneLaw` on masses. -/
def OneMass : Prop := ∀ H A s n mu (x : Band.Shown) (σ : Sig), Short s →
  law (Band.attempt (fixedHash H) A s n mu) (x, some σ) =
    .ofReal kappa * (pass H A s mu (some σ) * law (Band.fit (fixedHash H) A (image A s) n σ) (some x))

theorem oneMass_of (hl : Band.OneLaw) : OneMass := by
  intro H A s n mu x σ hs
  have hk : 0 ≤ kappa := by unfold kappa; positivity
  have h := hl H A s n mu x σ hs.1 hs.2
  rw [pr_eq_law, pr_eq_law, ← mean_ind_true, ← mean_ind_true, law_map, mean_map, mean_ind_eq] at h
  simp only [law_bind, law_pure, mean_bind, mean_pure, ind_and, mean_mul, mean_mul_const, mean_ind_eq] at h
  have f1 : law (Band.attempt (fixedHash H) A s n mu) (x, some σ) ≠ ⊤ := PMF.apply_ne_top _ _
  have f2 : ENNReal.ofReal kappa * (pass H A s mu (some σ) * law (Band.fit (fixedHash H) A (image A s) n σ) (some x)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
  refine (ENNReal.toReal_eq_toReal_iff' f1 f2).1 ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk]
  exact h

/-- The simulated attempt, with the key's own signer, beside the signer's answer. -/
def own : PMF (Band.Shown × Option Sig) :=
  callOnce H L A s mu (Band.fit (fixedHash H) A (image A s) n) (Band.failing (fixedHash H) A (image A s) n mu)
/-- The loss of one step. -/
def stepLoss : ℝ := min 1 (Band.lossOf A) + 1 / 2 ^ 299

theorem loss_arith {i f : ℝ} (_hf : 0 ≤ f) (h : i + 7 / 4 * f ≤ 1) (hi : 0 ≤ i) :
    min 1 (7 / 4 * f) + 1 / 2 ^ 300 + (1 / 2 ^ 301 + i) ≤ min 1 (i + 7 / 4 * f) + 1 / 2 ^ 299 := by
  have e1 : (1 : ℝ) / 2 ^ 300 = 1 / 2 ^ 299 / 2 := by rw [div_div, ← pow_succ]
  have e2 : (1 : ℝ) / 2 ^ 301 = 1 / 2 ^ 299 / 2 / 2 := by rw [div_div, div_div, ← pow_two, ← pow_add]
  have p : (0 : ℝ) ≤ 1 / 2 ^ 299 := by positivity
  rw [e1, e2, min_eq_right h, min_eq_right (by linarith)]
  generalize (1 : ℝ) / 2 ^ 299 = w at *
  linarith

theorem step (hone : OneMass) (hr : Band.Rare) (hs : Short s) (hL : 6 ≤ L) (φ : Band.Shown × Option Sig → ℝ≥0∞)
    (g : Band.Shown → Sig → ℝ≥0∞) (G : ℝ≥0∞) (h1 : ∀ r, φ r ≤ 1) (hg : ∀ x σ, φ (x, none) ≤ φ (x, some σ) + g x σ)
    (hG : ∀ x, ∑' σ, g x σ ≤ G) :
    mean (law (Band.attempt (fixedHash H) A s n mu)) φ ≤
      mean (own H L A s n mu) φ + (.ofReal (stepLoss A) + G * (L * 2⁻¹ ^ 25600)) := by
  have hf : 0 ≤ fine A := Common.Regularity.Main.meanFine.1 A
  have hi : 0 ≤ max (Band.signerGap A) (Band.dealerGap A) := le_max_of_le_left (signerGap_nonneg A)
  by_cases big : max (Band.signerGap A) (Band.dealerGap A) + 7 / 4 * fine A ≤ 1
  swap
  · refine (mean_le_one _ h1).trans (le_add_left (le_add_right ?_))
    rw [stepLoss, Band.lossOf, min_eq_left (not_le.1 big).le]
    exact ENNReal.one_le_ofReal.2 (le_add_of_nonneg_right (by positivity))
  have call := oneCall H L A s mu (Band.fit (fixedHash H) A (image A s) n) (Band.failing (fixedHash H) A (image A s) n mu)
    (law (Band.attempt (fixedHash H) A s n mu)) φ g G hs hL (fun x σ => hone H A s n mu x σ hs) h1 hg hG
  have hY : mean (law (Band.failing (fixedHash H) A (image A s) n mu)) (fun x => φ (x, none)) =
      atFirst H A n mu (image A s) (fun x => φ (x, none)) 128 := by rw [Band.failing, law_map, mean_map]; rfl
  rw [hY] at call
  have hY1 : atFirst H A n mu (image A s) (fun x => φ (x, none)) 128 ≤ 1 := mean_le_one _ fun _ => h1 _
  have near := (atFirst_near (H := H) (A := A) (n := n) (mu := mu) (t := image A s) (ψ := fun x => φ (x, none))
    (fun _ => h1 _) 128).trans (add_le_add le_rfl (flatRate_pow hr _))
  have dist := (mean_le_add_excess _ _ (φ := early φ (atFirst H A n mu (image A s) (fun x => φ (x, none)) 128))
    fun e => by unfold early; split_ifs; exacts [hY1, h1 _]).trans
    (add_le_add le_rfl (excess_le_ofReal (gap_le H A s n mu hs)))
  rw [early_real, early_flat] at dist
  have split : mean (law (Band.attempt (fixedHash H) A s n mu)) φ =
      acceptedBy (law (Band.attempt (fixedHash H) A s n mu)) φ +
      mean (law (Band.attempt (fixedHash H) A s n mu)) fun r => if r.2.isSome then 0 else φ r := by
    rw [acceptedBy, ← mean_add]
    exact congrArg _ (funext fun r => by split_ifs <;> simp)
  have hP : acceptedBy (law (Band.attempt (fixedHash H) A s n mu)) (fun _ => 1) ≤ 1 :=
    mean_le_one _ fun r => by split_ifs <;> simp
  have loss : ENNReal.ofReal (min 1 (7 / 4 * fine A) + 1 / 2 ^ 300) +
      (.ofReal (1 / 2 ^ 301) + .ofReal (max (Band.signerGap A) (Band.dealerGap A))) ≤ .ofReal (stepLoss A) := by
    rw [← ENNReal.ofReal_add (by positivity) hi, ← ENNReal.ofReal_add
      (add_nonneg (le_min zero_le_one (by linarith)) (by positivity)) (add_nonneg (by positivity) hi)]
    exact ENNReal.ofReal_le_ofReal (loss_arith hf big hi)
  rw [split, own]
  generalize acceptedBy (law (Band.attempt (fixedHash H) A s n mu)) φ = X at *
  generalize acceptedBy (law (Band.attempt (fixedHash H) A s n mu)) (fun _ => 1) = P at *
  generalize mean (law (Band.attempt (fixedHash H) A s n mu)) (fun r => if r.2.isSome then 0 else φ r) = Z at *
  generalize atFirst H A n mu (image A s) (fun x => φ (x, none)) (128 + 1) = Y' at *
  generalize atFirst H A n mu (image A s) (fun x => φ (x, none)) 128 = Y at *
  generalize mean (callOnce H L A s mu _ _) φ = S at *
  generalize G * ((L : ℝ≥0∞) * 2⁻¹ ^ 25600) = K at *
  generalize ENNReal.ofReal (min 1 (7 / 4 * fine A) + 1 / 2 ^ 300) = e1 at *
  generalize ENNReal.ofReal (1 / 2 ^ 301) = e2 at *
  generalize ENNReal.ofReal (max (Band.signerGap A) (Band.dealerGap A)) = e3 at *
  generalize ENNReal.ofReal (stepLoss A) = e at *
  have fin : P * Y ≠ ⊤ := le_one_ne_top (mul_le_one' hP hY1)
  have hYs : Y = (1 - P) * Y + P * Y := by rw [← add_mul, tsub_add_cancel_of_le hP, one_mul]
  refine (ENNReal.add_le_add_iff_right fin).1 ?_
  calc X + Z + P * Y = X + (Z + P * Y) := add_assoc ..
    _ ≤ X + (Y + e2 + e3) := add_le_add le_rfl (dist.trans (add_le_add near le_rfl))
    _ = X + ((1 - P) * Y + P * Y + e2 + e3) := by rw [← hYs]
    _ = (X + (1 - P) * Y) + (e2 + e3) + P * Y := by ring
    _ ≤ (S + e1 + K) + (e2 + e3) + P * Y := add_le_add (add_le_add call le_rfl) le_rfl
    _ = S + ((e1 + (e2 + e3)) + K) + P * Y := by ring
    _ ≤ _ := add_le_add (add_le_add le_rfl (add_le_add loss le_rfl)) le_rfl
end Nunatak.Band.Chain
