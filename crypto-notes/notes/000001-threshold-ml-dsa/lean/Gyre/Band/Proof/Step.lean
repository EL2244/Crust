import Gyre.Band.Proof.Rate
import Gyre.Online.Proof.OneCall
import Common.Tools.StatDist
/-! # One step of the hybrid -/
noncomputable section
namespace Gyre.Band
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open Gyre.Online
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable (H : Bytes → Out) (L : ℕ) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes)

theorem statDist_le_irregular (hs : Short s) :
    statDist (law ((fun r => (r.1.1, r.1.2.1)) <$> attempt (fixedHash H) A s d mu))
      (law ((fun x => (x.1, x.2.1)) <$> flat (fixedHash H) (image A s) d mu)) ≤ irregular A :=
  le_ciSup_of_le ⟨1, Set.forall_mem_range.2 fun _ => statDist_le_one _ _⟩ (H, ⟨s, hs⟩, d, mu) le_rfl

theorem irregular_nonneg : 0 ≤ irregular A := Real.iSup_nonneg fun _ => statDist_nonneg _ _

theorem mean_attempt (ψ : Shown × Option Sig → ℝ≥0∞) : mean (law (attempt (fixedHash H) A s d mu)) ψ =
    mean (unif Masks) fun m => mean (law (Online.view (fixedHash H) A s 0 d mu)) fun x =>
      ψ (shown (image A s) x.2.2 d (cover x.1 m) m,
        signature A (image A s) x.2.1 x.2.2 (shown (image A s) x.2.2 d (cover x.1 m) m)) := by
  unfold attempt
  rw [law_bind, law_sample, mean_bind]
  refine congrArg _ (funext fun m => ?_)
  rw [law_bind, mean_bind]
  refine congrArg _ (funext fun x => ?_)
  obtain ⟨v, ct, c⟩ := x
  dsimp only
  rw [law_pure, mean_pure]

theorem view_challenge {ψ ψ' : View × Bytes × (Fin 256 → ℤ) → ℝ≥0∞}
    (h : ∀ v ct, ψ (v, ct, cOf H mu v.1) = ψ' (v, ct, cOf H mu v.1)) :
    mean (law (Online.view (fixedHash H) A s 0 d mu)) ψ = mean (law (Online.view (fixedHash H) A s 0 d mu)) ψ' := by
  unfold Online.view
  simp only [law_bind, law_sample, mean_bind, challengeOf_fixed, law_pure, mean_pure]
  exact congrArg _ (funext fun xi => congrArg _ (funext fun u => h _ _))

/-- The test on what is shown before the last opening: `φ` if the attempt is not accepted, and `Y` if it is. -/
def early (φ : Shown × Option Sig → ℝ≥0∞) (Y : ℝ≥0∞) (e : View × Option Opened) : ℝ≥0∞ :=
  if Accepted H (image A s) d mu e then Y else φ ((e.1, e.2, none), none)

attribute [local irreducible] opened Accepts cOf cover Online.signature
theorem shown_none (v : View) (m : Masks) : (shown (image A s) (cOf H mu v.1) d v m).2.2 = none ↔
    ¬ Accepted H (image A s) d mu (v, (shown (image A s) (cOf H mu v.1) d v m).2.1) := by
  unfold shown Accepted
  dsimp only
  exact ite_eq_right_iff.trans ⟨fun h c => Option.some_ne_none _ (h c), fun h c => absurd c h⟩

theorem early_shown (φ : Shown × Option Sig → ℝ≥0∞) (Y : ℝ≥0∞) (v : View) (m : Masks) (x : Shown)
    (hx : x = shown (image A s) (cOf H mu v.1) d v m) :
    early H A s d mu φ Y (x.1, x.2.1) = if x.2.2 = none then φ (x, none) else Y := by
  have h := shown_none H A s d mu v m
  have h1 : x.1 = v := hx ▸ rfl
  rw [← hx, ← h1] at h
  obtain ⟨v', o, r⟩ := x
  unfold early
  by_cases c : r = none
  · rw [if_neg (h.1 c), if_pos c, c]
  · rw [if_pos (not_not.1 (mt h.2 c)), if_neg c]

theorem cover_fst (v : View) (m : Masks) : (cover v m).1 = v.1 := by unfold cover; rfl

theorem early_real (φ : Shown × Option Sig → ℝ≥0∞) (Y : ℝ≥0∞) :
    mean (law ((fun r => (r.1.1, r.1.2.1)) <$> attempt (fixedHash H) A s d mu)) (early H A s d mu φ Y) =
      mean (law (attempt (fixedHash H) A s d mu)) (fun r => if r.2.isSome then 0 else φ r) +
        acceptedBy (law (attempt (fixedHash H) A s d mu)) (fun _ => 1) * Y := by
  rw [law_map, mean_map, acceptedBy, ← mean_mul_const, ← mean_add, mean_attempt, mean_attempt]
  refine congrArg _ (funext fun m => view_challenge H A s d mu fun v ct => ?_)
  have key (x : Shown) (hx : x = shown (image A s) (cOf H mu v.1) d (cover v m) m) :
      early H A s d mu φ Y (x.1, x.2.1) =
        (if (signature A (image A s) ct (cOf H mu v.1) x).isSome then 0
          else φ (x, signature A (image A s) ct (cOf H mu v.1) x)) +
        (if (signature A (image A s) ct (cOf H mu v.1) x).isSome then 1 else 0) * Y := by
    rw [early_shown H A s d mu φ Y (cover v m) m x (by rw [cover_fst]; exact hx)]
    clear hx
    obtain ⟨v', o, _ | m'⟩ := x <;> simp [signature]
  exact key _ rfl

theorem early_flat (φ : Shown × Option Sig → ℝ≥0∞) :
    mean (law ((fun x => (x.1, x.2.1)) <$> flat (fixedHash H) (image A s) d mu))
      (early H A s d mu φ (atFirst H (image A s) d mu (fun x => φ (x, none)) 128)) =
      atFirst H (image A s) d mu (fun x => φ (x, none)) (128 + 1) := by
  rw [atFirst_succ _ 128]
  generalize atFirst H (image A s) d mu (fun x => φ (x, none)) 128 = Y
  rw [law_map, mean_map, law_flat, mean_bind, mean_bind]
  refine congrArg _ (funext fun m => ?_)
  rw [mean_map, mean_map]
  exact congrArg _ (funext fun v => early_shown H A s d mu φ _ v m _ rfl)

/-- The simulated attempt, with the key's own signer, beside the signer's answer. -/
def own : PMF (Shown × Option Sig) :=
  callOnce H L A s mu (fit (fixedHash H) A (image A s) d) (failing (fixedHash H) (image A s) d mu)
/-- The loss of one step. -/
def stepLoss : ℝ := min 1 (irregular A + 7 / 4 * fine A) + 1 / 2 ^ 299

theorem loss_arith {i f : ℝ} (hf : 0 ≤ f) (h : i + 7 / 4 * f ≤ 1) (hi : 0 ≤ i) :
    min 1 (7 / 4 * f) + 1 / 2 ^ 300 + (1 / 2 ^ 301 + i) ≤ min 1 (i + 7 / 4 * f) + 1 / 2 ^ 299 := by
  have e1 : (1 : ℝ) / 2 ^ 300 = 1 / 2 ^ 299 / 2 := by rw [div_div, ← pow_succ]
  have e2 : (1 : ℝ) / 2 ^ 301 = 1 / 2 ^ 299 / 2 / 2 := by rw [div_div, div_div, ← pow_two, ← pow_add]
  have p : (0 : ℝ) ≤ 1 / 2 ^ 299 := by positivity
  rw [e1, e2, min_eq_right h, min_eq_right (by linarith)]
  generalize (1 : ℝ) / 2 ^ 299 = w at *
  linarith

theorem step (hone : OneMass) (hs : Short s) (hL : 6 ≤ L) (φ : Shown × Option Sig → ℝ≥0∞) (g : Shown → Sig → ℝ≥0∞)
    (G : ℝ≥0∞) (h1 : ∀ r, φ r ≤ 1) (hg : ∀ x σ, φ (x, none) ≤ φ (x, some σ) + g x σ) (hG : ∀ x, ∑' σ, g x σ ≤ G) :
    mean (law (attempt (fixedHash H) A s d mu)) φ ≤
      mean (own H L A s d mu) φ + (.ofReal (stepLoss A) + G * (L * 2⁻¹ ^ 25600)) := by
  have hf : 0 ≤ fine A := Common.Regularity.Main.meanFine.1 A
  have hi := irregular_nonneg A
  by_cases big : irregular A + 7 / 4 * fine A ≤ 1
  swap
  · refine (mean_le_one _ h1).trans (le_add_left (le_add_right ?_))
    rw [stepLoss, min_eq_left (not_le.1 big).le]
    exact ENNReal.one_le_ofReal.2 (le_add_of_nonneg_right (by positivity))
  have call := oneCall H L A s mu (fit (fixedHash H) A (image A s) d) (failing (fixedHash H) (image A s) d mu)
    (law (attempt (fixedHash H) A s d mu)) φ g G hs hL (fun x σ => hone H A s d mu x σ hs) h1 hg hG
  have hY : mean (law (failing (fixedHash H) (image A s) d mu)) (fun x => φ (x, none)) =
      atFirst H (image A s) d mu (fun x => φ (x, none)) 128 := by rw [failing, law_map, mean_map]; rfl
  rw [hY] at call
  have hY1 : atFirst H (image A s) d mu (fun x => φ (x, none)) 128 ≤ 1 := mean_le_one _ fun _ => h1 _
  have near := (atFirst_near (H := H) (t := image A s) (d := d) (mu := mu) (ψ := fun x => φ (x, none))
    (fun _ => h1 _) 128).trans (add_le_add le_rfl flatRate_pow)
  have dist := (mean_le_add_excess _ _ (φ := early H A s d mu φ (atFirst H (image A s) d mu (fun x => φ (x, none)) 128))
    fun e => by unfold early; split_ifs; exacts [hY1, h1 _]).trans
    (add_le_add le_rfl (excess_le_ofReal (statDist_le_irregular H A s d mu hs)))
  rw [early_real, early_flat] at dist
  have split : mean (law (attempt (fixedHash H) A s d mu)) φ = acceptedBy (law (attempt (fixedHash H) A s d mu)) φ +
      mean (law (attempt (fixedHash H) A s d mu)) fun r => if r.2.isSome then 0 else φ r := by
    rw [acceptedBy, ← mean_add]
    exact congrArg _ (funext fun r => by split_ifs <;> simp)
  have hP : acceptedBy (law (attempt (fixedHash H) A s d mu)) (fun _ => 1) ≤ 1 :=
    mean_le_one _ fun r => by split_ifs <;> simp
  have loss : ENNReal.ofReal (min 1 (7 / 4 * fine A) + 1 / 2 ^ 300) + (.ofReal (1 / 2 ^ 301) + .ofReal (irregular A)) ≤
      .ofReal (stepLoss A) := by
    rw [← ENNReal.ofReal_add (by positivity) hi, ← ENNReal.ofReal_add
      (add_nonneg (le_min zero_le_one (by linarith)) (by positivity)) (add_nonneg (by positivity) hi)]
    exact ENNReal.ofReal_le_ofReal (loss_arith hf big hi)
  rw [split, own]
  generalize acceptedBy (law (attempt (fixedHash H) A s d mu)) φ = X at *
  generalize acceptedBy (law (attempt (fixedHash H) A s d mu)) (fun _ => 1) = P at *
  generalize mean (law (attempt (fixedHash H) A s d mu)) (fun r => if r.2.isSome then 0 else φ r) = Z at *
  generalize atFirst H (image A s) d mu (fun x => φ (x, none)) (128 + 1) = Y' at *
  generalize atFirst H (image A s) d mu (fun x => φ (x, none)) 128 = Y at *
  generalize mean (callOnce H L A s mu _ _) φ = S at *
  generalize G * ((L : ℝ≥0∞) * 2⁻¹ ^ 25600) = K at *
  generalize ENNReal.ofReal (min 1 (7 / 4 * fine A) + 1 / 2 ^ 300) = e1 at *
  generalize ENNReal.ofReal (1 / 2 ^ 301) = e2 at *
  generalize ENNReal.ofReal (irregular A) = e3 at *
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
end Gyre.Band
