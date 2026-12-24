import Gyre.Band.Proof.OpenRun
import Gyre.Band.Proof.Stop
/-! # The irregularity is under the Fourier bound -/
noncomputable section
namespace Gyre.Band
open Classical Common.Regularity Common.Regularity.Windows
open Finset hiding image
open Common hiding law
open Gyre.Online (View Short cOf bounds law_bind law_sample law_pure law_map challengeOf_fixed)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

theorem toReal_mean_unif {α : Type} {i j : Fintype α} [Nonempty α] {g : α → ℝ≥0∞} {f : α → ℝ} (hg : ∀ a, g a ≤ 1)
    (h : ∀ a, (g a).toReal = f a) : (mean (@unif α i _) g).toReal = (@univ α j).expect f := by
  obtain rfl := Subsingleton.elim i j
  rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun a _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hg a),
    ENNReal.toReal_natCast, Fintype.expect_eq_sum_div_card, sum_congr rfl fun a _ => h a]
/-- The sign of an event. -/
def sign (p : Prop) : ℝ := if p then 1 else -1
theorem abs_sign (p : Prop) : |sign p| = 1 := by unfold sign; split_ifs <;> simp
theorem ind_sign (p : Prop) : (ind p).toReal = (1 + sign p) / 2 := by unfold ind sign; split_ifs <;> norm_num

attribute [local irreducible] wave Windows.part opened cOf bandZ bandR
variable (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (E : Set (View × Option Opened))
/-- What a view with its masks shows before the last opening. -/
def earlyAt (v : View) (m : Masks) : View × Option Opened := (v, opened d (scale (cOf H mu v.1) (low (image A s))) v m)

theorem real_event : ((law ((fun r => (r.1.1, r.1.2.1)) <$> attempt (fixedHash H) A s d mu)).toOuterMeasure E).toReal =
    𝔼 m, 𝔼 xi, 𝔼 u, (ind (earlyAt H A s d mu (viewCoords A s (cOf H mu) d m (0, xi, u)) m ∈ E)).toReal := by
  refine (congrArg ENNReal.toReal (mean_ind _ (· ∈ E)).symm).trans ?_
  rw [law_map, mean_map, law_attempt]
  simp only [mean_bind, mean_pure]
  refine toReal_mean_unif (fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _) fun m =>
    toReal_mean_unif (fun _ => mean_le_one _ fun _ => ind_le_one _) fun xi =>
      toReal_mean_unif (fun _ => ind_le_one _) fun u => ?_
  rw [viewCoords_apply, add_zero]
  exact congrArg (fun x => (ind (x ∈ E)).toReal) (Prod.ext rfl rfl)
theorem flat_event : ((law ((fun x => (x.1, x.2.1)) <$> flat (fixedHash H) (image A s) d mu)).toOuterMeasure E).toReal =
    𝔼 v, 𝔼 m, (ind (earlyAt H A s d mu v m ∈ E)).toReal := by
  refine (congrArg ENNReal.toReal (mean_ind _ (· ∈ E)).symm).trans (Eq.trans ?_ (expect_comm _ _ _))
  rw [law_map, mean_map]
  simp only [flat, law_bind, law_sample, challengeOf_fixed, pure_bind, law_pure, mean_bind, mean_pure]
  exact toReal_mean_unif (fun _ => mean_le_one _ fun _ => ind_le_one _) fun m =>
    toReal_mean_unif (fun _ => ind_le_one _) fun v => congrArg (fun x => (ind (x ∈ E)).toReal) (Prod.ext rfl rfl)

/-- Two means that differ by the mean of `x` against each test. -/
theorem half_gap {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Nonempty α] [Nonempty β] [Nonempty γ]
    [Nonempty δ] (x : α → β → ℝ) (k : β → γ → δ → α) (p : α → β → Prop)
    (h : ∀ F : α → β → ℝ, (𝔼 b, 𝔼 c, 𝔼 d, F (k b c d) b) = (𝔼 a, 𝔼 b, F a b) + 𝔼 a, 𝔼 b, x a b * F a b) :
    |(𝔼 b, 𝔼 c, 𝔼 d, (ind (p (k b c d) b)).toReal) - 𝔼 a, 𝔼 b, (ind (p a b)).toReal| =
      |𝔼 a, 𝔼 b, x a b * sign (p a b)| / 2 := by
  have h1 := h fun _ _ => 1
  simp only [Fintype.expect_const, left_eq_add] at h1
  rw [h fun a b => (ind (p a b)).toReal, add_sub_cancel_left, ← abs_two, ← abs_div,
    ← zero_add (𝔼 a, 𝔼 b, x a b * sign (p a b)), ← h1, ← expect_add_distrib, expect_div]
  refine congrArg _ (expect_congr rfl fun a _ => ?_)
  rw [← expect_add_distrib, expect_div]
  exact expect_congr rfl fun b _ => by rw [ind_sign]; ring
theorem abs_split {α β : Type} [Fintype α] [Fintype β] {f g h : α → β → ℝ} {x y : ℝ} (e : ∀ a b, f a b = g a b + h a b)
    (hx : |𝔼 a, 𝔼 b, g a b| ≤ x) (hy : |𝔼 a, 𝔼 b, h a b| ≤ y) : |𝔼 a, 𝔼 b, f a b| / 2 ≤ (x + y) / 2 := by
  simp only [e, expect_add_distrib]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hx hy)) zero_le_two

section Real
variable (c : Vec 6 (ZMod 16) → Fin 256 → ℤ)
/-- The excess density as a real number. -/
def surplus (v : View) (m : Masks) : ℝ := density A (fun i => yAt s c v i (m.1 i)) (fun k => wAt s c d v k (m.2 k)) - 1
theorem mean_excess (D : View → Masks → ℝ) : (𝔼 v : View, 𝔼 m : Masks, excess A s (c v.1) d v m * D v m) =
    ((𝔼 v, 𝔼 m, surplus A s d c v m * D v m : ℝ) : ℂ) := by
  rw [Complex.ofReal_expect]
  refine expect_congr rfl fun v _ => ?_
  rw [Complex.ofReal_expect]
  exact expect_congr rfl fun m _ => by rw [excess_eq, wave_erase waveAll, Complex.ofReal_mul]; rfl
theorem norm_excess (D : View → Masks → ℝ) : ‖𝔼 v : View, 𝔼 m : Masks, excess A s (c v.1) d v m * D v m‖ =
    |𝔼 v, 𝔼 m, surplus A s d c v m * D v m| := by
  rw [mean_excess, Complex.norm_real, Real.norm_eq_abs]
theorem true_real (F : View → Masks → ℝ) : (𝔼 m, 𝔼 xi, 𝔼 u, F (viewCoords A s c d m (0, xi, u)) m) =
    (𝔼 v, 𝔼 m, F v m) + 𝔼 v, 𝔼 m, surplus A s d c v m * F v m := by
  have h := true_run A s c d waveAll fun v m => F v m
  rw [mean_excess] at h
  simp only [← Complex.ofReal_expect, ← Complex.ofReal_add] at h
  exact Complex.ofReal_injective h
theorem gap_surplus {e h1 h2} (D : Unit → View → Masks → ℝ) : (openRun s c d e h1 h2).gap A (univ.erase 0) D =
    |𝔼 v, 𝔼 m, surplus A s d c v m * D () v m| := by
  rw [Run.gap_eq _ A waveAll, expect_pair, univ_unique, expect_singleton, expect_pair]
  rfl
end Real

/-- The gap on an event is half the mean of the excess density against the event's sign. -/
theorem event_gap :
    |((law ((fun r => (r.1.1, r.1.2.1)) <$> attempt (fixedHash H) A s d mu)).toOuterMeasure E).toReal -
      ((law ((fun x => (x.1, x.2.1)) <$> flat (fixedHash H) (image A s) d mu)).toOuterMeasure E).toReal| =
      |𝔼 v, 𝔼 m, surplus A s d (cOf H mu) v m * sign (earlyAt H A s d mu v m ∈ E)| / 2 := by
  rw [real_event, flat_event]
  exact half_gap (surplus A s d (cOf H mu)) (fun m xi u => viewCoords A s (cOf H mu) d m (0, xi, u))
    (fun v m => earlyAt H A s d mu v m ∈ E) (true_real A s d (cOf H mu))

theorem event_le {G : Fq → ℝ} (hs : Short s) (stop : ∀ D : View → ℝ, (∀ v, |D v| ≤ 1) →
      ‖𝔼 v : View, 𝔼 m : Masks, excess A s (cOf H mu v.1) d v m * D v‖ ≤ 2 * stopGap G A + 2 / 2 ^ 208) :
    |𝔼 v, 𝔼 m, surplus A s d (cOf H mu) v m * sign (earlyAt H A s d mu v m ∈ E)| / 2 ≤ eta G A := by
  let e (w : Vec 6 (ZMod 16)) : Vec 6 ℤ := scale (cOf H mu w) (low (image A s))
  let Opens (v : View) : Prop := #(bandZ v) + #(bandR d (e v.1) v) ≤ 120
  have b (w) : Online.Bounds (cOf H mu w) s 0 := by unfold cOf; exact bounds _ hs 0
  let D₁ (_ : Unit) (v : View) (m : Masks) : ℝ := if Opens v then sign (earlyAt H A s d mu v m ∈ E) else 0
  let D₂ (v : View) : ℝ := if Opens v then 0 else sign ((v, none) ∈ E)
  have split (v m) : surplus A s d (cOf H mu) v m * sign (earlyAt H A s d mu v m ∈ E) =
      surplus A s d (cOf H mu) v m * D₁ () v m + surplus A s d (cOf H mu) v m * D₂ v := by
    rw [← mul_add]
    by_cases h : Opens v
    · simp only [D₁, D₂, if_pos h, add_zero]
    · simp only [D₁, D₂, if_neg h, zero_add]
      rw [earlyAt, opened, if_neg h]
  have h2 := stop D₂ fun v => by simp only [D₂]; split_ifs; exacts [by simp, (abs_sign _).le]
  have h1 := openBound Unit View (openRun s (cOf H mu) d e (fun w => (b w).one) fun w => (b w).two) A D₁
    ⟨fun _ v m => by simp only [D₁]; split_ifs; exacts [(abs_sign _).le, by simp], fun _ v m m' a b => ?_⟩
    (open_mixes _ _ _ _ _ _) (fun _ _ _ => rfl) fun _ v m h => by_contra fun n => h (if_neg n)
  · rw [gap_surplus] at h1
    rw [norm_excess A s d (cOf H mu) fun v _ => D₂ v] at h2
    refine (abs_split split h1 h2).trans_eq ?_
    unfold eta openGap stopGap
    ring
  · have : opened d (e v.1) v m = opened d (e v.1) v m' := by
      unfold opened
      refine if_congr Iff.rfl (congrArg some (Prod.ext (funext fun i => ?_) (funext fun k => ?_))) rfl
      · dsimp only
        split_ifs with h
        exacts [congrArg some (a i h), rfl]
      · dsimp only
        split_ifs with h
        exacts [congrArg some (b k h), rfl]
    simp only [D₁, earlyAt, e] at this ⊢
    rw [this]

theorem near : Near := by
  obtain ⟨G, hG, stop⟩ := stoppedHolds
  refine ⟨G, hG, fun A => ?_⟩
  have : Nonempty {s : Pair // size s.1 ≤ 4 ∧ size s.2 ≤ 4} := ⟨⟨0, by simp [size_zero]⟩⟩
  refine ciSup_le ?_
  rintro ⟨H, s, d, mu⟩
  exact ciSup_le fun E => (event_gap H A s d mu E).trans_le (event_le H A s d mu E s.2 (stop A s (cOf H mu) d))
end Gyre.Band
