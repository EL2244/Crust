import Graupel.Keygen.Whole.Proof.Plan
import Graupel.IdealKeygen.Main
import Graupel.Keygen.Whole.Proof.Laws.Chains
import Graupel.Keygen.Whole.Proof.Laws.Join
/-! # Key generation: the steps give the claims -/
noncomputable section
namespace Graupel.Keygen.Whole.Join
open Classical Finset Function Common Common.Threshold
open Checks (P')
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {A : Adversary T N C loads F}

theorem both {Q α : Type} {R : Q → Type} {o : Q → Bool} : ∀ {p : Prog Q R α} {a b : ℕ}, Law.Calls o p a → Law.Calls (!o ·) p b →
    Law.Calls (fun _ => true) p (a + b)
  | .ret _, _, _, _, _ => trivial
  | .draw .., _, _, h, h' => fun x m => both (h x m) (h' x m)
  | .ask x k, a, b, h, h' => by
    have one := h.1; have two := h'.1
    refine ⟨by cases e : o x <;> simp_all <;> omega, fun r => ?_⟩
    convert both (h.2 r) (h'.2 r) using 1
    cases e : o x <;> simp_all <;> omega

/-- The secrets pass both tests and the tails. -/
def Good (κ : Made) : Prop := κ.bit = 1 ∧ Bounded κ.value ∧ KeyTest κ.s
theorem overall_mono {φ ψ} (h : ∀ κ f ω R t, ∀ r ∈ (lawWith (ro dist) (program T N C loads F A ((real κ f).whole ω R)
      ((real κ f).start N C R) 0) t).support, φ κ f ω R r.1 ≤ ψ κ f ω R r.1) :
    overall T N C loads F A φ ≤ overall T N C loads F A ψ :=
  mean_mono _ fun κ _ => mean_mono _ fun f _ => mean_mono _ fun ω _ => mean_mono _ fun R _ => by
    simp only [outcome, mean_map]; exact mean_mono _ (h κ f ω R _)
theorem overall_add (φ ψ) : overall T N C loads F A (fun κ f ω R r => φ κ f ω R r + ψ κ f ω R r) =
    overall T N C loads F A φ + overall T N C loads F A ψ := by simp only [overall, mean_add]

/-- A win is a win on a true upload with good secrets, or one of four events. -/
theorem events (fit : Fit T N C) (orders : Orders) (tested : Tested) :
    overall T N C loads F A (fun _ _ _ _ r => ind r.1) ≤
      overall T N C loads F A (fun κ f ω R r => ind (r.1 ∧ Right T N C (real κ f) ω R r.2 ∧ Good κ)) +
      (overall T N C loads F A (fun κ f ω R r => ind (FalseRow N C (real κ f) ω R r.2)) +
      overall T N C loads F A (fun κ f ω R r => ind (FalseForm N C (real κ f) ω R r.2)) +
      overall T N C loads F A (fun κ f ω R r => ind (FalseItem T N C (real κ f) ω R r.2)) +
      mean Made.law fun κ => ind (κ.bit = 1 ∧ ¬ (Bounded κ.value ∧ KeyTest κ.s))) := by
  have e : (mean Made.law fun κ => ind (κ.bit = 1 ∧ ¬ (Bounded κ.value ∧ KeyTest κ.s))) =
      overall T N C loads F A fun κ _ _ _ _ => ind (κ.bit = 1 ∧ ¬ (Bounded κ.value ∧ KeyTest κ.s)) := by
    simp only [overall, mean_const]
  rw [e, ← overall_add, ← overall_add, ← overall_add, ← overall_add]
  refine overall_mono fun κ f ω R t r m => ?_
  obtain ⟨-, -, last, settles⟩ := orders T N C loads E F fit
  obtain ⟨ord, st, -⟩ := last A _ ω R 0 t r m
  refine (ind_mono fun won => ?_).trans ((ind_or_le _ _).trans (add_le_add_right ((ind_or_le _ _).trans (add_le_add_left
    ((ind_or_le _ _).trans (add_le_add_left (ind_or_le _ _) _)) _)) _))
  have s := st won
  by_cases row : rowGap (real κ f) ω R (r.1.2.at N C 31) ≠ 0 ∨ (r.1.2.at N C 31).coin ≠ ω
  · exact .inr (.inl (.inl (.inl ⟨s, row⟩)))
  simp only [not_or, ne_eq, not_not] at row
  by_cases form : ∃ x, gap (real κ f) ω R (r.1.2.at N C 31) x ≠ 0
  · exact .inr (.inl (.inl (.inr ⟨s, row.2, row.1, form⟩)))
  simp only [not_exists, ne_eq, not_not] at form
  obtain ⟨bit, -, sized⟩ := tested.2 T N C _ ω R _ _ _ fit (settles _ _ ord s) form
  by_cases good : Bounded κ.value ∧ KeyTest κ.s
  · by_cases item : (uploaded T N C (real κ f) ω R r.1.2 (r.1.2.at N C 31)).False T
    · exact .inr (.inl (.inr ⟨⟨s, row.2, form⟩, sized good.1, item⟩))
    · exact .inl ⟨won, ⟨⟨s, row.2, form⟩, item⟩, bit, good⟩
  · exact .inr (.inr ⟨bit, good⟩)

theorem planted (P : Public) : P.planted (.inl (.expandA P.table.ρ)) = some P.A ∧
    P.planted (.inl (.halvesSk P.table.seed)) = some P.halves.1 ∧ P.planted (.inl (.halvesOk P.table.seed)) = some P.halves.2 := by
  simp [Public.planted, Public.opened, update_of_ne]
theorem worth_le (P κ X) : worth T N C loads F A P κ X ≤ 1 := mean_le_one _ fun _ => mean_ind_le_one ..

/-- On fixed public values and secrets, the real run is bounded by the run on stand-ins. -/
theorem mirrored (fit : Fit T N C) (orders : Orders) (facts : Facts) (mirrors : Mirrors) (chains : Chains) (P : Public) (κ : Made) :
    (mean Draw.law fun f => mean Others.law fun R => mean (outcome T N C loads F A P.planted (real κ f) P.coin R 0)
      fun r => ind (r.1 ∧ Right T N C (real κ f) P.coin R r.2 ∧ Good κ)) ≤
    ind (Good κ) * mean Draw.law fun f => worth T N C loads F A P κ (tuple P κ.value f) := by
  by_cases good : Good κ
  swap
  · simp only [good, and_false, ind_false, mean_const, zero_le]
  rw [ind_pos good, one_mul]
  refine mean_mono _ fun f hf => mean_mono _ fun R _ => le_trans ?_ (mirrors T N C loads E F A P κ f R _ fit good.1)
  simp only [outcome, mean_map]
  refine mean_ind_mono _ fun r m ⟨won, ⟨⟨s, coin, _⟩, item⟩, _⟩ => ⟨won, coin, facts T N C P κ f R _ _ fit good.2.1 (chains.2 P _ f hf) ?_ item⟩
  obtain ⟨-, -, last, settles⟩ := orders T N C loads E F fit
  obtain ⟨ord, -, grows, -⟩ := last A _ _ R 0 _ r m
  obtain ⟨-, -, ⟨e1, e2⟩, ⟨a1, a2, a3, -⟩, -⟩ := settles _ _ ord s
  obtain ⟨p1, p2, p3⟩ := planted P
  rw [coin] at e1 e2
  have p1 := grows _ _ p1; have p2 := grows _ _ p2; have p3 := grows _ _ p3
  generalize r.1.2.at N C 31 = v at *
  obtain ⟨_, _, ⟨⟨ρ, t, seed, b, b'⟩, A, a, a'⟩, _⟩ := v
  dsimp only at e1 e2 a1 a2 a3
  subst e1 e2
  obtain rfl := Option.some.inj (a1.symm.trans p1)
  obtain rfl := Option.some.inj (a2.symm.trans p2)
  obtain rfl := Option.some.inj (a3.symm.trans p3)
  rfl

theorem ideal_support {P x} {I : Ideal} (m : I ∈ (ideal P x).support) : I.prepared ∈ (prepare P).support ∧
    ∀ g : Group, g.Seed → I.prepared.rests g = 0 ∧ I.hard g = 0 := by
  simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨p, hp, Γ, -, w, -, h, hh, rfl⟩ := m
  refine ⟨hp, fun g s => ⟨?_, by simpa [s] using Samplers.mem_indep hh g⟩⟩
  simp only [prepare, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
  obtain ⟨_, -, _, -, _, -, _, -, _, -, e, he, _, -, _, -, _, -, _, -, rfl⟩ := hp
  have : e g = 0 := by simpa [s] using Samplers.mem_indep he g
  funext a k; simp [this]

theorem bits_mean (g : Checks.Bits → ℝ≥0∞) : mean Public.law (fun P => g P.bits) = mean (unif _) g := by
  simp only [Public.law, mean_bind', mean_pure', mean_const]

theorem toIdeal_of (front : Front) (plants : Plants) (orders : Orders) (mac : MacCheck) (forms : FormCheck) (tested : Tested)
    (items : ItemCheck) (facts : Facts) (mirrors : Mirrors) (run : IdealRun) (start : IdealStart) (chains : Chains) (laws : Laws)
    (valid : Valid) (tails : Tails) (matrix : TailMatrix) : ToIdeal := fun T N C loads E F A qH M h1 h2 h3 counted => by
  have fit : Fit T N C := ⟨h1, h2, h3⟩
  have within : Within T N C loads F A (qH + M) := both counted.1 counted.2
  set x := IdealKeygen.forgeTied seeds F T N C (fun _ _ _ _ _ => True) (tied T N C loads F A)
  have x0 : 0 ≤ x := Env.pr_nonneg ..
  set F1 := ENNReal.ofReal (Real.exp (2 ^ (-13.4 : ℝ))); set F2 := ENNReal.ofReal (Real.exp (640 * 2 ^ (-11.88 : ℝ)))
  set e := ENNReal.ofReal (2 ^ (-133.3 : ℝ))
  let φ (P : Public) (κ : Made) (I : Ideal) := if I.Close κ.value ∧ Free κ.value I.tuple then worth T N C loads F A P κ I.tuple else 0
  have ideal := start T N C loads E F A φ fun P κ I m h y => by
    dsimp only [φ]; split_ifs with c
    · exact run T N C loads E F A P κ I h y fit (valid P _ (ideal_support m).1).1 c.1 (ideal_support m).2
    · exact zero_le
  have main : overall T N C loads F A (fun κ f ω R r => ind (r.1 ∧ Right T N C (real κ f) ω R r.2 ∧ Good κ)) ≤
      F1 * (F2 * (.ofReal ((1 + 2 ^ (-182 : ℝ)) * x) + e)) ^ (639 / 640 : ℝ) + .ofReal (2 ^ (-140 : ℝ)) := by
    rw [plants]
    refine (mean_le_add_bad _ (g' := fun P => mean Made.law fun κ =>
      F1 * (F2 * (ind (KeyTest κ.s) * mean (Whole.ideal P κ.value) (φ P κ) + e)) ^ (639 / 640 : ℝ)) (B := fun P => ¬ Narrow P.bits)
      (fun P => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..)
      fun P _ narrow => mean_mono _ fun κ _ => (mirrored fit orders facts mirrors chains P κ).trans ?_).trans (add_le_add ?_ ?_)
    · by_cases good : Good κ
      · rw [ind_pos good, ind_pos good.2.2, one_mul, one_mul]
        exact laws P _ _ (not_not.1 narrow) good.2.1 (worth_le P κ)
      · rw [ind_neg good, zero_mul]; exact zero_le
    · simp only [mean_mul]
      gcongr
      refine (mean_mono _ fun P _ => mean_rpow_le _ _ (by norm_num) (by norm_num)).trans
        ((mean_rpow_le _ _ (by norm_num) (by norm_num)).trans ?_)
      simp only [mean_mul, mean_add_const]
      gcongr
    · exact (bits_mean fun u => ind (¬ Narrow u)).trans_le matrix
  have all := (front T N C loads E F A fit).trans_le ((events fit orders tested).trans (add_le_add main (add_le_add (add_le_add
    (add_le_add (mac T N C loads E F A fit) (forms T N C loads E F A _ fit within)) (items T N C loads E F A _ fit within)) tails)))
  have pos (y : ℝ) : (0 : ℝ) ≤ 2 ^ y := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (pos _), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (pos _), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at all
  refine all.trans ?_
  have small : (2 : ℝ) ^ (-140 : ℝ) + 2 ^ (-139.9 : ℝ) ≤ 2 ^ (-138.9 : ℝ) := by
    have : (2 : ℝ) ^ (-138.9 : ℝ) = 2 ^ (-139.9 : ℝ) + 2 ^ (-139.9 : ℝ) := by
      rw [← two_mul, show (-138.9 : ℝ) = 1 + -139.9 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
    rw [this]; gcongr <;> norm_num
  have factor : Real.exp (640 * 2 ^ (-11.88 : ℝ)) * ((1 + 2 ^ (-182 : ℝ)) * x + 2 ^ (-133.3 : ℝ)) ≤
      Real.exp (640 * 2 ^ (-11.87 : ℝ)) * (x + 2 ^ (-133.3 : ℝ)) := by
    have gap := two_rpow_gap (a := -11.88) (b := -11.87) (by norm_num)
    have low : (2 : ℝ) ^ (-182 : ℝ) ≤ 2 ^ (-11.88 : ℝ) := by gcongr <;> norm_num
    have one : Real.exp (640 * 2 ^ (-11.88 : ℝ)) * (1 + 2 ^ (-182 : ℝ)) ≤ Real.exp (640 * 2 ^ (-11.87 : ℝ)) := by
      refine le_trans (mul_le_mul_of_nonneg_left ((add_comm ..).trans_le (Real.add_one_le_exp _)) (Real.exp_pos _).le) ?_
      rw [← Real.exp_add]; gcongr; nlinarith [pos (-11.88)]
    nlinarith [mul_le_mul_of_nonneg_right one x0, mul_le_mul_of_nonneg_right one (pos (-133.3)),
      mul_nonneg (mul_nonneg (Real.exp_pos (640 * 2 ^ (-11.88 : ℝ))).le (pos (-182))) (pos (-133.3))]
  have := Real.rpow_le_rpow (by positivity) factor (show (0 : ℝ) ≤ 639 / 640 by norm_num)
  have := mul_le_mul_of_nonneg_left this (Real.exp_pos (2 ^ (-13.4 : ℝ))).le
  unfold checks price
  push_cast
  have split (n : ℝ) : 3 * n / (P' : ℝ) ^ 12 = n / P' ^ 12 + 2 * n / P' ^ 12 := by ring
  have two : 2 / (P' : ℝ) ^ 3 = 1 / P' ^ 3 + 1 / P' ^ 3 := by ring
  rw [split, two]; linarith

theorem price_mono {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : price x ≤ price y := by
  unfold price; gcongr
theorem unforgeable_of (down : ToIdeal) (costs : Costs) : Unforgeable := fun T N C loads E F ε A qH M h1 h2 h3 h4 blind right counted => by
  obtain ⟨same, -, fit, -⟩ := tied_seeds_after_ideal_keygen E F T N C seeds (tied T N C loads F A) blind
  refine (down T N C loads E F A qH M h1 h2 h3 counted).trans (add_le_add_right (price_mono (Env.pr_nonneg ..) ((same _ fit).trans_le ?_)) _)
  refine (answered_after_ideal_keygen E F T N C _ Tamper.Release.Opens).trans ?_
  exact unforgeable_after_ideal_keygen E F T N C ε _ _ _ h1 h2 h3 h4 right
    (costs T N C loads E F A qH M counted (untied T N C loads F A) (by simp))
end Graupel.Keygen.Whole.Join
