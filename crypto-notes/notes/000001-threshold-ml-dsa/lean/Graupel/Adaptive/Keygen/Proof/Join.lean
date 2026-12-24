import Graupel.Adaptive.Keygen.Proof.Tight
import Graupel.Adaptive.Keys.Main
import Graupel.Keygen.Whole.Proof.Join
/-! # Key generation under adaptive corruption: the steps give the claims -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Join
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Draw Made Lead Others Public Ideal Coin tuple Free Narrow Laws Valid Tails TailMatrix checks price)
open Graupel.Keygen.Whole.Join (ideal_support bits_mean price_mono)
open Graupel.Keygen.Checks (P')
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk Keygen.Whole.places Keygen.Whole.group
variable {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E} {c : Count} {B : (solo T N h F c).Adversary}

/-! ## The end of a run -/
/-- The state is orderly on a table that holds the answers of t, and a win comes after the change. -/
def Ends (T N : ℕ) (h : Party) (t : Answers) (r : Prop × Solo) : Prop :=
  (r.1 → r.2.changed) ∧ ∃ t', Orderly T N h r.2 t' ∧ ∀ z a, t z = some a → t' z = some a
theorem ends (fit : Fit T N h) (orders : Orders) {t L ω R y} : ∀ r ∈ (outcome T N h F c B t L ω R y).support, Ends T N h t r := by
  intro r m₀
  obtain ⟨start, step, -⟩ := orders T N h E F fit
  obtain ⟨r', m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₀
  obtain ⟨a, ha, m₂⟩ := mem_lawWith_seq.1 m₁
  obtain ⟨b, hb, m₃⟩ := mem_lawWith_seq.1 m₂
  obtain rfl := mem_lawWith_pure.1 m₃
  obtain ⟨b', -, rfl⟩ := mem_lawWith_map.1 hb
  have := lawWith_serve_inv (Inv := fun s t' => Good T N h F (L.whole ω R) (s, t') ∧ ∀ z a, t z = some a → t' z = some a)
    (fun x s t' hu r hr => let ⟨g, l⟩ := step _ R.keys x (s, t') hu.1 _ ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
      ⟨g, fun z a e => l.table z a (hu.2 z a e)⟩) (B ()) ⟨start .., fun _ _ => id⟩ _ ha
  exact ⟨And.left, a.2, this.1.order, this.2⟩
/-- The secrets pass both tests and the tails. -/
def Sound (κ : Made) : Prop := κ.bit = 1 ∧ Keygen.Whole.Bounded κ.value ∧ KeyTest κ.s
def Right (T N : ℕ) (L : Lead) (ω : Fin 4 → Coin) (R : Others) (s : Solo) : Prop :=
  TrueForms L ω R s ∧ ¬ (upload T N L ω R s.view).False T
theorem overall_mono {φ ψ} (e : ∀ κ f ω R, ∀ r ∈ (outcome T N h F c B (fun _ => none) (Keygen.Whole.real κ f) ω R 0).support,
    φ κ f ω R r ≤ ψ κ f ω R r) : overall T N h F c B φ ≤ overall T N h F c B ψ :=
  mean_mono _ fun κ _ => mean_mono _ fun f _ => mean_mono _ fun ω _ => mean_mono _ fun R _ => mean_mono _ (e κ f ω R)
theorem overall_add (φ ψ) : overall T N h F c B (fun κ f ω R r => φ κ f ω R r + ψ κ f ω R r) =
    overall T N h F c B φ + overall T N h F c B ψ := by simp only [overall, mean_add]

/-- A win is a win on a true upload with good secrets, or one of four events. -/
theorem events (fit : Fit T N h) (orders : Orders) (tested : Tested) :
    overall T N h F c B (fun _ _ _ _ r => ind r.1) ≤
      overall T N h F c B (fun κ f ω R r => ind (r.1 ∧ Right T N (Keygen.Whole.real κ f) ω R r.2 ∧ Sound κ)) +
      (overall T N h F c B (fun κ f ω R r => ind (FalseRow (Keygen.Whole.real κ f) ω R r.2)) +
      overall T N h F c B (fun κ f ω R r => ind (FalseForm (Keygen.Whole.real κ f) ω R r.2)) +
      overall T N h F c B (fun κ f ω R r => ind (FalseItem T N (Keygen.Whole.real κ f) ω R r.2)) +
      mean Made.law fun κ => ind (κ.bit = 1 ∧ ¬ (Keygen.Whole.Bounded κ.value ∧ KeyTest κ.s))) := by
  have e : (mean Made.law fun κ => ind (κ.bit = 1 ∧ ¬ (Keygen.Whole.Bounded κ.value ∧ KeyTest κ.s))) =
      overall T N h F c B fun κ _ _ _ _ => ind (κ.bit = 1 ∧ ¬ (Keygen.Whole.Bounded κ.value ∧ KeyTest κ.s)) := by
    simp only [overall, mean_const]
  rw [e, ← overall_add, ← overall_add, ← overall_add, ← overall_add]
  refine overall_mono fun κ f ω R r m => ?_
  obtain ⟨st, t, ord, -⟩ := ends fit orders r m
  refine (ind_mono fun won => ?_).trans ((ind_or_le _ _).trans (add_le_add_right ((ind_or_le _ _).trans (add_le_add_left
    ((ind_or_le _ _).trans (add_le_add_left (ind_or_le _ _) _)) _)) _))
  have s := st won
  by_cases row : Keygen.Whole.rowGap (Keygen.Whole.real κ f) ω R r.2.view ≠ 0 ∨ r.2.view.coin ≠ ω
  · exact .inr (.inl (.inl (.inl ⟨s, row⟩)))
  simp only [not_or, ne_eq, not_not] at row
  by_cases form : ∃ x, Keygen.Whole.gap (Keygen.Whole.real κ f) ω R r.2.view x ≠ 0
  · exact .inr (.inl (.inl (.inr ⟨s, row.2, row.1, form⟩)))
  simp only [not_exists, ne_eq, not_not] at form
  obtain ⟨bit, -, sized⟩ := tested T N _ ω R _ _ _ (one_le_two.trans fit.1)
    ((orders T N h E F fit).2.2 _ _ ord (ord.changed s).1) form
  by_cases good : Keygen.Whole.Bounded κ.value ∧ KeyTest κ.s
  · by_cases item : (upload T N (Keygen.Whole.real κ f) ω R r.2.view).False T
    · exact .inr (.inl (.inr ⟨⟨s, row.2, form⟩, sized good.1, item⟩))
    · exact .inl ⟨won, ⟨⟨s, row.2, form⟩, item⟩, bit, good⟩
  · exact .inr (.inr ⟨bit, good⟩)

theorem planted_holds (P : Public) : planted P (.inl (.inl (.expandA P.table.ρ))) = some P.A ∧
    planted P (.inl (.inl (.halvesSk P.table.seed))) = some P.halves.1 ∧
    planted P (.inl (.inl (.halvesOk P.table.seed))) = some P.halves.2 := by
  simp [planted, opened, update_of_ne]
theorem worth_le (P κ X) : worth T N h F c B P κ X ≤ 1 := mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..

/-- On fixed public values and secrets, the real run is bounded by the run on stand-ins. -/
theorem mirrored (fit : Fit T N h) (orders : Orders) (facts : Facts) (mirrors : Mirrors) (chains : Keygen.Whole.Chains) (P : Public) (κ : Made) :
    (mean Draw.law fun f => mean Others.law fun R => mean (outcome T N h F c B (planted P) (Keygen.Whole.real κ f) P.coin R 0)
      fun r => ind (r.1 ∧ Right T N (Keygen.Whole.real κ f) P.coin R r.2 ∧ Sound κ)) ≤
    ind (Sound κ) * mean Draw.law fun f => worth T N h F c B P κ (tuple P κ.value f) := by
  by_cases good : Sound κ
  swap
  · simp only [good, and_false, ind_false, mean_const, zero_le]
  rw [ind_pos good, one_mul]
  refine mean_mono _ fun f hf => le_trans (mean_mono _ fun R _ => ?_)
    (mirrors T N h E F c B fit P κ f (fun R v => Keygen.Whole.Fine P κ (tuple P κ.value f) R v ∧ v.coin = P.coin) good.1 fun _ _ => rfl)
  refine mean_ind_mono _ fun r m ⟨won, ⟨⟨s, coin, _⟩, item⟩, _⟩ =>
    ⟨won, coin, facts T N P κ f R _ fit.1 (fit.2.1.trans fit.2.2.1) good.2.1 (chains.2 P _ f hf) ?_ item, coin⟩
  obtain ⟨-, t, ord, grows⟩ := ends fit orders r m
  obtain ⟨-, -, ⟨e1, e2⟩, ⟨a1, a2, a3, -⟩, -⟩ := (orders T N h E F fit).2.2 _ _ ord (ord.changed s).1
  obtain ⟨p1, p2, p3⟩ := planted_holds P
  rw [coin] at e1 e2
  have p1 := grows _ _ p1; have p2 := grows _ _ p2; have p3 := grows _ _ p3
  generalize r.2.view = v at *
  obtain ⟨_, _, ⟨⟨ρ, t, seed, b, b'⟩, A, a, a'⟩, _⟩ := v
  dsimp only at e1 e2 a1 a2 a3
  subst e1 e2
  obtain rfl := Option.some.inj (a1.symm.trans p1)
  obtain rfl := Option.some.inj (a2.symm.trans p2)
  obtain rfl := Option.some.inj (a3.symm.trans p3)
  rfl

/-- The figures of the steps give the terms of the claim. -/
theorem figures {y x : ℝ} (n : ℕ) (x0 : 0 ≤ x) (all : ENNReal.ofReal y ≤
    .ofReal (Real.exp (2 ^ (-13.4 : ℝ))) * (.ofReal (Real.exp (640 * 2 ^ (-11.88 : ℝ))) *
      (.ofReal ((1 + 2 ^ (-182 : ℝ)) * x) + .ofReal (2 ^ (-144 : ℝ) + 2 ^ (-133.3 : ℝ)))) ^ (639 / 640 : ℝ) + .ofReal (2 ^ (-140 : ℝ)) +
    (.ofReal (1 / P' ^ 3) + .ofReal (1 / P' ^ 3 + n / P' ^ 12) +
      .ofReal (2 ^ (-136.26 : ℝ) + 2 ^ (-133.88 : ℝ) + 2 * n / P' ^ 12) + .ofReal (2 ^ (-139.9 : ℝ)))) :
    y ≤ checks n + price x := by
  have pos (y : ℝ) : (0 : ℝ) ≤ 2 ^ y := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (pos _), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at all
  refine all.trans ?_
  have small : (2 : ℝ) ^ (-140 : ℝ) + 2 ^ (-139.9 : ℝ) ≤ 2 ^ (-138.9 : ℝ) := by
    have : (2 : ℝ) ^ (-138.9 : ℝ) = 2 ^ (-139.9 : ℝ) + 2 ^ (-139.9 : ℝ) := by
      rw [← two_mul, show (-138.9 : ℝ) = 1 + -139.9 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
    rw [this]; gcongr <;> norm_num
  have factor : Real.exp (640 * 2 ^ (-11.88 : ℝ)) * ((1 + 2 ^ (-182 : ℝ)) * x + (2 ^ (-144 : ℝ) + 2 ^ (-133.3 : ℝ))) ≤
      Real.exp (640 * 2 ^ (-11.87 : ℝ)) * (x + 2 ^ (-133.3 : ℝ)) := by
    have gap := Keygen.Whole.Join.two_rpow_gap (a := -11.88) (b := -11.87) (by norm_num)
    have step : (2 : ℝ) ^ (-10.7 : ℝ) ≤ 4 * 2 ^ (-11.88 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos]; gcongr <;> norm_num
    have low : (2 : ℝ) ^ (-182 : ℝ) ≤ 2 ^ (-10.7 : ℝ) := by gcongr <;> norm_num
    have one : Real.exp (640 * 2 ^ (-11.88 : ℝ)) * (1 + 2 ^ (-10.7 : ℝ)) ≤ Real.exp (640 * 2 ^ (-11.87 : ℝ)) := by
      refine le_trans (mul_le_mul_of_nonneg_left ((add_comm ..).trans_le (Real.add_one_le_exp _)) (Real.exp_pos _).le) ?_
      rw [← Real.exp_add]; gcongr; nlinarith [pos (-11.88)]
    have tail : (2 : ℝ) ^ (-144 : ℝ) = 2 ^ (-10.7 : ℝ) * 2 ^ (-133.3 : ℝ) := by rw [← Real.rpow_add two_pos]; norm_num
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      ((mul_assoc ..).symm.trans_le (mul_le_mul_of_nonneg_right one (add_nonneg x0 (pos _))))
    rw [tail]; nlinarith [mul_le_mul_of_nonneg_right low x0]
  have := Real.rpow_le_rpow (by positivity) factor (show (0 : ℝ) ≤ 639 / 640 by norm_num)
  have := mul_le_mul_of_nonneg_left this (Real.exp_pos (2 ^ (-13.4 : ℝ))).le
  unfold checks price
  have split (n : ℝ) : 3 * n / (P' : ℝ) ^ 12 = n / P' ^ 12 + 2 * n / P' ^ 12 := by ring
  have two : 2 / (P' : ℝ) ^ 3 = 1 / P' ^ 3 + 1 / P' ^ 3 := by ring
  rw [split, two]; linarith

theorem oneParty_of (front : Front) (plants : Plants) (orders : Orders) (mac : MacCheck) (forms : FormCheck) (tested : Tested)
    (items : ItemCheck) (facts : Facts) (mirrors : Mirrors) (run : IdealRun) (start : IdealStart) (reseeds : Reseeds)
    (chains : Keygen.Whole.Chains) (laws : Laws) (valid : Valid) (tails : Tails) (matrix : TailMatrix) : OneParty :=
  fun T N h E F c B n h1 h2 h3 h4 blind within => by
  have fit : Fit T N h := ⟨h1, h2, h3, h4⟩
  rw [Solo.forger, ← reseeds T N E F c _ blind]
  set x := tied T N F c ((toIdeal T N h F).run B)
  set F1 := ENNReal.ofReal (Real.exp (2 ^ (-13.4 : ℝ))); set F2 := ENNReal.ofReal (Real.exp (640 * 2 ^ (-11.88 : ℝ)))
  set e := ENNReal.ofReal (2 ^ (-144 : ℝ) + 2 ^ (-133.3 : ℝ))
  let φ (P : Public) (κ : Made) (I : Ideal) := if Tight I κ.value ∧ Free κ.value I.tuple then worth T N h F c B P κ I.tuple else 0
  have ideal := start T N h E F c B fit φ fun P κ I m t d => by
    dsimp only [φ]; split_ifs with u
    · exact run T N h E F c B fit P κ I t d (valid P _ (ideal_support m).1).1 u.1
    · exact zero_le
  have main : overall T N h F c B (fun κ f ω R r => ind (r.1 ∧ Right T N (Keygen.Whole.real κ f) ω R r.2 ∧ Sound κ)) ≤
      F1 * (F2 * (.ofReal ((1 + 2 ^ (-182 : ℝ)) * x) + e)) ^ (639 / 640 : ℝ) + .ofReal (2 ^ (-140 : ℝ)) := by
    rw [plants T N h E F c B fit]
    refine (mean_le_add_bad _ (g' := fun P => mean Made.law fun κ =>
      F1 * (F2 * (ind (KeyTest κ.s) * mean (Keygen.Whole.ideal P κ.value) (φ P κ) + e)) ^ (639 / 640 : ℝ))
      (B := fun P => ¬ Narrow P.bits)
      (fun P => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..)
      fun P _ narrow => mean_mono _ fun κ _ => (mirrored fit orders facts mirrors chains P κ).trans ?_).trans (add_le_add ?_ ?_)
    · by_cases good : Sound κ
      · rw [ind_pos good, ind_pos good.2.2, one_mul, one_mul]
        refine (laws P _ _ (not_not.1 narrow) good.2.1 (worth_le P κ)).trans ?_
        dsimp only [e]
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc]
        gcongr
        refine (mean_le_add_bad _ (B := fun I => ¬ Tight I κ.value) (fun I => ?_) fun I _ u => ?_).trans
          (add_le_add_right (tight_rare P _) _)
        · split_ifs; exacts [worth_le .., zero_le_one]
        · dsimp only [φ]
          split_ifs with a b
          exacts [le_rfl, (b ⟨not_not.1 u, a.2⟩).elim, zero_le, le_rfl]
      · rw [ind_neg good, zero_mul]; exact zero_le
    · simp only [mean_mul]
      gcongr
      refine (mean_mono _ fun P _ => mean_rpow_le _ _ (by norm_num) (by norm_num)).trans
        ((mean_rpow_le _ _ (by norm_num) (by norm_num)).trans ?_)
      simp only [mean_mul, mean_add_const]
      gcongr
    · exact (bits_mean fun u => ind (¬ Narrow u)).trans_le matrix
  exact figures n (Env.pr_nonneg ..) ((front T N h E F c B fit).trans_le ((events fit orders tested).trans (add_le_add main
    (add_le_add (add_le_add (add_le_add (mac T N h E F c B fit) (forms T N h E F c B fit _ within))
      (items T N h E F c B fit _ within)) tails))))

/-! ## The sum over the uploaders -/
theorem toIdeal_of (splits : Splits) (one : OneParty) (calls : GuessCalls) : ToIdeal :=
  fun T N loads D E F c A qH M h1 h2 h3 blind counted => by
  refine (splits T N loads D E F c A h2 h3 (one_le_two.trans h1)).trans (sum_le_sum fun h m => ?_)
  exact_mod_cast one T N h E F c _ _ h1 h2 h3 (mem_filter.1 m).2 blind (calls T N loads D E F c A qH M h counted)
section
variable {A : After.Adversary After.ideal F T N} {ε : ℝ} {q m : ℕ} (h1 : 1 ≤ T) (h2 : T ≤ N) (h3 : N ≤ 128) (ε0 : 0 ≤ ε)
  (right : IdealKeygen.Correct E ε) (few : After.Bounded F T N A q m)
include h1 h2 h3 ε0 right few
/-- Three of the five bounds after the ideal key generation are those of the counts. -/
theorem after_le (c : Count) : after T N F c A ≤ After.limit F T N A After.drawn After.Ideal.table c.late ε q m := by
  obtain ⟨a, b, d, -⟩ := unforgeable_after_ideal_keygen E F T N A ε q m h1 h2 h3 ε0 right few
  cases c
  exacts [a, b, d]
omit h1 h2 h3 ε0 right few in
/-- The bound after the ideal key generation with two terms replaced. -/
def limitWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) (A : After.Adversary After.ideal F T N) (rel : Bool)
    (ε : ℝ) (q m : ℕ) : ℝ := let S := After.central F T N A
  bound (calls q m) ε (After.advCollision F T N A + calls q m / 2 ^ 256)
    (After.Ideal.table rel S + x ((After.Solver.generator After.drawn F T N rel).run A ()) + After.advLock rel After.drawn S)
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * y ((After.Solver.forger After.drawn F T N rel).run A))
theorem after_with {x y} (u : After.AllWith x y) (c : Count) : after T N F c A ≤ limitWith x y A c.late ε q m := by
  obtain ⟨a, b, d, -⟩ := u.2.1 E F T N A ε q m h1 h2 h3 ε0 right few
  cases c
  exacts [a, b, d]
end
theorem price_after {A : After.Adversary After.ideal F T N} {y : ℝ} (l : after T N F c A ≤ y) : price (after T N F c A) ≤ price y :=
  price_mono (Env.pr_nonneg ..) l
section
variable (one : OneParty) (fit : Fit T N h) (blind : IdealKeygen.Blind E) {ε : ℝ} (ε0 : 0 ≤ ε) (right : IdealKeygen.Correct E ε)
  {n q m : ℕ} (within : Law.Calls (fun _ => true) (B ()) n) (few : After.Bounded F T N (Solo.forger T N F c h B) q m)
include one fit blind ε0 right within few
/-- The whole bound for any adversary in the game with one party. -/
theorem solo_le : (solo T N h F c).chance N (others N h) B ≤
    checks n + price (After.limit F T N (Solo.forger T N F c h B) After.drawn After.Ideal.table c.late ε q m) :=
  (one T N h E F c B n fit.1 fit.2.1 fit.2.2.1 fit.2.2.2 blind within).trans
    (add_le_add_right (price_after (after_le (one_le_two.trans fit.1) fit.2.1 fit.2.2.1 ε0 right few c)) _)
theorem solo_with {x y} (u : After.AllWith x y) : (solo T N h F c).chance N (others N h) B ≤
    checks n + price (limitWith x y (Solo.forger T N F c h B) c.late ε q m) :=
  (one T N h E F c B n fit.1 fit.2.1 fit.2.2.1 fit.2.2.2 blind within).trans
    (add_le_add_right (price_after (after_with (one_le_two.trans fit.1) fit.2.1 fit.2.2.1 ε0 right few u c)) _)
end
theorem unforgeable_of (down : ToIdeal) (costs : Costs) : Unforgeable := fun T N loads D E F c A qH M h1 h2 h3 blind counted _ ε0 right =>
  (down T N loads D E F c A qH M h1 h2 h3 blind counted).trans (sum_le_sum fun h _ => add_le_add_right
    (price_after (after_le (one_le_two.trans h1) h2 h3 ε0 right (costs T N loads D E F c A qH M h counted) c)) _)
theorem with_of (down : ToIdeal) (costs : Costs) {x y} (u : After.AllWith x y) : UnforgeableWith x y :=
  fun T N loads D E F c A qH M h1 h2 h3 blind counted _ ε0 right =>
  (down T N loads D E F c A qH M h1 h2 h3 blind counted).trans (sum_le_sum fun h _ => add_le_add_right
    (price_after (after_with (one_le_two.trans h1) h2 h3 ε0 right (costs T N loads D E F c A qH M h counted) u c)) _)
theorem fromStandard_of (down : ToIdeal) (costs : Costs) : FromStandard := fun x m =>
  ⟨fun y n => with_of down costs ((After.from_standard x m).1 y n),
    fun p pre S a b => with_of down costs ((After.from_standard x m).2 p pre S a b)⟩
end Graupel.Adaptive.Keygen.Join
