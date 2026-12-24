import Graupel.Adaptive.Keygen.Proof.Back.Counts
/-! # The way back: a win beside a norm bit 0 -/
noncomputable section
namespace Graupel.Adaptive.After.Exact
open Classical Function Common Graupel.Falls Graupel.Proof
open Graupel.Keygen.Whole (Made Halves)
open Graupel.Adaptive.Keygen.Back (toRows trueRows dummies judged longRate toLong)
open scoped ENNReal

/-- The chance of a key-only forger. -/
def wins (B : Ladder.KeyOnly .rom) : ℝ≥0∞ := .ofReal (World.rom.nma65 true B)
theorem wins_eq (B : Ladder.KeyOnly .rom) : wins B = mean (unif (Rho × Mat)) fun a => mean Stock.key fun s =>
    World.rom.env.law (B (a, image a.2 s) >>= fun f => accepts World.rom.hash 55 (.of a (image a.2 s)) f.1 f.2) True := by
  refine (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).trans ?_
  refine (congrArg (· True) (Env.law_sample_seq ..)).trans ((PMF.bind_apply ..).trans (mean_congr _ fun a _ => ?_))
  exact (congrArg (· True) (Env.law_sample_seq ..)).trans (PMF.bind_apply ..)
theorem wins_real (B) : (wins B).toReal = World.rom.nma65 true B := ENNReal.toReal_ofReal (Env.pr_nonneg ..)
theorem wins_le_one (B) : wins B ≤ 1 := ENNReal.ofReal_le_one.2 (Env.pr_le_one ..)
/-- A forger's own draw may come first. -/
theorem wins_draw {β : Type} (μ : PMF β) (B : β → Ladder.KeyOnly .rom) :
    wins (fun i => sample μ >>= fun b => B b i) = mean μ fun b => wins (B b) := by
  simp only [wins_eq]
  rw [mean_comm μ]
  refine mean_congr _ fun a _ => ?_
  rw [mean_comm μ]
  exact mean_congr _ fun s _ => (congrArg (· True) (Env.law_sample_seq ..)).trans (PMF.bind_apply ..)
theorem tries_step {n p t b : ℝ} (n0 : 0 ≤ n) (p0 : 0 ≤ p) (p1 : p ≤ 1) (b0 : 0 ≤ b) (h : n * b ≤ (n * p + 1) * t) :
    (n + 1) * b ≤ ((n + 1) * p + 1) * ((1 - p) * t + b) := by
  have pos : 0 < n * p + 1 := by positivity
  refine le_of_mul_le_mul_left ?_ pos
  have a := mul_le_mul_of_nonneg_left h (mul_nonneg (show 0 ≤ (n + 1) * p + 1 by positivity) (sub_nonneg.2 p1))
  nlinarith [mul_nonneg (mul_nonneg p0 b0) (show 0 ≤ n + 1 by positivity)]
/-- Up to n draws find a marked value with chance n p / (n p + 1) or more. -/
theorem tries {β : Type} (μ : PMF β) (good : β → Prop) (f : β → Option β) (yes : ∀ b, good b → f b = none) (no : ∀ b, ¬ good b → f b = some b)
    (K : Option β → Ladder.KeyOnly .rom) (n : ℕ) :
    n * (mean μ fun b => ind (¬ good b) * wins (K (some b))).toReal ≤ (n * (mean μ fun b => ind (¬ good b)).toReal + 1) *
      (wins fun i => firstSome (f <$> sample μ) n >>= fun o => K o i).toReal := by
  have fin {g : β → ℝ≥0∞} (h : ∀ b, g b ≤ 1) : mean μ g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun b _ => h b)
  have f1 := fin fun b => ind_le_one (¬ good b)
  have f2 := fin fun b => ind_le_one (good b)
  have f3 := fin fun b => mul_le_one' (ind_le_one (¬ good b)) (wins_le_one (K (some b)))
  have sum : (mean μ fun b => ind (good b)).toReal = 1 - (mean μ fun b => ind (¬ good b)).toReal := by
    rw [eq_sub_iff_add_eq, ← ENNReal.toReal_add f2 f1, ← mean_add, mean_congr _ (g' := fun _ => 1) fun b _ => by
      by_cases e : good b <;> simp [ind, e], mean_const, ENNReal.toReal_one]
  induction n with
  | zero => simp
  | succ n ih =>
    generalize hw : (wins fun i => firstSome (f <$> sample μ) n >>= fun o => K o i) = w at ih
    have w1 : w ≠ ⊤ := hw ▸ ENNReal.ofReal_ne_top
    have step : (wins fun i => firstSome (f <$> sample μ) (n + 1) >>= fun o => K o i) =
        w * (mean μ fun b => ind (good b)) + mean μ fun b => ind (¬ good b) * wins (K (some b)) := by
      refine (wins_draw μ fun b i => ((f b).elim
        (firstSome (f <$> sample μ) n) fun a => pure (some a)) >>= fun o => K o i).trans ?_
      rw [← mean_mul, ← mean_add]
      refine mean_congr _ fun b _ => ?_
      by_cases e : good b
      · simp only [yes b e, ind_pos e, ind_neg (not_not.2 e), mul_one, zero_mul, add_zero]; exact hw
      · simp only [no b e, ind_pos e, ind_neg e, mul_zero, one_mul, zero_add]; rfl
    rw [step, ENNReal.toReal_add (ENNReal.mul_ne_top w1 f2) f3, ENNReal.toReal_mul, sum, mul_comm w.toReal, Nat.cast_succ]
    exact tries_step n.cast_nonneg ENNReal.toReal_nonneg (sub_nonneg.1 (sum ▸ ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg ih
/-- The norm bit reads sk alone. -/
theorem norm_bit (sk ok g s) : (⟨sk, ok, g, s⟩ : Made).bit 0 = (⟨sk, 0, 0, 0⟩ : Made).bit 0 := by
  have e : (⟨sk, ok, g, s⟩ : Made).tested 0 = (⟨sk, 0, 0, 0⟩ : Made).tested 0 := by
    simp only [Made.tested, Made.value, Matrix.cons_val_zero]
  unfold Made.bit
  rw [e]
attribute [local irreducible] Law.Calls Leaves firstSome in
theorem long_of (ends : Keygen.Back.Ends) : Keygen.Back.Long := fun rel S n b few top => by
  let K (κ : Made) (a : Halves) : Ladder.KeyOnly .rom := (Keygen.Back.toForger rel).run (Keygen.Back.fresh ((toRows κ.s a (trueRows κ a)).run S))
  let L : Option Parts → Ladder.KeyOnly .rom := fun o i => o.elim (pure ([], ⟨[], 0, fun _ => false⟩)) fun sk =>
    sample (coefficientsOf ternary) >>= fun ok => sample (each 5 fun _ => lockSecret) >>= fun g => sample Keygen.Back.keyed >>= fun s =>
      sample (unif Halves) >>= fun a => K ⟨sk, ok, g, s⟩ a i
  let good (sk : Parts) : Prop := (⟨sk, 0, 0, 0⟩ : Made).bit 0 = 1
  have c0 : 0 ≤ Keygen.Back.factor rel := by unfold Keygen.Back.factor; split_ifs <;> positivity
  have one (κ : Made) (a) : judged rel κ.s a (trueRows κ a) S ≤ .ofReal (Keygen.Back.factor rel) * wins (K κ a) + .ofReal (2 ^ (-197 : ℝ)) :=
    (ENNReal.ofReal_le_ofReal (ends rel _ n (calls_fresh (calls_rows _ _ _ b)) (hinted_fresh (hinted_rows _ _ _ few)) top
      (short_fresh (short_rows _ _ _ S)))).trans (ENNReal.ofReal_add_le.trans (add_le_add_left (ENNReal.ofReal_mul c0).le _))
  have all (sk) : wins (L (some sk)) = mean (coefficientsOf ternary) fun ok => mean (each 5 fun _ => lockSecret) fun g =>
      mean Keygen.Back.keyed fun s => mean (unif Halves) fun a => wins (K ⟨sk, ok, g, s⟩ a) :=
    (wins_draw ..).trans (mean_congr _ fun _ _ => (wins_draw ..).trans (mean_congr _ fun _ _ =>
      (wins_draw ..).trans (mean_congr _ fun _ _ => wins_draw ..)))
  have many := tries (partsOf sparseTernary) good (fun sk => if (⟨sk, 0, 0, 0⟩ : Made).bit 0 = 1 then none else some sk)
    (fun _ e => if_pos e) (fun _ e => if_neg e) L (2 ^ 20)
  have rate : (mean (partsOf sparseTernary) fun sk => ind (¬ good sk)).toReal = longRate :=
    congrArg _ (mean_congr _ fun sk _ => by by_cases e : good sk; exacts [(ind_neg (not_not.2 e)).trans (if_pos e).symm, (ind_pos e).trans (if_neg e).symm])
  have top1 : (mean (partsOf sparseTernary) fun sk => ind (¬ good sk)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun b _ => ind_le_one _)
  have top2 : (mean (partsOf sparseTernary) fun sk => ind (¬ good sk) * wins (L (some sk))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun b _ => mul_le_one' (ind_le_one _) (wins_le_one _))
  rw [wins_real, rate] at many
  replace many := many.trans_eq (congrArg (_ * World.rom.nma65 true ·) (show _ = toLong rel S from rfl))
  refine le_trans (b := .ofReal (Keygen.Back.factor rel) * (mean (partsOf sparseTernary) fun sk => ind (¬ good sk) * wins (L (some sk))) +
    .ofReal (2 ^ (-197 : ℝ)) * mean (partsOf sparseTernary) fun sk => ind (¬ good sk)) ?_ ?_
  · rw [← mean_mul, ← mean_mul, ← mean_add, dummies]
    simp only [mean_bind', mean_pure']
    refine mean_mono _ fun sk _ => ?_
    by_cases e : good sk
    · refine le_trans (b := 0) (mean_le _ fun ok _ => mean_le _ fun g _ => mean_le _ fun s _ => ?_) zero_le
      rw [ind_neg (not_not.2 ((norm_bit sk ok g s).trans e)), zero_mul]
    rw [ind_pos e, one_mul, mul_one, all, ← mean_mul, ← mean_const (coefficientsOf ternary) (.ofReal (2 ^ _)), ← mean_add]
    refine mean_mono _ fun ok _ => ?_
    rw [← mean_mul, ← mean_const (each 5 fun _ => lockSecret) (.ofReal (2 ^ _)), ← mean_add]
    refine mean_mono _ fun g _ => ?_
    rw [← mean_mul, ← mean_const Keygen.Back.keyed (.ofReal (2 ^ _)), ← mean_add]
    refine mean_mono _ fun s _ => (mul_le_of_le_one_left' (ind_le_one _)).trans ?_
    rw [← mean_mul, ← mean_const (unif Halves) (.ofReal (2 ^ _)), ← mean_add]
    exact mean_mono _ fun a _ => one ⟨sk, ok, g, s⟩ a
  · rw [← ENNReal.ofReal_toReal top1, ← ENNReal.ofReal_toReal top2, rate, ← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg c0 ENNReal.toReal_nonneg) (mul_nonneg (by positivity) (rate ▸ ENNReal.toReal_nonneg))]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (2 : ℝ) ^ (-20 : ℝ) = 1 / 2 ^ 20 := by rw [Real.rpow_neg zero_le_two, one_div]; norm_num
    have small : (0 : ℝ) ≤ 2 ^ (-197 : ℝ) := by positivity
    push_cast at many
    generalize (2 : ℝ) ^ (-197 : ℝ) = z at small ⊢
    have := mul_le_mul_of_nonneg_left many c0
    rw [e]
    linarith
end Graupel.Adaptive.After.Exact
theorem Graupel.Adaptive.Keygen.Back.long : Graupel.Adaptive.Keygen.Back.Ends → Graupel.Adaptive.Keygen.Back.Long :=
  Graupel.Adaptive.After.Exact.long_of
