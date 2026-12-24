import RimeCapped.Levers.Proof.Rejection.Levels
import RimeCapped.Levers.Proof.Rejection.OldCounts
import Rime.Proof.Figures.EvenTail
/-! # A search for a fit value in place of an exact draw -/
noncomputable section
namespace RimeCapped.Levers.Reject
open Classical Finset Function Real Common Levers.Row RimeCapped.Reject
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {g : Seed → Out} {x : Pair}

/-- An exact draw of a value that passes lies below n tries, but for the chance that all fail. -/
theorem given_le_tries {α : Type} (p : PMF α) (E : α → Prop) {ψ : Option α → ℝ≥0∞} (h : ∀ v, ψ v ≤ 1) : ∀ n,
    mean (given p E) (fun a => ψ (some a)) ≤ mean (tries (p.map fun a => if E a then some a else none) n) ψ + p.toOuterMeasure {a | ¬ E a} ^ n
  | 0 => (mean_le_one _ fun _ => h _).trans (by rw [pow_zero]; exact le_add_self)
  | n + 1 => by
    have ih := given_le_tries p E h n
    set m := mean (given p E) fun a => ψ (some a)
    set T := mean (tries (p.map fun a => if E a then some a else none) n) ψ
    have e : mean (tries (p.map fun a => if E a then some a else none) (n + 1)) ψ = p.toOuterMeasure {a | E a} * m + p.toOuterMeasure {a | ¬ E a} * T := by
      rw [tries, mean_bind', mean_map, mul_mean_given, ← mean_ind, ← mean_mul_const, ← mean_add]
      exact congrArg _ (funext fun a => by by_cases c : E a <;> simp [c, ind, T])
    rw [e, add_assoc, pow_succ', ← mul_add]
    refine le_trans (le_of_eq ?_) (add_le_add_right (mul_le_mul_right ih _) _)
    rw [← add_mul, ← mean_ind, ← mean_ind, mean_ind_add_not, one_mul]
/-- All 2^19 tries fail with a chance of at most 2^-300. -/
theorem tries_fail (F : Fit ρ κ) (hg : Even ρ g) : (unif Out).toOuterMeasure {o | ¬ ρ.Fits (chal g o)} ^ 2 ^ 19 ≤ .ofReal (1 / 2 ^ 300) := by
  have s : (1 - 1 / 2 ^ 74) * (1 / 2 ^ 11) ≤ (1 - 1 / 2 ^ 74) * fitShare ρ := mul_le_mul_of_nonneg_left F.pick.2.2.2.2 (by norm_num)
  have h : (unif Out).toOuterMeasure {o | ¬ ρ.Fits (chal g o)} ≤ .ofReal (exp (-(1 / 2 ^ 12 + 1 / 2 ^ 13 + 1 / 2 ^ 14))) := by
    have e := mean_ind_add_not (unif Out) fun o => ρ.Fits (chal g o)
    rw [mean_ind, mean_ind] at e
    refine (ENNReal.add_le_add_iff_left (a := .ofReal ((1 - 1 / 2 ^ 74) * (1 / 2 ^ 11))) ENNReal.ofReal_ne_top).1
      ((add_le_add_left ((ENNReal.ofReal_le_ofReal s).trans (fit_chance hg)) _).trans (e.le.trans ?_))
    rw [← ENNReal.ofReal_add (by norm_num) (exp_pos _).le, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [add_one_le_exp (-(1 / 2 ^ 12 + 1 / 2 ^ 13 + 1 / 2 ^ 14 : ℝ)), show (1 / 2 ^ 12 + 1 / 2 ^ 13 + 1 / 2 ^ 14 : ℝ) ≤ (1 - 1 / 2 ^ 74) * (1 / 2 ^ 11) by norm_num]
  refine (pow_le_pow_left' h _).trans ?_
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul, mul_neg]
  exact ENNReal.ofReal_le_ofReal (Rime.Constants.exp_neg_le 300 (by norm_num))

/-- No step lowers the count of attempts. -/
theorem step_att (E : Engine ρ) (c : Core.Call ρ) (t : Shared ρ) (u) : ∀ r ∈ (step κ A g x E c t u).support, t.books.att ≤ r.2.1.books.att := by
  have one {α : Type} {a : α × Shared ρ × Option (Rec ρ × E.H)} (l : t.books.att ≤ a.2.1.books.att) :
      ∀ r ∈ (PMF.pure a).support, t.books.att ≤ r.2.1.books.att := fun r hr => (PMF.mem_support_pure_iff ..).1 hr ▸ l
  have all {α β : Type} {p : PMF β} {f : β → α × Shared ρ × Option (Rec ρ × E.H)} (l : ∀ v, t.books.att ≤ (f v).2.1.books.att) :
      ∀ r ∈ (p.map f).support, t.books.att ≤ r.2.1.books.att := fun r hr => by obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact l v
  cases c <;> simp only [step]
  case refine =>
    split
    · cases offer _ _ _ _
      exacts [one le_rfl, all fun _ => le_rfl]
    · exact one le_rfl
  case draw =>
    split
    · exact fun r hr => by obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact all (fun _ => Nat.le_succ _) r hv
    · exact one le_rfl
  all_goals (repeat' split) <;>
    first | exact one le_rfl | exact all fun _ => le_rfl | exact all fun _ => (congrArg Books.att (Old.aimAt_cases ..).1).ge
/-- Two hosts on records of one type, whose steps differ by what a potential W loses. -/
theorem atOne_le {Q α G β : Type} {R : Q → Type} {touch : Q → G → ℕ} {st st' : (x : Q) → G → Option β → PMF (R x × G × Option β)} (W : G → ℝ≥0∞)
    (h : ∀ c t u (ψ : R c × G × Option β → ℝ≥0∞), (∀ r, ψ r ≤ 1) → mean (st c t u) (fun r => ψ r + W r.2.1) ≤ mean (st' c t u) ψ + W t)
    {φ : α → G → ℝ≥0∞} (h1 : ∀ o t, φ o t ≤ 1) (B : Prog Q R α) : ∀ s : G × (ℕ → Option β),
      mean (lawWith (atOne touch st) B s) (fun r => φ r.1 r.2.1) ≤ mean (lawWith (atOne touch st') B s) (fun r => φ r.1 r.2.1) + W s.1 := by
  induction B with
  | ret o => exact fun s => le_self_add
  | draw l k ih => intro s; simp only [lawWith, mean_bind, ← mean_add_const]; exact mean_mono _ fun b _ => (ih b s).trans (mean_add_const ..).ge
  | ask c k ih =>
    intro s
    simp only [lawWith, mean_bind, mean_atOne]
    exact (mean_mono _ fun r _ => ih r.1 _).trans (h c _ _ _ fun _ => mean_le_one _ fun _ => h1 ..)
/-- The step of the engine that arms by the law p, on records of one type. -/
def earlyStep (κ : Choice) (A : Mat) (g : Seed → Out) (x : Pair) (p : PMF (Option Out)) : (c : Core.Call ρ) → Shared ρ →
    Option (Rec ρ × (ρ.Index × Vec 6 ℤ) × Option Out) → PMF (c.Reply × Shared ρ × Option (Rec ρ × (ρ.Index × Vec 6 ℤ) × Option Out)) :=
  step κ A g x (early A g x p)
/-- Two laws of the arm that differ by δ move a step by at most δ for each attempt that it draws. -/
theorem early_le {p p' : PMF (Option Out)} {δ : ℝ≥0∞} (h : ∀ ψ : Option Out → ℝ≥0∞, (∀ v, ψ v ≤ 1) → mean p ψ ≤ mean p' ψ + δ)
    (c : Core.Call ρ) (t : Shared ρ) (u) (ψ : _ → ℝ≥0∞) (h1 : ∀ r, ψ r ≤ 1) :
    mean (earlyStep κ A g x p c t u) (fun r => ψ r + (ρ.Qa - r.2.1.books.att : ℕ) * δ) ≤
      mean (earlyStep κ A g x p' c t u) ψ + (ρ.Qa - t.books.att : ℕ) * δ := by
  by_cases hc : ∃ ℓ base, c = .draw ℓ base ∧ t.key.isSome ∧ t.books.MayDraw ℓ
  · obtain ⟨ℓ, base, rfl, may⟩ := hc
    have e : ((ρ.Qa - t.books.att : ℕ) : ℝ≥0∞) = 1 + (ρ.Qa - (t.books.att + 1) : ℕ) := by
      have := may.2.1
      rw [add_comm, ← Nat.cast_add_one]; congr 1; omega
    have m (p : PMF (Option Out)) (φ) : mean (earlyStep κ A g x p (.draw ℓ base) t u) φ = mean (unif ρ.Index) fun k => mean (coin (ρ.g / ρ.k / ρ.M)) fun b =>
        mean (if b then p else .pure none) fun o => mean (unif ρ.Keys) fun keys => φ (some (low k, keys),
          { t with books := t.books.drawn 1 }.pay (κ.a * (κ.e1 - 1)), some (⟨ℓ, base, keys, low k, .drawn⟩, (k, 0), o)) := by
      simp only [earlyStep, step, if_pos may]
      exact (mean_bind ..).trans ((mean_bind ..).trans (congrArg _ (funext fun k => (mean_map ..).trans ((mean_bind ..).trans
        (congrArg _ (funext fun b => congrArg _ (funext fun o => mean_map ..)))))))
    rw [m, m, e, add_mul, one_mul, ← add_assoc]
    simp only [Shared.pay, Books.drawn, mean_add_const]
    refine add_le_add_left ?_ _
    rw [← mean_add_const]
    refine mean_mono _ fun i _ => ?_
    rw [← mean_add_const]
    refine mean_mono _ fun b _ => ?_
    split_ifs
    exacts [h _ fun _ => mean_le_one _ fun _ => h1 _, le_self_add]
  · have same : earlyStep κ A g x p c t u = earlyStep κ A g x p' c t u := by
      cases c with
      | draw ℓ base => simp only [earlyStep, step, early, if_neg fun m => hc ⟨ℓ, base, rfl, m⟩]
      | refine | reveal | flag | release =>
        rcases u with _ | ⟨⟨ℓ, _ | b, keys, l, _ | _ | _ | _ | _⟩, h⟩ <;> simp only [earlyStep, step, early] <;> rfl
      | _ => simp only [earlyStep, step, early]
    rw [same, ← mean_add_const]
    refine mean_mono _ fun r hr => add_le_add_right (mul_le_mul_left (Nat.cast_le.2 (Nat.sub_le_sub_left ?_ _)) _) _
    exact step_att (κ := κ) (early A g x p') c t u r hr
theorem tried_le {N : ℕ} {δ : ℝ≥0∞} (f : (unif Out).toOuterMeasure {o | ¬ ρ.Fits (chal g o)} ^ N ≤ δ) (B : Core.Player ρ)
    {φ : Forgery → Shared ρ → ℝ≥0∞} (h1 : ∀ o t, φ o t ≤ 1) : value κ A g x (early A g x ((fitLaw ρ (chal g)).map some)) φ B ≤
      value κ A g x (early A g x (tries (seeking ρ g) N)) φ B + ρ.Qa * δ :=
  atOne_le (touch := touch) (st := earlyStep κ A g x ((fitLaw ρ (chal g)).map some)) (st' := earlyStep κ A g x (tries (seeking ρ g) N))
    (fun t => (ρ.Qa - t.books.att : ℕ) * δ) (early_le fun _ h =>
      (mean_map ..).le.trans ((given_le_tries _ _ h N).trans (add_le_add_right f _))) h1 B (start g, fun _ => none)
attribute [local irreducible] tries value in
theorem tried : Tried := fun ρ κ F A g x hg B φ h1 => (tried_le (tries_fail F hg) B h1).trans_eq (by
  rw [stopTerm, div_eq_mul_one_div (ρ.Qa : ℝ), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast])
end RimeCapped.Levers.Reject
