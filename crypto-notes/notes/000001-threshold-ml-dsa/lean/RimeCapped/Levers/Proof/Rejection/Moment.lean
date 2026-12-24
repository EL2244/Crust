import RimeCapped.Levers.Proof.Rejection.Long
import RimeCapped.Proof.Rejection.Moment
/-! # The moment of the charge in the ideal game -/
noncomputable section
namespace RimeCapped.Levers.Reject
open Classical Finset Function Real Common Levers.Row RimeCapped.Reject
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {g : Seed → Out} {x : Pair}

/-- A bound on the moment of what an attempt will still cost above the threshold. -/
def owed (κ : Choice) (g : Seed → Out) (x : Pair) : Option (Rec ρ) → ℝ≥0∞
  | some ⟨_, base, keys, l, .drawn⟩ => .ofReal (exp (κ.R * (κ.a * (2 ^ 22 * (κ.e1 - 1))))) * (1 + choices (steered (psiMean κ g x)) base keys l)
  | some ⟨_, _, _, _, .kept _ I⟩ => 1 + steered (psiMean κ g x) I
  | some ⟨_, _, _, _, .aimed I _ _ c⟩ => 1 + if ρ.admits I c then .ofReal (κ.psi ρ.M (nu I c (real x))) else 0
  | some ⟨_, _, _, _, .flagged I _ c⟩ => .ofReal (exp (κ.R * max (κ.releaseCost ρ.M (nu I c (real x)) - κ.Γ0) 0))
  | _ => 1
theorem one_le_owed (F : Fit ρ κ) (v : Option (Rec ρ)) : 1 ≤ owed κ g x v := by
  obtain ⟨-, a, R, -⟩ := F.orders
  have e := sub_nonneg.2 (one_le_e1 F)
  rcases v with _ | ⟨ℓ, base, keys, l, st⟩
  · exact le_rfl
  cases st with
  | drawn => exact one_le_mul (one_le_ofReal_exp (by positivity)) le_self_add
  | dropped => exact le_rfl
  | kept => exact le_self_add
  | aimed => exact le_self_add
  | flagged => exact one_le_ofReal_exp (by positivity)
/-- The charge so far, the threshold for each response that is left, and the price c for each attempt that is left. -/
def purse (ρ : Row) (κ : Choice) (c : ℝ) (a r : ℕ) (s : ℝ) : ℝ≥0∞ := .ofReal (exp (κ.R * (s + κ.Γ0 * (ρ.Q - r : ℕ) + c * (ρ.Qa - a : ℕ))))
theorem purse_add (c : ℝ) (a r : ℕ) (s v : ℝ) : purse ρ κ c a r (s + v) = purse ρ κ c a r s * .ofReal (exp (κ.R * v)) := by
  rw [purse, purse, ← ofReal_exp_add]; congr 2; ring
theorem falls_moment (F : Fit ρ κ) (h0 : ∃ o, ρ.Fits (chal g o)) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ base, mean (unif ρ.Index) (fun k => mean (unif ρ.Keys) fun keys => choices (steered (psiMean κ g x)) base keys (low k)) ≤ .ofReal β) :
    Falls (ρ := ρ) κ g x (idealReads A x) fun _ a r s v =>
      purse ρ κ (κ.a * (κ.e1 - 1) + κ.a * (2 ^ 22 * (κ.e1 - 1)) + β / κ.R) a r s * owed κ g x v where
  gone _ _ _ _ v := mul_le_mul_right (one_le_owed F v) _
  dropped _ _ _ _ _ _ _ _ _ := le_rfl
  draw _ a r s ℓ base ha := by
    have R : κ.R ≠ 0 := (zero_lt_one.trans F.orders.2.2.1).ne'
    have e : ((ρ.Qa - a : ℕ) : ℝ) = (ρ.Qa - (a + 1) : ℕ) + 1 := by rw [← Nat.cast_add_one]; congr 1; omega
    have l : 1 + ENNReal.ofReal β ≤ .ofReal (exp β) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hβ]
      exact ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp β])
    simp only [owed, mean_mul, mean_add, mean_const, mul_one]
    refine (mul_le_mul_right (mul_le_mul_right ((add_le_add_right (h base) _).trans l) _) _).trans (le_of_eq ?_)
    rw [purse, purse, ← ofReal_exp_add, ← ofReal_exp_add, e]
    congr 2; field_simp; ring
  refine _ _ _ _ _ _ _ _ _ _ _ hI := by
    rw [purse_add, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right (add_le_add_right (le_choices (steered (psiMean κ g x)) hI) _) _) _
  reveal _ a r s _ _ _ _ _ I _ _ sc := by
    let ψ (o : Out) : ℝ≥0∞ := let c := chal g o - ρ.fixed
      if ρ.admits I c ∧ nu I c (real x) ≤ ρ.level ρ.Z then .ofReal (κ.psi ρ.M (nu I c (real x))) else 0
    refine le_trans ?_ (mul_le_mul_right (add_le_add_right (mean_pick h0 sc ψ) 1) _)
    rw [← mean_const (unif (Deal ρ)) 1, ← mean_add, ← mean_mul]
    refine mean_mono _ fun d _ => ?_
    generalize pick _ _ _ = z
    rcases z with _ | n
    · exact mul_le_mul_right le_self_add _
    simp only [Option.elim_some]
    split_ifs with c
    · exact mul_le_mul_right le_self_add _
    · refine mul_le_mul_right (add_le_add_right ?_ _) _
      dsimp only [ψ]
      by_cases e : ρ.admits I (chal g (d.1 n) - ρ.fixed)
      · rw [Row.Over, not_and, not_lt] at c
        dsimp only at c
        rw [if_pos e, if_pos (And.intro e (c e))]
      · rw [if_neg e]; exact zero_le
  flag _ a r s _ _ _ _ I _ _ c d := by
    have M := F.orders.1
    have M0 : 0 ≤ 1 / ρ.M := by positivity
    have M1 : 1 / ρ.M ≤ 1 := (div_le_one (by linarith)).2 M.le
    rw [idealReads, purse_add]
    simp only [mul_assoc, mean_mul]
    refine mul_le_mul_right ?_ _
    rw [mean_coin M0 M1]
    simp only [owed, if_pos d, if_true, Bool.false_eq_true, if_false, mul_one]
    rw [← ENNReal.ofReal_mul M0, ← ENNReal.ofReal_add (by positivity) (by linarith), ← ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_one]
    refine le_trans (le_of_eq (congrArg _ ?_)) ENNReal.ofReal_add_le
    rw [Choice.psi, exp_add]; ring
  release _ a r s _ _ _ _ I _ c hr := by
    have R := (zero_lt_one.trans F.orders.2.2.1).le
    have e : ((ρ.Q - r : ℕ) : ℝ) = (ρ.Q - (r + 1) : ℕ) + 1 := by rw [← Nat.cast_add_one]; congr 1; omega
    simp only [owed, mul_one]
    rw [purse, purse, ← ofReal_exp_add, e, ← mul_add κ.R]
    refine ofReal_exp_le (mul_le_mul_of_nonneg_left ?_ R)
    linarith [le_max_left (κ.releaseCost ρ.M (nu I c (real x)) - κ.Γ0) 0]

theorem moment_of (h' : Offers) (h'' : Levels) : Moment := by
  intro ρ κ F A g x bal key B
  obtain ⟨-, lev, br⟩ := h'' ρ κ F g x bal key
  obtain ⟨-, a, R, -, Γ, -⟩ := F.orders
  have o := offers_nonneg ρ
  have e := sub_nonneg.2 (one_le_e1 F)
  have fall := falls_moment (A := A) (g := g) (x := x) F (exists_fit F bal)
    (β := offers ρ * (ρ.g / ρ.k * ((1 + 1 / 2 ^ 72) * bracket ρ κ))) (by positivity) fun base => by
    rw [ENNReal.ofReal_mul o, ENNReal.ofReal_mul (p := ρ.g / ρ.k) (by positivity)]
    exact (mean_choices h' _ base).trans (mul_le_mul_right ((sum_steered _).trans_le (mul_le_mul_right lev _)) _)
  set c := κ.a * (κ.e1 - 1) + κ.a * (2 ^ 22 * (κ.e1 - 1)) + offers ρ * (ρ.g / ρ.k * ((1 + 1 / 2 ^ 72) * bracket ρ κ)) / κ.R with hc
  have c0 : 0 ≤ c := by positivity
  have := atOne_prod (touch := touch) (step := step κ A g x (idealReads A x).engine)
    (fun t => purse ρ κ c t.books.att t.books.res t.spent) (fun u => owed κ g x (u.map Prod.fst)) rfl (fun _ => one_le_owed F _)
    fall.step B (start g)
  refine ((mean_mono _ fun r _ => ofReal_exp_le (mul_le_mul_of_nonneg_left ?_ (by linarith))).trans this).trans
    (ofReal_exp_le (mul_le_mul_of_nonneg_left ?_ (by linarith)))
  · rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)
  · show 0 + κ.Γ0 * (ρ.Q - 0 : ℕ) + c * (ρ.Qa - 0 : ℕ) ≤ _
    have : 0 ≤ κ.a * ρ.Qa * (κ.e1 - 1) := by positivity
    rw [Nat.sub_zero, Nat.sub_zero, hc, loss, ← bracket]
    calc _ = ρ.Q * κ.Γ0 + ρ.g / ρ.k * (1 + 1 / 2 ^ 72) * (ρ.Qa * offers ρ / κ.R) * bracket ρ κ + (1 + 2 ^ 22) * (κ.a * ρ.Qa * (κ.e1 - 1)) := by ring
      _ ≤ _ := by linarith
end RimeCapped.Levers.Reject
