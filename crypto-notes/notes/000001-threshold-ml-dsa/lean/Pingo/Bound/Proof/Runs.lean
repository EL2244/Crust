import Pingo.Bound.Statement.Chain
import Glaze.Proof.Moment
import Common.Tools.Hybrid
import Common.Tools.Law
/-! # Pingo: general theorems on runs

Each proof goes by induction on the program. -/
noncomputable section
namespace Pingo.Bound.Proof
open Common Classical MeasureTheory Real
open Pingo.Coin (eps)
open scoped ENNReal

section Sure
variable {Q σ α : Type} {R : Q → Type} {g g' : (x : Q) → σ → PMF (R x × σ)}

lemma moments_of_spends {price : Q → σ → ℝ} {a : ℝ} (h : ∀ x s, renyi a (g x s) (g' x s) ≤ .ofReal (exp (price x s)))
    (A : Prog Q R α) : ∀ s L, Spends g price A s L → Masks.Moments a g g' A s L := by
  induction A with
  | ret b => intro s L c; exact c
  | draw d k ih => intro s L c b hb; exact ih b s L (c b hb)
  | ask x k ih => intro s L c; exact ⟨_, h x s, fun y hy => ih y.1 y.2 _ (c y hy)⟩

lemma spends_add {p p' : Q → σ → ℝ} (A : Prog Q R α) :
    ∀ s L L', Spends g p A s L → Spends g p' A s L' → Spends g (fun x s => p x s + p' x s) A s (L + L') := by
  induction A with
  | ret b => intro s L L' c c'; exact add_nonneg c c'
  | draw d k ih => intro s L L' c c' b hb; exact ih b s L L' (c b hb) (c' b hb)
  | ask x k ih =>
    intro s L L' c c' y hy
    have := ih y.1 y.2 _ _ (c y hy) (c' y hy)
    rwa [show L - p x s + (L' - p' x s) = L + L' - (p x s + p' x s) by ring] at this

lemma spends_mul {p : Q → σ → ℝ} {c : ℝ} (c0 : 0 ≤ c) (A : Prog Q R α) :
    ∀ s L, Spends g p A s L → Spends g (fun x s => c * p x s) A s (c * L) := by
  induction A with
  | ret b => intro s L h; exact mul_nonneg c0 h
  | draw d k ih => intro s L h b hb; exact ih b s L (h b hb)
  | ask x k ih =>
    intro s L h y hy
    have := ih y.1 y.2 _ (h y hy)
    rwa [mul_sub] at this

lemma spends_mono {p : Q → σ → ℝ} (A : Prog Q R α) : ∀ s L L', L ≤ L' → Spends g p A s L → Spends g p A s L' := by
  induction A with
  | ret b => intro s L L' l h; exact le_trans h l
  | draw d k ih => intro s L L' l h b hb; exact ih b s L L' l (h b hb)
  | ask x k ih => intro s L L' l h y hy; exact ih y.1 y.2 _ _ (by linarith) (h y hy)

/-- A count of calls is a total of prices. -/
lemma spends_of_calls {o : Q → Bool} {c : ℝ} (c0 : 0 ≤ c) (A : Prog Q R α) :
    ∀ s n, Law.Calls o A n → Spends g (fun x _ => if o x then c else 0) A s (n * c) := by
  induction A with
  | ret b => intro s n _; exact mul_nonneg n.cast_nonneg c0
  | draw d k ih => intro s n h b hb; exact ih b s n (h b hb)
  | ask x k ih =>
    intro s n h y hy
    refine spends_mono _ _ _ _ (le_of_eq ?_) (ih y.1 y.2 _ (h.2 y.1))
    rw [Nat.cast_sub h.1]
    cases m : o x <;> simp [sub_mul, m]
end Sure

theorem prices : Prices := fun _ _ _ _ _ A s =>
  ⟨fun _ _ _ _ _ c0 h h' => spends_add _ _ _ _ h (spends_mul c0 _ _ _ h'),
    fun _ n h => by simpa using spends_of_calls (c := 1) zero_le_one A s n h, fun _ _ _ L h => moments_of_spends h A s L⟩

lemma eps_le : eps ≤ (2 : ℝ) ^ (-40.5 : ℝ) := rpow_le_rpow_of_exponent_le one_le_two (by norm_num)

theorem moment : Moment := by
  intro Y _ Q _ Ξ a e m a2 a28 e0 e1 near
  have := Glaze.Proof.moment Y Q Ξ (fun _ => 0) a e 0 m measurable_const a2 a28 e0 (e1.trans eps_le) (by norm_num) near
    (by simp) (by simp)
  simp only [add_zero, mul_one, Glaze.releasePrice, Nat.cast_zero, mul_zero, zero_mul] at this
  exact this.trans (le_of_eq (by congr 1; ring))

section Count
variable {Q σ : Type} {R : Q → Type} {g : (x : Q) → σ → PMF (R x × σ)} {marks : Q → Bool} {count : σ → ℕ} {p : ℝ≥0∞}

lemma count_run (step : ∀ x s, ∀ a ∈ (g x s).support, count a.2 ≤ count s + (marks x).toNat)
    (rare : ∀ x s, (g x s).toOuterMeasure {a | count s < count a.2} ≤ p) (A : Prog Q R Prop) :
    ∀ s n k, Law.Calls marks A n →
      mean (lawWith g A s) (fun a => ind (count s + k ≤ count a.2)) ≤ n.choose k * p ^ k := by
  induction A with
  | ret b =>
    intro s n k _
    cases k with
    | zero => simp [lawWith_ret]
    | succ k => simp [lawWith_ret, ind_neg]
  | draw d f ih =>
    intro s n k c
    rw [lawWith_draw, mean_bind]
    exact mean_le _ fun b hb => ih b s n k (c b hb)
  | ask x f ih =>
    intro s n k c
    cases k with
    | zero => simpa using mean_ind_le_one _ _
    | succ k =>
      rw [lawWith_ask, mean_bind]
      cases m : marks x with
      | false =>
        refine mean_le _ fun y hy => le_trans (mean_ind_mono _ fun a _ h => ?_) (ih y.1 y.2 n (k + 1) (by simpa [m] using c.2 y.1))
        have := step x s y hy
        simp [m] at this
        omega
      | true =>
        obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := c.1; simp [m] at this; omega⟩
        have c' (r) : Law.Calls marks (f r) n := by simpa [m] using c.2 r
        have b : ∀ y ∈ (g x s).support, mean (lawWith g (f y.1) y.2) (fun a => ind (count s + (k + 1) ≤ count a.2)) ≤
            ind (count s < count y.2) * (n.choose k * p ^ k) + n.choose (k + 1) * p ^ (k + 1) := fun y hy => by
          have := step x s y hy
          simp [m] at this
          by_cases u : count s < count y.2
          · rw [ind_pos u, one_mul]
            exact le_add_right (le_trans (mean_ind_mono _ fun a _ h => by omega) (ih y.1 y.2 n k (c' _)))
          · exact le_add_left (le_trans (mean_ind_mono _ fun a _ h => by omega) (ih y.1 y.2 n (k + 1) (c' _)))
        refine (mean_mono _ b).trans ?_
        rw [mean_add_const, mean_mul_const, mean_ind]
        refine (add_le_add_left (mul_le_mul_left (rare x s) _) _).trans (le_of_eq ?_)
        rw [Nat.choose_succ_succ', Nat.cast_add]
        ring
end Count

theorem counts : Counts := by
  intro F n k p ⟨c, z, step⟩ rare
  have := count_run step rare F.prog F.start n k c
  rwa [z, zero_add, mean_ind] at this

theorem rounds : Rounds := by
  intro Q σ α R g round p n s h
  induction n generalizing s with
  | zero => rw [pow_zero, ← mean_ind]; exact mean_ind_le_one _ _
  | succ n ih =>
    rw [← mean_ind, firstSome_succ, lawWith_seq, mean_bind]
    have b : ∀ y ∈ (lawWith g round s).support, mean (lawWith g (y.1.elim (firstSome round n) fun a => pure (some a)) y.2)
        (fun a => ind (a.1 = none)) ≤ ind (y.1 = none) * p ^ n := by
      rintro ⟨_ | a, s'⟩ -
      · rw [ind_pos rfl, one_mul, mean_ind]; exact ih s'
      · exact le_of_eq_of_le (mean_pure _ _) (by simp)
    refine (mean_mono _ b).trans ?_
    rw [mean_mul_const, mean_ind, pow_succ']
    exact mul_le_mul_left (h s) _

end Pingo.Bound.Proof
