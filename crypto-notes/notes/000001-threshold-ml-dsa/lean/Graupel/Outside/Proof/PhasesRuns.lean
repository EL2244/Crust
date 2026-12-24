import Graupel.Outside.Proof.PhasesBase
import Graupel.Outside.Statement.Phases
import Common.Tools.SpectrumRound
/-! # The two attacks under a host with bounds on the chance of the event -/
noncomputable section
namespace Graupel.Outside.Phases
open Classical Finset Function Common
open scoped ENNReal
variable {n m : ℕ} {σ : Type} {h : (x : Fin n × Fin m) → σ → PMF (Bool × σ)} {cnt : σ → ℕ} {w : ℝ≥0∞}

/-- The chance of the event at a call. -/
def hit (h : (x : Fin n × Fin m) → σ → PMF (Bool × σ)) (x : Fin n × Fin m) (s : σ) : ℝ := (((h x s).map Prod.fst) true).toReal
theorem hit_nonneg (x s) : 0 ≤ hit h x s := ENNReal.toReal_nonneg
theorem hit_le_one (x s) : hit h x s ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
  rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)
theorem mean_two (l : PMF Bool) (φ : Bool → ℝ≥0∞) :
    mean l φ = .ofReal (l true).toReal * φ true + .ofReal (1 - (l true).toReal) * φ false := by
  have s : l true + l false = 1 := by rw [← l.tsum_coe, tsum_fintype, Fintype.sum_bool]
  have e : l false = .ofReal (1 - (l true).toReal) := by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal (l.apply_ne_top _), ← s,
      ENNReal.add_sub_cancel_left (l.apply_ne_top _)]
  rw [mean, tsum_fintype, Fintype.sum_bool, ENNReal.ofReal_toReal (l.apply_ne_top _), e]
theorem mean_hit (x s) (φ : Bool → ℝ≥0∞) :
    mean (h x s) (fun r => φ r.1) = .ofReal (hit h x s) * φ true + .ofReal (1 - hit h x s) * φ false := by
  rw [← mean_map (h x s) Prod.fst φ, mean_two]; rfl

variable (step : ∀ x s, ∀ r ∈ (h x s).support, cnt r.2 = cnt s + 1)
include step
theorem costs_call {x} {φ : Bool → ℝ≥0∞} {c : ℝ≥0∞} (e : ∀ s, mean (h x s) (fun r => φ r.1) ≤ c) :
    Costs h cnt w (call x) φ (w + c) := fun s => by
  rw [lawWith_call, mean_add, mean_congr _ (g' := fun _ => w * cnt s + w) fun r hr => by
    rw [step x s r hr]; push_cast; ring, mean_const, add_assoc]
  gcongr; exact e s
theorem exact_call (x) : Exact h cnt (call x) 1 := fun s r hr => step x s r (by rwa [lawWith_call] at hr)
/-- A list of candidates costs at most its length. -/
theorem scan_any (j : Fin n) (B : ℝ≥0∞) (l : List (Fin m)) :
    Costs h cnt w (scan j l) (fun o => o.elim B fun _ => 0) (w * l.length + B) := by
  induction l with
  | nil => exact .ret (by simp)
  | cons a l ih =>
    rw [scan, List.length_cons, show w * ((l.length + 1 : ℕ) : ℝ≥0∞) + B = w + (w * l.length + B) by push_cast; ring]
    refine (costs_call step (φ := fun _ => w * l.length + B) fun s => by simp).bind fun b => ?_
    cases b
    · simpa using ih
    · simpa using Costs.ret (by simp)
/-- A list that holds the secret ends there with chance p or more. -/
theorem scan_at {p : ℝ} (j : Fin n) (a : Fin m) (hF : ∀ s, p ≤ hit h (j, a) s) (B : ℝ≥0∞) (l₁ l₂ : List (Fin m)) :
    Costs h cnt w (scan j (l₁ ++ a :: l₂)) (fun o => o.elim B fun _ => 0)
      (w * (l₁.length + 1) + .ofReal (1 - p) * (w * l₂.length + B)) := by
  induction l₁ with
  | nil =>
    rw [List.nil_append, scan, List.length_nil, Nat.cast_zero, zero_add, mul_one]
    refine (costs_call step (φ := fun b => if b then 0 else w * l₂.length + B) fun s => ?_).bind fun b => ?_
    · rw [mean_hit (φ := fun b => if b then 0 else w * l₂.length + B)]
      simp only [if_true, mul_zero, zero_add, Bool.false_eq_true, if_false]
      gcongr; exact hF s
    · cases b
      · simpa using scan_any step j B l₂
      · simpa using Costs.ret (by simp)
  | cons a' l ih =>
    rw [List.cons_append, scan, List.length_cons,
      show w * (((l.length + 1 : ℕ) : ℝ≥0∞) + 1) + .ofReal (1 - p) * (w * l₂.length + B) =
        w + (w * (l.length + 1) + .ofReal (1 - p) * (w * l₂.length + B)) by push_cast; ring]
    refine (costs_call step (φ := fun _ => w * (l.length + 1) + .ofReal (1 - p) * (w * l₂.length + B)) fun s => by simp).bind
      fun b => ?_
    cases b
    · simpa using ih
    · simpa using Costs.ret (by simp)
theorem scan_all {p : ℝ} (j : Fin n) (a : Fin m) (hF : ∀ s, p ≤ hit h (j, a) s) (B : ℝ≥0∞) :
    Costs h cnt w (scan j (List.finRange m)) (fun o => o.elim B fun _ => 0)
      (w * (a.val + 1) + .ofReal (1 - p) * (w * (m - 1 - a.val : ℕ) + B)) := by
  have e : List.finRange m = (List.finRange m).take a ++ a :: (List.finRange m).drop (a + 1) := by
    conv_lhs => rw [← List.take_append_drop a (List.finRange m), List.drop_eq_getElem_cons (by simp)]
    simp
  have := scan_at (w := w) step j a hF B ((List.finRange m).take a) ((List.finRange m).drop (a + 1))
  rw [← e] at this
  have l1 : ((List.finRange m).take a).length = a := by simp
  have l2 : ((List.finRange m).drop (a + 1)).length = m - 1 - a := by simp; omega
  rwa [l1, l2] at this
/-- The mean number of runs for a secret at the place a. -/
theorem seek_runs {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (j : Fin n) (a : Fin m) (hF : ∀ s, p ≤ hit h (j, a) s) (K : ℕ) :
    Costs h cnt 1 (firstSome (scan j (List.finRange m)) K) (fun _ => 0) (.ofReal (m / p - (m - 1 - a.val : ℕ))) := by
  set T : ℝ := m / p - (m - 1 - a.val : ℕ) with hT
  have ha := a.2
  have c : ((m - 1 - a.val : ℕ) : ℝ) = m - 1 - a.val := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  have mp : (m : ℝ) ≤ m / p := by rw [le_div_iff₀ hp]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have T0 : 0 ≤ T := by rw [hT, c]; linarith [Nat.cast_nonneg (α := ℝ) a.val]
  have fix : 1 * ((a.val : ℝ≥0∞) + 1) + .ofReal (1 - p) * (1 * (m - 1 - a.val : ℕ) + .ofReal T) = .ofReal T := by
    rw [one_mul, one_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (m - 1 - a.val), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by positivity) zero_le_one, ← ENNReal.ofReal_add (by positivity) T0,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) (by
        exact mul_nonneg (by linarith) (by positivity))]
    congr 1
    rw [hT, c]; field_simp; ring
  induction K with
  | zero => exact .ret zero_le
  | succ K ih =>
    rw [firstSome_succ, ← fix]
    refine (scan_all step j a hF (.ofReal T)).bind fun o => ?_
    cases o
    · exact ih
    · exact .ret le_rfl
/-- The chance that a secret stays open. -/
theorem seek_open {p : ℝ} (j : Fin n) (a : Fin m) (hF : ∀ s, p ≤ hit h (j, a) s) (K : ℕ) :
    Costs h cnt 0 (firstSome (scan j (List.finRange m)) K) (fun o => ind (o = none)) (.ofReal (1 - p) ^ K) := by
  induction K with
  | zero => exact .ret (by simp)
  | succ K ih =>
    rw [firstSome_succ]
    refine ((scan_all step j a hF (.ofReal (1 - p) ^ K)).mono (fun _ => le_rfl) (by simp [pow_succ, mul_comm])).bind fun o => ?_
    cases o
    · exact ih
    · exact .ret (by simp)
theorem wald_scan {ε : ℝ} (j : Fin n) (x : Fin m) (hS : ∀ a s, a ≠ x → hit h (j, a) s ≤ ε) (l : List (Fin m)) :
    Wald h cnt (.ofReal ε) (scan j l) fun o => ∃ a, o = some a ∧ a ≠ x := by
  induction l with
  | nil => exact .ret (by simp)
  | cons a l ih =>
    rw [scan]
    refine Wald.bind (P := fun b => b = true ∧ a ≠ x) (fun s => ?_) fun b => ?_
    · rw [lawWith_call, mean_congr (h (j, a) s) (g := fun r => ENNReal.ofReal ε * cnt r.2) (g' := fun _ => .ofReal ε + .ofReal ε * cnt s)
        fun r hr => by rw [step _ s r hr]; push_cast; ring, mean_const]
      gcongr
      by_cases e : a = x
      · simp [e]
      · rw [mean_hit (φ := fun b => ind (b = true ∧ a ≠ x))]
        simpa [e] using ENNReal.ofReal_le_ofReal (hS a s e)
    · cases b
      · simpa using ih
      · simpa using Wald.ret (by simp)
theorem wald_seek {ε : ℝ} (j : Fin n) (x : Fin m) (hS : ∀ a s, a ≠ x → hit h (j, a) s ≤ ε) (K : ℕ) :
    Wald h cnt (.ofReal ε) (firstSome (scan j (List.finRange m)) K) fun o => ∃ a, o = some a ∧ a ≠ x := by
  induction K with
  | zero => exact .ret (by simp)
  | succ K ih =>
    rw [firstSome_succ]
    refine (wald_scan step j x hS _).bind fun o => ?_
    cases o
    · exact ih.mono fun _ e => e.1
    · exact .ret (by simp)

omit step in
theorem moment (x s) (t : ℝ) :
    mean (h x s) (fun r => .ofReal (Real.exp (t * r.1.toNat))) ≤ .ofReal (Real.exp (t * hit h x s + t ^ 2 / 8)) := by
  rw [mean_hit (φ := fun b => .ofReal (Real.exp (t * b.toNat))), ← ENNReal.ofReal_mul (hit_nonneg _ _),
    ← ENNReal.ofReal_mul (by linarith [hit_le_one (h := h) x s]),
    ← ENNReal.ofReal_add (mul_nonneg (hit_nonneg _ _) (Real.exp_pos _).le)
      (mul_nonneg (by linarith [hit_le_one (h := h) x s]) (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have k := mul_le_mul_of_nonneg_left (Spectrum.two_point (hit_nonneg (h := h) x s) (hit_le_one x s) t)
    (Real.exp_pos (t * hit h x s)).le
  rw [Real.exp_add]
  refine le_trans (le_of_eq ?_) k
  have e1 : Real.exp (t * hit h x s) * Real.exp (t * -hit h x s) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (t * hit h x s) * Real.exp (t * (1 - hit h x s)) = Real.exp t := by rw [← Real.exp_add]; congr 1; ring
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, Real.exp_zero]
  linear_combination (-(1 - hit h x s)) * e1 - hit h x s * e2
/-- A tail bound for the number of events in r runs. -/
theorem tail (x) (r : ℕ) (t θ u : ℝ) (hu : ∀ s, t * hit h x s ≤ u) {P : (Fin r → Bool) → Prop}
    (hP : ∀ v, P v → t * θ ≤ t * #{k | v k = true}) :
    Costs h cnt 0 (each r fun _ => call x) (fun v => ind (P v)) (.ofReal (Real.exp (r * (u + t ^ 2 / 8) - t * θ))) := by
  have one : Costs h cnt 0 (call x) (fun b => .ofReal (Real.exp (t * b.toNat))) (.ofReal (Real.exp (u + t ^ 2 / 8))) := by
    have := costs_call (w := 0) step (x := x) (φ := fun b => .ofReal (Real.exp (t * b.toNat)))
      (c := .ofReal (Real.exp (u + t ^ 2 / 8))) fun s => (moment x s t).trans (by gcongr; exact hu s)
    rwa [zero_add] at this
  refine ((one.each_prod (k := r)).smul (.ofReal (Real.exp (-(t * θ))))).mono (fun v => ?_) (le_of_eq ?_)
  · by_cases e : P v
    · rw [ind_pos e, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      have : ∑ k, ((v k).toNat : ℝ) = #{k | v k = true} := by
        rw [card_filter]; push_cast
        exact sum_congr rfl fun k _ => by cases v k <;> simp
      rw [← mul_sum, this]; linarith [hP v e]
    · simp [ind_neg e]
  · rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
/-- The vote on one secret. -/
theorem vote {p ε : ℝ} (gap : ε < p) (j : Fin n) (x : Fin m) (hF : ∀ s, p ≤ hit h (j, x) s)
    (hS : ∀ a s, a ≠ x → hit h (j, a) s ≤ ε) (r : ℕ) :
    Costs h cnt 0 ((fun v => (List.finRange m).find? fun a => r * (p + ε) / 2 < #{k | v a k = true}) <$>
      each m fun a => each r fun _ => call (j, a)) (fun o => ind (o ≠ some x))
      (m * .ofReal (Real.exp (-r * (p - ε) ^ 2 / 2))) := by
  set θ : ℝ := r * (p + ε) / 2 with hθ
  let Bad (a : Fin m) (v : Fin r → Bool) : Prop := if a = x then ¬ θ < #{k | v k = true} else θ < #{k | v k = true}
  have one (a : Fin m) : Costs h cnt 0 (each r fun _ => call (j, a)) (fun v => ind (Bad a v))
      (.ofReal (Real.exp (-r * (p - ε) ^ 2 / 2))) := by
    by_cases e : a = x
    · subst e
      refine (tail step (j, a) r (-(2 * (p - ε))) θ (-(2 * (p - ε)) * p) (fun s => by nlinarith [hF s])
        fun v hv => ?_).mono (fun _ => le_rfl) (le_of_eq ?_)
      · simp only [Bad, if_true, not_lt] at hv; nlinarith
      · congr 2; rw [hθ]; ring
    · refine (tail step (j, a) r (2 * (p - ε)) θ (2 * (p - ε) * ε) (fun s => by nlinarith [hS a s e])
        fun v hv => ?_).mono (fun _ => le_rfl) (le_of_eq ?_)
      · simp only [Bad, if_neg e] at hv; nlinarith
      · congr 2; rw [hθ]; ring
  refine Costs.map ((Costs.each_sum one).mono (fun v => ?_) (by simp))
  refine (ind_mono fun e => ?_).trans (ind_exists_mem_le univ fun a => Bad a (v a))
  by_contra no
  simp only [mem_univ, true_and, not_exists] at no
  refine e ?_
  have hx : θ < #{k | v x k = true} := by simpa [Bad] using no x
  rcases hf : (List.finRange m).find? fun a => decide (θ < #{k | v a k = true}) with _ | a
  · exact absurd hx (by simpa using List.find?_eq_none.1 hf x (List.mem_finRange x))
  · have ha := List.find?_some hf
    by_cases e' : a = x
    · rw [e']
    · exact absurd (by simpa using ha) (by simpa [Bad, e'] using no a)
end Graupel.Outside.Phases
