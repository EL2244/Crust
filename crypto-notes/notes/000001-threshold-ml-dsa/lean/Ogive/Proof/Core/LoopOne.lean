import Ogive.Proof.Core.LoopOneTrial
/-! # The ideal attempt against the simulator's -/
noncomputable section
namespace Ogive.Core
open Classical Function Common Common.Hop
open Finset hiding image
open scoped ENNReal
open Rime.Constants (wide onCoset ec eps)
attribute [local irreducible] Rime.cells Row.choose sampleInBall
namespace Loop
variable {ρ : Row} {M : Model ρ} {A : Mat} {g : Table} (G : Bytes → Out) {r : M.Rest} {star : Vec 6 Fq} {k : M.Kind} {x : M.Known} (off : ρ.Wrap)
  {e : ℝ} {f : ℝ≥0∞} {F : Plan M → ℝ≥0∞} (u : Vec 5 ℤ)

theorem geometric {a b : ℝ≥0∞} (h : a + b = 1) (n : ℕ) : a * ∑ i ∈ range n, b ^ i + b ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, add_assoc, pow_succ', ← add_mul, h, one_mul, ih]
theorem passes_le (hr : ∀ c, 0 ≤ M.rate A r k x c ∧ M.rate A r k x c ≤ 1) : passes A g r star k x off u ≤ 1 := by
  refine mean_le_one _ fun v => mean_le_one _ fun o => ?_
  generalize pickAt (ρ := ρ) _ _ _ _ _ = p
  cases p
  exacts [zero_le, ENNReal.ofReal_le_one.2 (hr _).2]
theorem hit_le (hF : ∀ p, F p ≤ 1) : hit A g r star k x off F u ≤ hit A g r star k x off (fun _ => 1) u := by
  refine mean_mono _ fun J _ => mean_mono _ fun out _ => mean_mono _ fun v _ => mean_mono _ fun z _ => mean_mono _ fun o _ => ?_
  beta_reduce
  split_ifs
  exacts [mul_le_mul_right (hF _) _, le_rfl]
/-- The passing part against the loop, for one shift. -/
theorem part_le (hr : ∀ c, 0 ≤ M.rate A r k x c ∧ M.rate A r k x c ≤ 1) (h : Drawn A g r star k e f) (he : 1 ≤ e) (hF : ∀ p, F p ≤ 1) {r₀ : ℝ}
    (r0 : 0 ≤ r₀) (r1 : r₀ ≤ 1) (low : passes A g r star k x off u ≠ 0 → .ofReal r₀ ≤ passes A g r star k x off u) (n : ℕ) :
    part A g r star k x off F u ≤ .ofReal e ^ 2 * (passes A g r star k x off u *
      mean (fixed G (Sim.again A (base g) r star k x off u n)) (·.elim 0 F) + .ofReal ((1 - r₀ / (8 * e)) ^ n) + n * f) := by
  obtain ⟨-, p2⟩ := hit_part x off F u h
  obtain ⟨q1, q2⟩ := hit_part x off (fun _ => 1) u h
  rw [part_one] at q1 q2
  have hm := hit_miss (g := g) (star := star) off u hr
  have sum := geometric hm n
  have ge := again_ge G off F u hr h hF n
  have xy := hit_le (A := A) (g := g) (r := r) (star := star) (k := k) (x := x) off u hF
  have π1 := passes_le (g := g) (star := star) off u hr
  have stop : passes A g r star k x off u * miss A g r star k x off u ^ n ≤ .ofReal ((1 - r₀ / (8 * e)) ^ n) := by
    by_cases z : passes A g r star k x off u = 0
    · rw [z, zero_mul]; exact zero_le
    have y : ENNReal.ofReal (r₀ / (8 * e)) ≤ hit A g r star k x off (fun _ => 1) u := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      exact ENNReal.div_le_of_le_mul ((low z).trans (q2.trans_eq (by ring)))
    have m : miss A g r star k x off u ≤ .ofReal (1 - r₀ / (8 * e)) := by
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
      exact ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ((add_le_add_left y _).trans_eq hm)
    rw [ENNReal.ofReal_pow (sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith)))]
    exact (mul_le_of_le_one_left' π1).trans (pow_le_pow_left' m _)
  generalize ∑ i ∈ range n, miss A g r star k x off u ^ i = S at *
  generalize miss A g r star k x off u ^ n = m at *
  generalize hit A g r star k x off (fun _ => 1) u = y at *
  generalize hit A g r star k x off F u = a at *
  generalize passes A g r star k x off u = π at *
  generalize ENNReal.ofReal e = E at *
  calc _ ≤ E * (8 * a) * (y * S + m) := by rw [sum, mul_one]; exact p2
    _ = E * (a * S) * (8 * y) + E * m * (8 * a) := by ring
    _ ≤ E * (a * S) * (E * π) + E * m * (E * π) := add_le_add (mul_le_mul_right q1 _) (mul_le_mul_right ((mul_le_mul_right xy _).trans q1) _)
    _ = E ^ 2 * (π * (a * S) + π * m) := by ring
    _ ≤ E ^ 2 * (π * (_ + n * f) + _) := mul_le_mul_right (add_le_add (mul_le_mul_right ge _) stop) _
    _ ≤ _ := by
      rw [mul_add π, add_right_comm]
      exact mul_le_mul_right (add_le_add_right (mul_le_of_le_one_left' π1) _) _
theorem one_le_ec : 1 ≤ ec := by
  have : (0 : ℝ) < eps := by unfold eps; positivity
  have : eps < 1 := by unfold eps; exact zpow_lt_one_of_neg₀ (by norm_num) (by norm_num)
  unfold ec; rw [le_div_iff₀ (by linarith)]; linarith
end Loop
open Loop
theorem loopOne : LoopOne := by
  intro grid ρ M A g G r star k x off r₀ F hV gr good lead hr r0 r1 low hF
  have h1 : 1 ≤ #(M.hidden k) := card_pos.2 ⟨_, lead⟩
  have d (o v) := grid ρ A hV gr good #(M.hidden k) (M.centre r k (g.at o)) (aim g star k o v) h1
  have h : Drawn A g r star k ec (if ρ.L = 0 then 0 else 1 / 2 ^ 700) :=
    ⟨gr.imp_right (·.1), lead, fun o z => wide_ne_zero h1 (by omega) _ z, fun o v => (d o v).1, fun o v => (d o v).2.1, fun o v => (d o v).2.2⟩
  have e1 : 1 ≤ ENNReal.ofReal ec ^ 2 := one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_ec)
  have ef : ENNReal.ofReal (if ρ.L = 0 then 0 else M.trials / 2 ^ 700) = M.trials * if ρ.L = 0 then 0 else 1 / 2 ^ 700 := by
    split_ifs
    · simp
    · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, mul_one_div]
  rw [mean_ideal A g r star k x off F hr, mean_plan A g G r star k x off hr, ENNReal.ofReal_pow (zero_le_one.trans one_le_ec), ef,
    ← mean_add_const, ← mean_add_const, ← mean_mul]
  refine mean_mono _ fun u _ => ?_
  rcases u with _ | u
  · exact (le_self_add.trans le_self_add).trans (le_mul_of_one_le_left' e1)
  · simp only [Option.elim_some, add_assoc]
    rw [mul_add]
    refine add_le_add (le_mul_of_one_le_left' e1) ((part_le G off u hr h one_le_ec hF r0 r1 (low u) M.trials).trans_eq ?_)
    rw [add_assoc]
end Ogive.Core
