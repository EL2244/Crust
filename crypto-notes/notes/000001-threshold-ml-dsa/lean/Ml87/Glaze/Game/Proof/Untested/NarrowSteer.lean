import Ml87.Glaze.Game.Proof.Untested.NarrowRoots
import Ml87.Glaze.Game.Proof.Signing.FreshensTable
import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Common.Tools.Calls
import Ml87.Glaze.Common.Tools.Encoding
import Ml87.Glaze.Common.Tools.GaussTail
-- A copy of `Glaze.Game.Proof.Untested.NarrowSteer` at the constants of ML-DSA-87.
/-! # One steering under random oracles -/
noncomputable section
namespace Glaze.Game.Untested.Proof.Narrow
open Common hiding Vec
open Common.KeyOnly Function Classical JointTest JointTest.Proof Glaze.Game.Run Real
open Finset hiding image
open scoped ENNReal
attribute [local irreducible] sampleInBall

/-- A result under random oracles is a result under each table that extends the last one. -/
theorem mem_fixed {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) :
    ∀ r ∈ (lawWith (ro ν) p T).support, (∀ z v, T z = some v → r.2 z = some v) ∧
      ∀ g : (z : Z) → V z, (∀ z v, r.2 z = some v → g z = v) → r.1 ∈ (fixed g p).support := by
  induction p generalizing T with
  | ret a => rintro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨fun _ _ => id, fun _ _ => (PMF.mem_support_pure_iff ..).2 rfl⟩
  | draw l k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ⟨(ih b T r hr).1, fun g h => (PMF.mem_support_bind_iff ..).2 ⟨b, hb, (ih b T r hr).2 g h⟩⟩
  | ask x k ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨e, old⟩ := mem_ro ν ha
    obtain ⟨grow, fix⟩ := ih a.1 a.2 r hr
    refine ⟨fun z v h => grow z v ?_, fun g h => ?_⟩
    · rw [e]
      by_cases c : z = x
      · subst c; rw [update_self, old v h]
      · rwa [update_of_ne c]
    · change _ ∈ (fixed g (k (g x))).support
      rw [h x a.1 (grow x _ (by rw [e, update_self]))]
      exact fix g h

variable {Γ : Setting} {ν : (z : Bytes ⊕ Ora Γ) → PMF (Hashes Γ z)} (sz : ℕ) (k : Public) (mu : Bytes) (j : Fin 256)
/-- Steering, on the oracles of the game. -/
def steerAt (x : Pad 11) : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) (Option Pick) :=
  steered (Γ.rules sz) (fun y => call (R := Hashes Γ) (.inl y)) k mu x
theorem steerAt_calls (x : Pad 11) : (steerAt (Γ := Γ) sz k mu x).Calls (fun _ => true) 128 :=
  Prog.Calls.bind_le (Prog.Calls.each fun _ => Prog.Calls.call_one _) (fun _ => Prog.Calls.bind_le
    (Prog.Calls.each fun _ => (Prog.Calls.call_one _).map) (fun _ => Prog.Calls.pure _ 0) (le_refl (64 * 1 + 0))) (by norm_num)
theorem mem_steerAt {x T r} (hr : r ∈ (lawWith (ro ν) (steerAt sz k mu x) T).support) :
    ∃ g : Table Γ, (∀ z v, T z = some v → g z = v) ∧ r.1 = pickAt g.H (Γ.rules sz) k mu x := by
  obtain ⟨grow, fix⟩ := mem_fixed ν _ T r hr
  let g : Table Γ := fun z => (r.2 z).getD (ν z).support_nonempty.some
  have e (z v) (h : r.2 z = some v) : g z = v := by simp only [g, h, Option.getD_some]
  have := fix g e
  rw [steerAt, (reads_fixed g).steered (H := g.H) fun _ => rfl] at this
  exact ⟨g, fun z v h => e z v (grow z v h), (PMF.mem_support_pure_iff ..).1 this⟩
/-- The first value that passes, among independent draws. -/
theorem mean_first {α : Type} (p : PMF α) (P : α → Prop) (f : α → ℝ≥0∞) : ∀ n, mean (each n fun _ => p) (fun o =>
    ((List.finRange n).filter fun i => decide (P (o i))).head?.elim 0 fun i => f (o i)) =
      (∑ i ∈ range n, mean p (fun a => ind ¬ P a) ^ i) * mean p fun a => ind (P a) * f a
  | 0 => by simp
  | n + 1 => by
    rw [each_succ_pmf, mean_bind, sum_range_succ', pow_zero, add_mul, one_mul]
    simp only [pow_succ, ← sum_mul]
    rw [mul_right_comm, ← mean_first p P f n, ← mean_mul, ← mean_add]
    refine congrArg _ (funext fun a => ?_)
    rw [mean_map, List.finRange_succ]
    by_cases h : P a
    · simp only [List.filter_cons, Fin.cons_zero, h, decide_true, if_true, List.head?_cons, Option.elim_some, mean_const, not_true, ind_neg,
        not_false_eq_true, mul_zero, zero_add, ind_pos, one_mul]
    · rw [ind_pos h, ind_neg h, mul_one, zero_mul, add_zero]
      refine congrArg _ (funext fun o => ?_)
      simp only [List.filter_cons, Fin.cons_zero, h, decide_false, Bool.false_eq_true, if_false, List.filter_map, List.head?_map, Function.comp_def,
        Fin.cons_succ]
      cases ((List.finRange n).filter fun i => decide (P (o i))).head? <;> rfl
theorem admissible_eq : mean (Common.unif Out) (fun o => ind (Fit (sampleInBall o))) = .ofReal admissible := by
  rw [admissible, ← mean_ind, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
theorem admissible_mem : 0 ≤ admissible ∧ admissible ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.ofReal_le_one.1 (admissible_eq ▸ mean_ind_le_one ..)⟩
theorem steers_mem : 0 ≤ steers ∧ steers ≤ 1 :=
  ⟨sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 admissible_mem.2) (sub_le_self _ admissible_mem.1)),
    sub_le_self _ (pow_nonneg (sub_nonneg.2 admissible_mem.2) _)⟩
theorem missed_eq : mean (Common.unif Out) (fun o => ind ¬ Fit (sampleInBall o)) = .ofReal (1 - admissible) := by
  rw [ENNReal.ofReal_sub _ admissible_mem.1, ENNReal.ofReal_one, ← admissible_eq]
  exact ENNReal.eq_sub_of_add_eq (mean_ind_ne_top _ _) ((add_comm ..).trans (mean_ind_add_not ..))
/-- The energy of a pick. -/
def gain (o : Option Pick) : ℝ := o.elim 0 fun p => energy p.c j
/-- The energy of a pick, as a share of its largest value. -/
def part (o : Option Pick) : ℝ≥0∞ := min 1 (.ofReal (gain j o / 3600))
/-- If the rule of the four low bits applies, the first admissible challenge is the pick. -/
theorem fresh_part {x : Pad 11} (low : (x 0).val % 16 = 0) :
    .ofReal (steers / 60) ≤ mean (freshly (Γ.rules sz) k x) (part j) + 64 * (1 / 2 ^ 300) := by
  have a := admissible_mem
  have e : mean (freshly (Γ.rules sz) k x) (part j) = (∑ i ∈ range 64, .ofReal (1 - admissible) ^ i) *
      mean (Common.unif Out) fun o => ind (Fit (sampleInBall o)) * min 1 (.ofReal (energy (sampleInBall o) j / 3600)) := by
    rw [← missed_eq, ← mean_first, ← unif_pi]
    simp only [freshly, mean_bind', mean_pure', Rules.pick, if_pos low]
    refine Eq.trans ?_ (mean_const (Common.unif (Fin 64 → Out)) _)
    refine mean_congr _ fun y _ => mean_congr _ fun o _ => ?_
    cases ((List.finRange 64).filter fun i => decide (Fit (sampleInBall (o i)))).head? with
    | none => simp [part, gain]
    | some i => rfl
  have w : .ofReal (admissible / 60) ≤ mean (Common.unif Out) (fun o => ind (Fit (sampleInBall o)) *
      min 1 (.ofReal (energy (sampleInBall o) j / 3600))) + 1 / 2 ^ 300 := by
    refine (ENNReal.mul_le_mul_iff_right (a := 3600) (by norm_num) (by norm_num)).1 ?_
    have c : (3600 : ℝ≥0∞) = .ofReal 3600 := (ENNReal.ofReal_ofNat 3600).symm
    have c' : (3600 : ℝ≥0∞) * .ofReal (admissible / 60) = 60 * .ofReal admissible := by
      rw [c, ← ENNReal.ofReal_ofNat 60, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      exact congrArg _ (by ring)
    rw [c', mul_add, ← mean_mul]
    refine (mean_energy j).trans (add_le_add (mean_mono _ fun o _ => ?_) (mul_le_mul_left (by norm_num) _))
    by_cases f : Fit (sampleInBall o)
    · have := energy_le f j
      rw [ind_pos f, one_mul, one_mul, min_eq_right (ENNReal.ofReal_le_one.2 (by linarith)), c, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [ind_neg f, zero_mul]; exact zero_le
  have s : (∑ i ∈ range 64, ENNReal.ofReal (1 - admissible) ^ i) ≤ 64 := (sum_le_card_nsmul _ _ 1 fun i _ =>
    pow_le_one' (ENNReal.ofReal_le_one.2 (by linarith)) _).trans_eq (by simp)
  rw [e]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_right w _).trans ((mul_add ..).trans_le (add_le_add le_rfl (mul_le_mul_left s _))))
  simp only [← ENNReal.ofReal_pow (sub_nonneg.2 a.2)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => pow_nonneg (sub_nonneg.2 a.2) _,
    ← ENNReal.ofReal_mul (sum_nonneg fun _ _ => pow_nonneg (sub_nonneg.2 a.2) _), steers, ← mul_neg_geom_sum]
  congr 1; ring
variable (hν : ∀ y, ν (.inl y) = Common.unif Out) {T : Tab (Hashes Γ)} {N : ℕ} (hT : Tab.size T ≤ N)
include hν hT
omit hν hT in
theorem low_share : (16 : ℝ≥0∞)⁻¹ ≤ mean (Common.unif (Pad 11)) fun x => ind ((x 0).val % 16 = 0) := by
  have e : mean (Common.unif (Pad 11)) (fun x => ind ((x 0).val % 16 = 0)) =
      mean (Common.unif (ZMod (2 ^ 11))) fun a => ind (a.val % 16 = 0) := by
    rw [unif_pi]; exact Gauss.mean_each_coord (fun _ => Common.unif (ZMod (2 ^ 11))) 0 fun a => ind (a.val % 16 = 0)
  have c : #{a : ZMod (2 ^ 11) | a.val % 16 = 0} = 128 := by decide +kernel
  have s : ∑ a : ZMod (2 ^ 11), ind (a.val % 16 = 0) = (128 : ℕ) := by
    rw [← c, card_filter, Nat.cast_sum]
    exact sum_congr rfl fun a _ => by unfold ind; split_ifs <;> simp
  rw [e, mean_unif, ZMod.card, s, ENNReal.le_div_iff_mul_le (by simp) (by simp),
    ← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff (by simp) (by simp)]
  norm_num
/-- One steering at a uniform sum of cells. -/
def once : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) (Option Pick) := do steerAt sz k mu (← sample (Common.unif (Pad 11)))
theorem once_part : 16⁻¹ * .ofReal (steers / 60) ≤ mean (lawWith (ro ν) (once sz k mu) T) (fun r => part j r.1) +
    (64 * (1 / 2 ^ 300) + (N + 64 : ℕ) * 2⁻¹ ^ 378 + N * (1 / 2 ^ 8000)) := by
  rw [once, mean_lawWith_sample_seq]
  refine (mul_le_mul_left low_share _).trans (le_trans ?_ (add_le_add_right (add_le_add_right (Signing.Fresh.known_rare T (Γ.rules sz) k mu hT) _) _))
  rw [← mean_mul_const, ← add_assoc, ← mean_add_const, ← mean_add]
  refine mean_mono _ fun x _ => ?_
  by_cases low : (x 0).val % 16 = 0
  swap
  · rw [ind_neg low, zero_mul]; exact zero_le
  rw [ind_pos low, one_mul]
  by_cases old : Signing.Fresh.Known T (Γ.rules sz) k mu x
  · rw [ind_pos old]; exact le_add_left (ENNReal.ofReal_le_one.2 (by linarith [steers_mem.2]))
  refine le_add_right ((fresh_part (Γ := Γ) sz k j low).trans ?_)
  rw [add_comm (64 * _), ← add_assoc]
  exact add_le_add_left (Signing.Fresh.steer hν T (Γ.rules sz) k mu x old (by push_cast; gcongr) _ fun _ => min_le_left ..) _
omit hν hT in
theorem gain_mem {r} (hr : r ∈ (lawWith (ro ν) (once sz k mu) T).support) : 0 ≤ gain j r.1 ∧ gain j r.1 ≤ 3600 := by
  rw [once, lawWith_sample_seq] at hr
  obtain ⟨x, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨g, -, e⟩ := mem_steerAt sz k mu hr
  cases h : r.1 with
  | none => exact ⟨le_rfl, by norm_num [gain]⟩
  | some p => exact ⟨sq_nonneg _, energy_le (fit_of_pick (e.symm.trans h)) j⟩
set_option exponentiation.threshold 500 in
/-- The exponential moment of one steering. -/
theorem once_moment (small : N ≤ 2 ^ 72) : mean (lawWith (ro ν) (once sz k mu) T) (fun r => .ofReal (exp (-(gain j r.1 / 3600)))) ≤
    .ofReal (exp (-(steers / 1920) + 2⁻¹ ^ 280)) := by
  have a0 := steers_mem.1
  set G := mean (lawWith (ro ν) (once sz k mu) T) fun r => .ofReal (exp (-(gain j r.1 / 3600)))
  set E := mean (lawWith (ro ν) (once sz k mu) T) fun r => part j r.1
  have one : G + .ofReal (1 / 2) * E ≤ 1 := by
    rw [← mean_mul, ← mean_add]
    refine mean_le _ fun r hr => (add_le_add le_rfl (mul_le_mul_right (min_le_right ..) _)).trans ?_
    obtain ⟨l, u⟩ := gain_mem sz k mu j hr
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (exp_pos _).le (by positivity), ENNReal.ofReal_le_one]
    have b := add_one_le_exp (gain j r.1 / 3600)
    have c : exp (-(gain j r.1 / 3600)) * exp (gain j r.1 / 3600) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have d := exp_pos (-(gain j r.1 / 3600))
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left b d.le, mul_nonneg l (sub_nonneg.2 u)]
  have G1 : G ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans one)
  have E1 : E ≠ ⊤ := mean_ne_top _ fun _ => min_le_left ..
  have h1 := ENNReal.toReal_mono ENNReal.one_ne_top one
  have h2 := ENNReal.toReal_mono (by finiteness) (once_part sz k mu j hν hT)
  rw [ENNReal.toReal_add G1 (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at h1
  rw [ENNReal.toReal_add E1 (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)] at h2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
    ENNReal.toReal_one] at h2
  have n : (N : ℝ) ≤ 2 ^ 72 := by exact_mod_cast small
  have t1 : ((N + 64 : ℕ) : ℝ) * 2⁻¹ ^ 378 ≤ 2⁻¹ ^ 285 :=
    (mul_le_mul_of_nonneg_right (show _ ≤ (2 : ℝ) ^ 73 by push_cast; linarith) (by positivity)).trans (by norm_num)
  have t2 : (N : ℝ) * (1 / 2 ^ 8000) ≤ 2⁻¹ ^ 285 := by
    rw [mul_one_div]
    exact (div_le_div₀ (by positivity) n (by positivity) (pow_le_pow_right₀ one_le_two (show 400 ≤ 8000 by norm_num))).trans (by norm_num)
  have t3 : 64 * ((1 : ℝ) / 2 ^ 300) ≤ 2⁻¹ ^ 285 := by norm_num
  have t4 : (2⁻¹ : ℝ) ^ 280 = 32 * 2⁻¹ ^ 285 := by norm_num
  have t5 : (0 : ℝ) ≤ 2⁻¹ ^ 285 := by positivity
  refine (ENNReal.le_ofReal_iff_toReal_le G1 (exp_pos _).le).2 (le_trans ?_ (add_one_le_exp _))
  rw [t4]
  generalize (2⁻¹ : ℝ) ^ 285 = t at *
  generalize ((N + 64 : ℕ) : ℝ) * 2⁻¹ ^ 378 = u at *
  generalize (N : ℝ) * (1 / 2 ^ 8000) = v at *
  generalize (1 : ℝ) / 2 ^ 300 = w at *
  linarith

end Glaze.Game.Untested.Proof.Narrow
