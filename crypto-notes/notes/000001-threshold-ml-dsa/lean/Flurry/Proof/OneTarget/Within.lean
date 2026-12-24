import Flurry.Statement.OneTarget
import Flurry.Proof.HintAll
/-! # The cost of rounding counts only the hints that use up precision -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Classical Function
open scoped ENNReal
open Common
namespace Flurry.OneTarget
open Common.Gauss Bridged
variable {M : Machine} {n : ℕ}

/-- The place of the first coefficient of the second part. -/
def spot : Place := .inr (finProdFinEquiv ((0 : Fin 6), (0 : Fin 256)))
theorem times_spot (c : Fin 256 → ℤ) (j : Fin 256) : times₂ c (.inr (finProdFinEquiv ((0 : Fin 6), j))) spot = c j := by
  simp only [times₂, spot, fromBlocks_apply₂₂, times, of_apply, scale, ringMul, fpe_div, fpe_mod]
  rw [Finset.sum_eq_single 0 (fun e _ he => by
    rw [Pi.single_eq_of_ne (by simpa using he), mul_zero]) (by simp)]
  simp
/-- A hint on a challenge other than 0 lowers the precision at this place. -/
theorem less_spot (h : ∀ T, 2 < (M.row T).σ1 ∧ 2 < (M.row T).σ2) {x : Ask} (hx : 0 < x.k) (hc : x.c ≠ 0) (b : Precision) :
    M.less x b spot spot ≤ b spot spot - 1 / (x.k * ((M.row x.T).σ2 ^ 2 - 4)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
  have e : ((times₂ x.c)ᵀ * diagonal (M.noise x)⁻¹ * times₂ x.c) spot spot =
      ∑ i, (M.noise x i)⁻¹ * times₂ x.c i spot ^ 2 := by
    rw [mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_diagonal, transpose_apply, Pi.inv_apply]; ring
  rw [Machine.less, Matrix.sub_apply, e]
  refine sub_le_sub_left (le_trans ?_ (Finset.single_le_sum (f := fun i => (M.noise x i)⁻¹ * times₂ x.c i spot ^ 2)
    (fun i _ => mul_nonneg (inv_pos.2 (noise_pos M h hx i)).le (sq_nonneg _))
    (Finset.mem_univ (.inr (finProdFinEquiv ((0 : Fin 6), j)))))) _
  have one : (1 : ℝ) ≤ (x.c j : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs hj)
  have p := inv_pos.2 (noise_pos M h hx (.inr (finProdFinEquiv ((0 : Fin 6), j))))
  rw [times_spot, one_div]
  exact le_mul_of_one_le_right p.le one
theorem potential {k n s s' b b' m : ℝ} (k0 : 0 < k) (kn : k ≤ n) (s0 : 0 < s) (s1 : 0 < s') (b0 : 0 < b')
    (h : b' ≤ b - 1 / (k * s)) (h0 : n * s * b ≤ m + 1) (h1 : n * s' * b ≤ m + 1) : n * s' * b' ≤ m := by
  have n0 : 0 < n := k0.trans_le kn
  have l : b' ≤ b - 1 / (n * s) := h.trans (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) _)
  have e (t : ℝ) (t0 : 0 < t) : n * t * b' ≤ n * t * b - t / s :=
    (mul_le_mul_of_nonneg_left l (by positivity)).trans_eq (by field_simp)
  rcases le_total s' s with c | c
  · have := e s s0
    rw [div_self s0.ne'] at this
    exact (by gcongr : n * s' * b' ≤ n * s * b').trans (by linarith)
  · have := e s' s1
    have := (one_le_div s0).2 c
    linarith
/-- At most m more hints can pass from the precision b. -/
def Room (M : Machine) (n m : ℕ) (b : Precision) : Prop := ∀ T, n * ((M.row T).σ2 ^ 2 - 4) * b spot spot ≤ m
theorem Room.step (h : ∀ T, 2 < (M.row T).σ1 ∧ 2 < (M.row T).σ2) {m : ℕ} {b : Precision} (r : Room M n m b) {x : Ask}
    (hx : M.Takes x b) (hi : ¬ (x.c = 0 ∨ n < x.k)) : ∃ m', m = m' + 1 ∧ Room M n m' (M.less x b) := by
  have s0 (T) : 0 < (M.row T).σ2 ^ 2 - 4 := by nlinarith [h T]
  have k0 : (0 : ℝ) < x.k := by exact_mod_cast hx.1
  have kn : (x.k : ℝ) ≤ n := by exact_mod_cast not_lt.1 fun c => hi (.inr c)
  have l := less_spot h hx.1 (fun c => hi (.inl c)) b
  have b0 : 0 < M.less x b spot spot := hx.2.diag_pos
  cases m with
  | zero =>
    have := potential (m := -1) k0 kn (s0 _) (s0 x.T) b0 l (by simpa using r x.T) (by simpa using r x.T)
    have := mul_pos (mul_pos (k0.trans_le kn) (s0 x.T)) b0
    linarith
  | succ m => exact ⟨m, rfl, fun T => potential k0 kn (s0 _) (s0 T) b0 l (by exact_mod_cast r x.T) (by exact_mod_cast r T)⟩

/-- The player that follows the precision b and answers the calls that the machine would refuse by itself. -/
def trim (M : Machine) : Pl → Precision → Pl
  | .ret a, _ => .ret a
  | .draw p k, b => .draw p fun x => trim M (k x) b
  | .ask (.inl y) k, b => .ask (.inl y) fun o => trim M (k o) b
  | .ask (.inr x) k, b => if M.Takes x b then .ask (.inr x) fun r => trim M (k r) (M.less x b) else trim M (k none) b
theorem calls_trim (h : ∀ T, 2 < (M.row T).σ1 ∧ 2 < (M.row T).σ2) (p : Pl) :
    ∀ (m : ℕ) (b : Precision), Room M n m b → Law.Calls (idle n) p 0 → Law.Calls Sum.isRight (trim M p b) m := by
  induction p with
  | ret a => exact fun _ _ _ _ => trivial
  | draw p k ih => exact fun m b hr hn x hx => ih x m b hr (hn x hx)
  | ask x k ih =>
    intro m b hr hn
    have hm : ∀ r, Law.Calls (idle n) (k r) 0 := fun r => by simpa using hn.2 r
    rcases x with y | x
    · exact ⟨Nat.zero_le _, fun o => ih o m b hr (hm o)⟩
    · rw [trim]
      split_ifs with hx
      · obtain ⟨m, rfl, hr'⟩ := hr.step h hx (by simpa [idle] using hn.1)
        exact ⟨Nat.le_add_left .., fun r => ih r m _ hr' (hm r)⟩
      · exact ih none m b hr (hm _)
theorem value_trim (s : Pair) (p : Pl) : ∀ T b, value M s (trim M p b) T b = value M s p T b := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | draw p k ih => intro T b; simp only [trim, value, ih]
  | ask x k ih =>
    intro T b
    rcases x with y | x
    · simp only [trim, value, ih]
    · rw [trim]
      split_ifs with hx
      · simp only [value, if_pos hx, ih]
      · rw [ih, value, if_neg hx]
theorem bridged_trim (p : Pl) : ∀ T b V, bridged M (trim M p b) T b V = bridged M p T b V := by
  induction p with
  | ret a => exact fun _ _ _ => rfl
  | draw p k ih => intro T b V; simp only [trim, bridged, ih]
  | ask x k ih =>
    intro T b V
    rcases x with y | x
    · simp only [trim, bridged, ih]
    · rw [trim]
      split_ifs with hx
      · simp only [bridged, if_pos hx, ih]
      · rw [ih, bridged, if_neg hx]
/-- The trimmed player asks for at most cap hints. -/
theorem calls_trimmed (F : M.Fits) {cap : ℕ} (hc : Caps M n cap) {D : Hinted Prop} (hv : ∀ A t, Law.Calls (idle n) (D A t) 0) (A t) :
    Law.Calls Sum.isRight (trim M (D A t) M.first) cap :=
  calls_trim F.1 _ cap _ (fun T => by rw [Machine.first, diagonal_apply_eq]; exact hc T) (hv A t)
theorem lift_trim (D : Hinted Prop) : M.lift (fun A t => trim M (D A t) M.first) = M.lift D := by
  funext A f b; simp only [Machine.lift, bridged_trim]
/-- Both cases of the reduction lie within the cost of rounding cap hints of the machine. -/
theorem sides (F : M.Fits) {cap : ℕ} (hc : Caps M n cap) (D : Hinted Prop) (hv : ∀ A t, Law.Calls (idle n) (D A t) 0) (real : Prop) :
    whole M D real ≤ .ofReal (rounding cap) * run M D real ∧ run M D real ≤ .ofReal (rounding cap) * whole M D real := by
  simpa only [Bridged.whole, Bridged.run, value_trim, lift_trim] using Bridged.sides F _ (calls_trimmed F hc hv) real
end Flurry.OneTarget
