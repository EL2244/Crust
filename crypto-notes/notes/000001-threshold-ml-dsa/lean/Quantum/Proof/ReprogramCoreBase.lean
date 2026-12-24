import Quantum.Proof.ReprogramPlan
import Quantum.Proof.BaseForm
import Common.Prog
import Common.Oracle
/-! # Runs on joint states: the shape of a tree and norms

Each node but a call of set splits a run into weighted branches under additive maps that keep the norm in the sum. Good
records this shape with the cells that may still be read, so that each later step is one short induction. -/
noncomputable section
namespace Quantum.Reset
open Classical Common Joint
open scoped ENNReal
variable {C D Y α ι : Type} {S : Regs} [Fintype C] [Fintype Y]

/-- The mean squared norm in the extended reals. -/
def N (Ψ : State C Y S) : ℝ≥0∞ := .ofReal (nrm Ψ)
theorem nrm_pos (Ψ : State C Y S) : 0 ≤ nrm Ψ := div_nonneg (Finset.sum_nonneg fun _ _ => mass_nonneg _) (Nat.cast_nonneg _)
theorem N_ne_top (Ψ : State C Y S) : N Ψ ≠ ∞ := ENNReal.ofReal_ne_top
theorem nrm_le_of {Ψ Φ Δ : State C Y S} {a b : ℝ} (h : ∀ x, mass (Ψ x) ≤ a * mass (Φ x) + b * mass (Δ x)) :
    nrm Ψ ≤ a * nrm Φ + b * nrm Δ := by
  unfold nrm
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)
theorem nrm_comm (Ψ Φ : State C Y S) : nrm (Ψ - Φ) = nrm (Φ - Ψ) := by
  unfold nrm; simp only [Pi.sub_apply, mass_sub_comm (Ψ _)]
theorem nrm_near (Ψ Φ : State C Y S) {t : ℝ} (ht : 0 < t) : nrm Ψ ≤ (1 + t) * nrm Φ + (1 + 1 / t) * nrm (Ψ - Φ) :=
  nrm_le_of fun x => by simpa using mass_add_le (Φ x) (Ψ x - Φ x) ht
theorem nrm_sub_le (Ψ Φ : State C Y S) : nrm (Ψ - Φ) ≤ 2 * nrm Ψ + 2 * nrm Φ :=
  nrm_le_of fun x => by
    have := mass_parallelogram (Ψ x) (Φ x); have := mass_nonneg (Ψ x + Φ x); simp only [Pi.sub_apply]; linarith
theorem mass_signed (a b : S.Basis → ℂ) {t : ℝ} (ht : 0 < t) :
    mass a ≤ mass b + t * (mass a + mass b) + 1 / (2 * t) * mass (a - b) := by
  have h1 := sqrt_mass_le_add a b
  have ea := Real.sq_sqrt (mass_nonneg a); have eb := Real.sq_sqrt (mass_nonneg b); have ed := Real.sq_sqrt (mass_nonneg (a - b))
  have pa := Real.sqrt_nonneg (mass a); have pb := Real.sqrt_nonneg (mass b); have pd := Real.sqrt_nonneg (mass (a - b))
  rw [← ea, ← eb, ← ed]
  generalize √(mass a) = x at *; generalize √(mass b) = y at *; generalize √(mass (a - b)) = z at *
  have k : (x + y) * z ≤ t / 2 * (x + y) ^ 2 + 1 / (2 * t) * z ^ 2 := by
    have : t / 2 * (x + y) ^ 2 + 1 / (2 * t) * z ^ 2 - (x + y) * z = (t * (x + y) - z) ^ 2 / (2 * t) := by field_simp; ring
    have : 0 ≤ (t * (x + y) - z) ^ 2 / (2 * t) := by positivity
    linarith
  nlinarith [mul_le_mul_of_nonneg_left (show x - y ≤ z by linarith) (add_nonneg pa pb), mul_nonneg ht.le (sq_nonneg (x - y))]
theorem nrm_signed (Ψ Φ : State C Y S) {t : ℝ} (ht : 0 < t) :
    nrm Ψ ≤ nrm Φ + t * (nrm Ψ + nrm Φ) + 1 / (2 * t) * nrm (Ψ - Φ) := by
  unfold nrm
  rw [← add_div, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, ← Finset.sum_add_distrib, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => mass_signed _ _ ht) (Nat.cast_nonneg _)
/-- Parts that sum to zero add their norms to that of a common part. -/
theorem nrm_mean [Fintype ι] (a : State C Y S) (r : ι → State C Y S) (h : ∑ i, r i = 0) :
    ∑ i, nrm (a + r i) = Fintype.card ι * nrm a + ∑ i, nrm (r i) := by
  unfold nrm
  rw [← Finset.sum_div, ← Finset.sum_div, ← mul_div_assoc, ← add_div, Finset.sum_comm, Finset.mul_sum, Finset.sum_comm (f := fun i x => mass (r i x)),
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∑ i, r i x = 0 := by rw [← Finset.sum_apply, h]; rfl
  simp only [Pi.add_apply, mass_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Complex.re_sum, ← dotProduct_sum, e]; simp

theorem wsum_le {w A B : ι → ℝ≥0∞} (h : ∀ i, w i ≠ 0 → A i ≤ B i) : ∑' i, w i * A i ≤ ∑' i, w i * B i :=
  ENNReal.tsum_le_tsum fun i => by
    by_cases e : w i = 0
    · simp [e]
    · exact mul_le_mul_right (h i e) _
theorem wsum_add (w A B : ι → ℝ≥0∞) : ∑' i, w i * (A i + B i) = ∑' i, w i * A i + ∑' i, w i * B i := by
  simp only [mul_add, ENNReal.tsum_add]
theorem wsum_mul (w A : ι → ℝ≥0∞) (c : ℝ≥0∞) : ∑' i, w i * (c * A i) = c * ∑' i, w i * A i := by
  simp only [mul_left_comm (w _) c, ENNReal.tsum_mul_left]
theorem psum_const (p : PMF ι) (c : ℝ≥0∞) : ∑' i, p i * c = c := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

def cutHom (c : C) (y : Y) : State C Y S →+ State C Y S :=
  .mk' (cut c y) fun a b => by funext h; simp only [cut, Pi.add_apply]; split <;> simp
def actHom (A : Matrix S.Basis S.Basis ℂ) : State C Y S →+ State C Y S :=
  .mk' (fun Ψ h => A.mulVec (Ψ h)) fun a b => by funext h; simp [Matrix.mulVec_add]
def layHom (l : Finset (Fin S.K)) (f : S.X → Prog (ReprogramMany.Call C D) (ReprogramMany.Call.Reply Y) S.V) : State C Y S →+ State C Y S :=
  .mk' (lay rd l f) fun _ _ => rfl
def resetHom (L : Finset C) (u : C → Y) : State C Y S →+ State C Y S := .mk' (fun Ψ h => Ψ (reset L u h)) fun _ _ => rfl
def avgHom (L : Finset C) : State C Y S →+ State C Y S :=
  .mk' (Joint.avg L) fun a b => by funext h z; simp [Joint.avg, Finset.sum_add_distrib, add_div]

variable [Nonempty Y]
/-- The shape of a tree on whose branches at most r more cells are read. -/
inductive Good : Tr S C D Y α → ℕ → Prop
  | ret (a r) : Good (.ret a) r
  | set (p k r) : (∀ z, Good (k z) r) → Good (.ask (.set p) k) r
  | node (T) (ι : Type) (w : ι → ℝ≥0∞) (k : ι → Tr S C D Y α) (L : ι → State C Y S →+ State C Y S) (c r' r : ℕ) :
      (∀ m φ ω Ψ, run m φ ω T Ψ = ∑' i, w i * run m φ ω (k i) (L i Ψ)) → (∀ Ψ, ∑' i, w i * N (L i Ψ) = N Ψ) →
      (∀ i s Ψ, Deg s Ψ → Deg (s + c) (L i Ψ)) → c + r' ≤ r →
      (∀ m, Law.Calls isSet T.skel m → ∀ i, w i ≠ 0 → Law.Calls isSet (k i).skel m) →
      (∀ ε m, ReprogramMany.Sets ε T.skel m → ∀ i, w i ≠ 0 → ReprogramMany.Sets ε (k i).skel m) →
      (∀ i, w i ≠ 0 → Good (k i) r') → Good T r

omit [Fintype C] [Fintype Y] [Nonempty Y] in
theorem local_rd : Local (rd (C := C) (D := D) (Y := Y)) 1 := fun
  | .ask c => ⟨{c}, by simp, fun h h' e => by simp only [rd, e c (Finset.mem_singleton_self c)]⟩
  | .set _ => ⟨∅, by simp, fun _ _ _ => rfl⟩
theorem good (hD : Degrees) (hN : Norms) (J : ℕ) (T : Tr S C D Y α) : ∀ q d n, T.Caps isAsk (Law.Plain isAsk · J) q d n →
    Good T (J * q + n) := by
  induction T with
  | ret a => exact fun _ _ _ _ => .ret a _
  | draw p k ih =>
    intro q d n h
    exact .node _ _ p k (fun _ => .id _) 0 _ _ (fun _ _ _ _ => rfl) (fun Ψ => psum_const p _) (fun _ _ _ h => h) (by simp)
      (fun _ hm i hi => hm i hi) (fun _ _ hm i hi => hm i hi) fun i hi => ih i q d n (h i hi)
  | ask x k ih =>
    intro q d n h
    cases x with
    | set p => exact .set p k _ fun z => ih z q d n (h.2 z)
    | ask c =>
      have h1 : 1 ≤ n := h.1
      refine .node _ Y (fun _ => 1) k (cutHom c) 1 (J * q + (n - 1)) _ (fun m φ ω Ψ => ?_) (fun Ψ => ?_)
        (fun y s Ψ e => (hD C Y (ReprogramMany.Call C D) (ReprogramMany.Call.Reply Y) S Ψ s e).2.1 c y) (by omega) (fun _ hm i _ => hm.2 i)
        (fun _ _ hm i _ => hm i) fun y _ => ih y q d (n - 1) (h.2 y)
      · simp only [tsum_fintype, one_mul]; rfl
      · simp only [tsum_fintype, one_mul, N]
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => nrm_pos _]
        exact congrArg _ ((hN C Y S Ψ Ψ ∅).2.1 c)
  | act m op k ih =>
    intro q d n h
    refine .node _ _ (fun _ => 1) k (fun o => actHom (op o)) 0 _ _ (fun m φ ω Ψ => ?_) (fun Ψ => ?_)
      (fun o s Ψ e => (hD C Y (ReprogramMany.Call C D) (ReprogramMany.Call.Reply Y) S Ψ s e).2.2.1 (op o)) (by simp)
      (fun _ hm i _ => hm i (by simp)) (fun _ _ hm i _ => hm i (by simp)) fun o _ => ih o q d n (h.2 o)
    · simp only [tsum_fintype, one_mul]; rfl
    · simp only [tsum_fintype, one_mul, N]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => nrm_pos _]
      congr 1
      unfold nrm
      rw [← Finset.sum_div, Finset.sum_comm]
      exact congrArg (· / _) (Finset.sum_congr rfl fun x _ => sum_mass_op h.1 (Ψ x))
  | layer l f k ih =>
    intro q d n h
    have hq : l.card ≤ q := h.2.1
    refine .node _ Unit (fun _ => 1) (fun _ => k) (fun _ => layHom l f) (1 * J * l.card) (J * (q - l.card) + n) _
      (fun m φ ω Ψ => ?_) (fun Ψ => ?_)
      (fun _ s Ψ e => (hD C Y (ReprogramMany.Call C D) (ReprogramMany.Call.Reply Y) S Ψ s e).2.2.2.2 rd 1 isAsk J l f local_rd h.1) ?_
      (fun _ hm _ _ => hm) (fun _ _ hm _ _ => hm) fun _ _ => ih _ _ _ h.2.2.2
    · simp only [tsum_fintype, one_mul, Finset.univ_unique, Finset.sum_singleton]; rfl
    · simp only [tsum_fintype, one_mul, Finset.univ_unique, Finset.sum_singleton, N, nrm]
      congr 2
      exact Finset.sum_congr rfl fun x _ => mass_shift _ _ _
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hq
      rw [Nat.add_sub_cancel_left, one_mul, Nat.mul_add]; omega
end Quantum.Reset
