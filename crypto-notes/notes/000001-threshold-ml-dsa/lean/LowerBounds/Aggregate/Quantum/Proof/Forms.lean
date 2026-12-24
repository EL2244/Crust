import LowerBounds.Aggregate.Quantum.Statement
import Quantum.Textbook.Proof.Hiding
/-! # Runs with a continuation, and the weight of a point

The form `ends` sums, over the branches of a program, a value of the result and of the vector that is left. One-way to hiding
holds for it if the value is itself the chance of a later run. The weight of a run on a set is at most the sum of its
weights on the points of the set, and these sum to at most the number of calls. -/
noncomputable section
namespace LowerBounds.Aggregate.Quantum
open Classical Matrix _root_.Quantum _root_.Quantum.Textbook _root_.Quantum.Reset
open Common (avg)
open scoped ENNReal
variable {X α β ι : Type} {V : X → Type} {S : Regs}

/-- The sum of `Φ` over the ends of the branches. -/
def ends (g : (x : X) → V x) (Φ : α → (S.Basis → ℂ) → ℝ≥0∞) : Tree S X V α → (S.Basis → ℂ) → ℝ≥0∞
  | .ret a, ψ => Φ a ψ
  | .draw p k, ψ => ∑' b, p b * ends g Φ (k b) ψ
  | .ask x k, ψ => ends g Φ (k (g x)) ψ
  | .act _ op k, ψ => ∑ o, ends g Φ (k o) (op o *ᵥ ψ)
  | .layer l f k, ψ => ends g Φ k (shift l (fun x => val g (f x)) ψ)

theorem frm_andThen (g : (x : X) → V x) (φ : β → ℝ≥0∞) (t : Tree S X V α) (k : α → Tree S X V β) (ψ) :
    frm g φ (andThen t k) ψ = ends g (fun a => frm g φ (k a)) t ψ := by
  induction t generalizing ψ with
  | ret a => rfl
  | draw p f ih => simp only [andThen, frm, ends, ih]
  | ask x f ih => exact ih _ ψ
  | act m op f ih => simp only [andThen, frm, ends, ih]
  | layer l f t ih => exact ih _
theorem frm_ends (g : (x : X) → V x) (φ : α → ℝ≥0∞) (t : Tree S X V α) (ψ) :
    frm g φ t ψ = ends g (fun a u => φ a * M u) t ψ := by
  induction t generalizing ψ with
  | ret a => rfl
  | draw p f ih => simp only [frm, ends, ih]
  | ask x f ih => exact ih _ ψ
  | act m op f ih => simp only [frm, ends, ih]
  | layer l f t ih => exact ih _
theorem fits_andThen {t : Tree S X V α} {k : α → Tree S X V β} {q d h q' d' h'} (c : Fits t q d h)
    (c' : ∀ a, Fits (k a) q' d' h') : Fits (andThen t k) (q + q') (d + d') (h + h') := by
  induction t generalizing q d h with
  | ret a => exact (c' a).mono (fun _ e => e) le_add_self le_add_self le_add_self
  | draw p f ih => exact fun b hb => ih b (c b hb)
  | ask x f ih =>
    have h1 : 1 ≤ h := c.1
    exact ⟨h1.trans le_self_add, fun r => (ih r (c.2 r)).mono (fun _ e => e) le_rfl le_rfl
      (show h - 1 + h' ≤ h + h' - 1 by omega)⟩
  | act m op f ih => exact ⟨c.1, fun i => ih i (c.2 i)⟩
  | layer l f t ih =>
    have h1 := c.2.1
    have h2 := c.2.2.1
    exact ⟨c.1, h1.trans le_self_add, h2.trans le_self_add, (ih c.2.2.2).mono (fun _ e => e) (by omega) (by omega) le_rfl⟩

section Linear
variable (g : (x : X) → V x) {Φ Φ' : α → (S.Basis → ℂ) → ℝ≥0∞} (t : Tree S X V α) (ψ : S.Basis → ℂ)
theorem ends_mono (h : ∀ a u, Φ a u ≤ Φ' a u) : ends g Φ t ψ ≤ ends g Φ' t ψ := by
  induction t generalizing ψ with
  | ret a => exact h a ψ
  | draw p f ih => exact wsum_le fun b _ => ih b ψ
  | ask x f ih => exact ih _ ψ
  | act m op f ih => exact Finset.sum_le_sum fun o _ => ih o _
  | layer l f t ih => exact ih _
theorem ends_add (Φ Φ' : α → (S.Basis → ℂ) → ℝ≥0∞) :
    ends g (fun a u => Φ a u + Φ' a u) t ψ = ends g Φ t ψ + ends g Φ' t ψ := by
  induction t generalizing ψ with
  | ret a => rfl
  | draw p f ih => simp only [ends, ih, wsum_add]
  | ask x f ih => exact ih _ ψ
  | act m op f ih => simp only [ends, ih, Finset.sum_add_distrib]
  | layer l f t ih => exact ih _
theorem ends_mul (c : ℝ≥0∞) (Φ : α → (S.Basis → ℂ) → ℝ≥0∞) : ends g (fun a u => c * Φ a u) t ψ = c * ends g Φ t ψ := by
  induction t generalizing ψ with
  | ret a => rfl
  | draw p f ih => simp only [ends, ih, wsum_mul]
  | ask x f ih => exact ih _ ψ
  | act m op f ih => simp only [ends, ih, Finset.mul_sum]
  | layer l f t ih => exact ih _
theorem ends_sum (s : Finset ι) (Φ : ι → α → (S.Basis → ℂ) → ℝ≥0∞) :
    ends g (fun a u => ∑ i ∈ s, Φ i a u) t ψ = ∑ i ∈ s, ends g (Φ i) t ψ := by
  induction s using Finset.induction_on with
  | empty => simpa using ends_mul g t ψ 0 fun _ _ => 0
  | insert i s hi ih => simp only [Finset.sum_insert hi, ends_add, ih]
theorem ends_M {t : Tree S X V α} {q d h} (c : Fits t q d h) : ends g (fun _ u => M u) t ψ = M ψ := by
  have := (frm_eq g (fun _ => 1) c ψ).symm
  rw [frm_ends, show avg _ (fun _ => (1 : ℝ≥0∞)) = 1 from psum_const _ 1] at this
  simpa only [one_mul] using this
/-- A value that is at most `c` times the squared norm at each end. -/
theorem ends_le {t : Tree S X V α} {q d h} (c : Fits t q d h) {b : ℝ≥0∞} (hΦ : ∀ a u, Φ a u ≤ b * M u) :
    ends g Φ t ψ ≤ b * M ψ := (ends_mono g t ψ hΦ).trans (by rw [ends_mul, ends_M g ψ c])
end Linear

/-- The inequality of a leaf holds for the chance of a later run on one oracle. -/
theorem frm_leaf {K L a b a' b' : ℝ≥0∞} (leaf : Leaf S K L a b a' b') (g : (x : X) → V x) {φ : α → ℝ≥0∞} (hφ : ∀ y, φ y ≤ 1)
    {t : Tree S X V α} {q d n} (c : Fits t q d n) (u w : S.Basis → ℂ) :
    frm g φ t u + (a * M u + b * M w) ≤ K * frm g φ t w + (a' * M u + b' * M w) + L * M (u - w) := by
  induction t generalizing q d n u w with
  | ret y => exact leaf.2 _ (hφ y) u w
  | draw p k ih =>
    simp only [frm]
    rw [← psum_const p (a * M u + b * M w), ← psum_const p (a' * M u + b' * M w), ← psum_const p (L * M (u - w))]
    simp only [← wsum_add, ← wsum_mul]
    exact wsum_le fun y hy => ih y (c y hy) u w
  | ask x k ih => exact ih _ (c.2 _) u w
  | act m op k ih =>
    simp only [frm]
    rw [← M_op c.1 u, ← M_op c.1 w, ← M_op c.1 (u - w)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mulVec_sub]
    exact Finset.sum_le_sum fun i _ => ih i (c.2 i) _ _
  | layer l f k ih =>
    have key := ih c.2.2.2 (shift l (fun x => val g (f x)) u) (shift l (fun x => val g (f x)) w)
    rwa [← shift_sub, M_shift, M_shift, M_shift] at key

/-- One-way to hiding at two fixed functions, with a continuation. -/
theorem coreK {K L a b a' b' : ℝ≥0∞} (leaf : Leaf S K L a b a' b') (F : Bool → (x : X) → V x) {B : Set X}
    (e : ∀ x, x ∉ B → F true x = F false x) {Φ : α → (S.Basis → ℂ) → ℝ≥0∞} (h1 : ∀ y u, Φ y u ≤ M u)
    (hΦ : ∀ y u w, Φ y u + (a * M u + b * M w) ≤ K * Φ y w + (a' * M u + b' * M w) + L * M (u - w)) (t : Tree S X V α) :
    ∀ {q d n : ℕ} (u w : S.Basis → ℂ) (c : ℝ), 0 < c → Fits t q d n →
    ends (F false) Φ t u + (a * M u + b * M w) ≤ K * (ends (F true) Φ t w + lost (F false) B t u) +
      (a' * M u + b' * M w) + L * (.ofReal ((c + d) / c * mass (u - w)) + .ofReal (4 * (c + d)) * hits (F false) B t u) := by
  have far (u w : S.Basis → ℂ) (c : ℝ) (hc : 0 < c) (d : ℕ) (y) : L * M (u - w) ≤ L * (.ofReal ((c + d) / c * mass (u - w)) + y) :=
    mul_le_mul_right (le_add_right (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (mass_nonneg _)
      ((le_div_iff₀ hc).2 (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))))) _
  induction t with
  | ret y => exact fun u w c hc _ => (hΦ y u w).trans (add_le_add (by simp [ends, lost]) (far u w c hc _ _))
  | draw p k ih =>
    intro q d n u w c hc h
    simp only [ends, lost, hits]
    rw [← psum_const p (a * M u + b * M w), ← psum_const p (a' * M u + b' * M w),
      ← psum_const p (ENNReal.ofReal ((c + d) / c * mass (u - w)))]
    simp only [← wsum_add, ← wsum_mul]
    exact wsum_le fun y hy => ih y u w c hc (h y hy)
  | ask x k ih =>
    intro q d n u w c hc h
    simp only [ends, lost, hits]
    by_cases hx : x ∈ B
    · have top : ends (F false) Φ (k (F false x)) u ≤ M u :=
        (ends_le (b := 1) _ u (h.2 (F false x)) fun y u => (h1 y u).trans (one_mul _).ge).trans (one_mul _).le
      simp only [ind, hx, if_true, one_mul]
      have := leaf.2 0 zero_le u w
      simp only [zero_mul, mul_zero, zero_add] at this
      rw [add_assoc]
      exact add_le_add (top.trans ((le_add_left le_self_add).trans (le_mul_of_one_le_left' leaf.1)))
        (this.trans (add_le_add_right (far u w c hc _ _) _))
    · simp only [ind, hx, if_false, zero_mul, zero_add, e x hx]
      exact ih _ u w c hc (h.2 _)
  | act m op k ih =>
    intro q d n u w c hc h
    have hd : ENNReal.ofReal ((c + d) / c * mass (u - w)) = ∑ i, .ofReal ((c + d) / c * mass (op i *ᵥ u - op i *ᵥ w)) := by
      simp only [← mulVec_sub]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (by positivity) (mass_nonneg _), ← Finset.mul_sum,
        sum_mass_op h.1]
    simp only [ends, lost, hits]
    rw [hd, ← M_op h.1 u, ← M_op h.1 w]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ih i _ _ c hc (h.2 i)
  | layer l f k ih =>
    intro q d n u w c hc h
    have key := ih (shift l (fun x => val (F false) (f x)) u) (shift l (fun x => val (F true) (f x)) w) (c + 1) (by linarith) h.2.2.2
    have hd : c + 1 + ((d - 1 : ℕ) : ℝ) = c + d := by rw [Nat.cast_sub h.2.2.1]; push_cast; ring
    rw [hd, M_shift, M_shift] at key
    refine key.trans (add_le_add_right (mul_le_mul_right ?_ _) _)
    rw [hits, mul_add (ENNReal.ofReal (4 * (c + d))), ← add_assoc]
    refine add_le_add_left (layer_step l _ _ (fun x => val (F true) (f x)) u w _ (fun y => ∃ i ∈ l, Hit B (f (y i)))
      (fun z hz i hi => ?_) hc (by positivity) ?_) _
    · exact (val_eq e (h.1 (z.1 i)) fun r => hz ⟨i, hi, r⟩).symm
    · simp only [shift_sub]; abel

theorem M_ne_top (ψ : S.Basis → ℂ) : M ψ ≠ ⊤ := ENNReal.ofReal_ne_top
theorem le_of_small {x y z : ℝ≥0∞} (hz : z ≠ ⊤) (h : ∀ c : ℝ, 0 < c → x ≤ y + .ofReal c * z) : x ≤ y :=
  ENNReal.le_of_forall_pos_le_add fun η hη _ => (h (η / (z.toReal + 1)) (by positivity)).trans (add_le_add_right (by
    lift z to NNReal using hz
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := η), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ENNReal.toReal_ofReal (NNReal.coe_nonneg z), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) η.2) _)

/-- A continuation: at most the squared norm, and stable in the sense of the additive leaf. -/
def Later (Φ : α → (S.Basis → ℂ) → ℝ≥0∞) : Prop := (∀ y u, Φ y u ≤ M u) ∧ ∀ (τ : ℝ), 0 < τ → ∀ y u w,
  Φ y u + (0 * M u + .ofReal (1 / 2) * M w) ≤ 1 * Φ y w + (.ofReal (1 / 2 + τ / 2) * M u + .ofReal (τ / 2) * M w) +
    .ofReal (1 / (4 * τ)) * M (u - w)
theorem later_frm (g : (x : X) → V x) {φ : α → β → ℝ≥0∞} (hφ : ∀ a y, φ a y ≤ 1) {k : α → Tree S X V β} {q d n}
    (c : ∀ a, Fits (k a) q d n) : Later fun a => frm g (φ a) (k a) :=
  ⟨fun a u => frm_le g (hφ a) (c a) u, fun _ hτ a u w => frm_leaf (leaf_add hτ) g (hφ a) (c a) u w⟩
theorem later_leaf {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) : Later (S := S) fun a u => φ a * M u :=
  ⟨fun a _ => mul_le_of_le_one_left' (hφ a), fun _ hτ a u w => (leaf_add hτ).2 _ (hφ a) u w⟩

/-- The additive form, from one vector. Both weights are those of the run on `g`. -/
theorem ends_near {g g' : (x : X) → V x} {B : Set X} (e : ∀ x, x ∉ B → g' x = g x) {Φ : α → (S.Basis → ℂ) → ℝ≥0∞}
    (hΦ : Later Φ) {t : Tree S X V α} {q d n} (c : Fits t q d n) (ψ) {τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) :
    ends g Φ t ψ ≤ ends g' Φ t ψ + lost g B t ψ + .ofReal τ * M ψ + .ofReal ((κ + d) / τ) * hits g B t ψ := by
  have key := coreK (leaf_add hτ) (fun b => cond b g' g) e hΦ.1 (hΦ.2 τ hτ) t ψ ψ κ hκ c
  simp only [cond, sub_self, mass_zero, mul_zero, ENNReal.ofReal_zero, zero_add, zero_mul, one_mul] at key
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show 1 / 2 + τ / 2 + τ / 2 = τ + 1 / 2 by ring, ENNReal.ofReal_add hτ.le (by norm_num), add_mul,
    show 1 / (4 * τ) * (4 * (κ + d)) = (κ + d) / τ by field_simp] at key
  refine (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (M_ne_top ψ))).1 (key.trans (le_of_eq ?_))
  ring

/-! ## The weight of a point -/
theorem wsum_fin [Fintype ι] (p : β → ℝ≥0∞) (F : ι → β → ℝ≥0∞) : ∑' b, p b * ∑ i, F i b = ∑ i, ∑' b, p b * F i b := by
  simp only [Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
variable [Fintype X] (g : (x : X) → V x) (B : Set X)
theorem hits_points (t : Tree S X V α) (ψ) : hits g B t ψ ≤ ∑ x, ind (· ∈ B) x * hits g {x} t ψ := by
  induction t generalizing ψ with
  | ret a => exact zero_le
  | draw p k ih => simp only [hits, ← wsum_mul, ← wsum_fin]; exact wsum_le fun b _ => ih b ψ
  | ask x k ih => exact ih _ ψ
  | act m op k ih =>
    simp only [hits, Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_le_sum fun o _ => ih o _
  | layer l f k ih =>
    simp only [hits, mul_add, Finset.sum_add_distrib]
    refine add_le_add ?_ (ih _)
    simp only [part, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_left ?_ _
    by_cases hz : ∃ u ∈ l, Hit B (f (z.1 u))
    · obtain ⟨u, hu, x, hx, k, e⟩ := hz
      refine (ind_le _ _).trans (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ x)))
      rw [ind, if_pos hx, ind, if_pos ⟨u, hu, x, rfl, k, e⟩, one_mul]
    · rw [ind, if_neg hz]; exact zero_le
theorem lost_points (t : Tree S X V α) (ψ) : lost g B t ψ ≤ ∑ x, ind (· ∈ B) x * lost g {x} t ψ := by
  induction t generalizing ψ with
  | ret a => exact zero_le
  | draw p k ih => simp only [lost, ← wsum_mul, ← wsum_fin]; exact wsum_le fun b _ => ih b ψ
  | ask x k ih =>
    simp only [lost, mul_add, Finset.sum_add_distrib]
    refine add_le_add (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ x))) (ih _ ψ)
    simp [ind]
  | act m op k ih =>
    simp only [lost, Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_le_sum fun o _ => ih o _
  | layer l f k ih => exact ih _
theorem points_total {t : Tree S X V α} {q d h} (c : Fits t q d h) (ψ) :
    ∑ x, hits g {x} t ψ ≤ q * M ψ ∧ ∑ x, lost g {x} t ψ ≤ h * M ψ := by
  have := weights (fun _ : X => 1) (fun x => {x}) 1 (fun x => by
    rw [tsum_eq_single x fun y hy => by simp [ind, hy.symm]]; simp [ind]) g c ψ
  simpa only [one_mul, mul_one, tsum_fintype] using this

/-- The weight of a run at a point: of its layers and of its classical calls. -/
def wt (t : Tree S X V α) (ψ : S.Basis → ℂ) (x : X) : ℝ≥0∞ := hits g {x} t ψ + lost g {x} t ψ
theorem wt_total {t : Tree S X V α} {q d h n} (c : Fits t q d h) (hn : q + h ≤ n) (ψ) : ∑ x, wt g t ψ x ≤ n * M ψ := by
  simp only [wt, Finset.sum_add_distrib]
  refine (add_le_add (points_total g c ψ).1 (points_total g c ψ).2).trans ?_
  rw [← add_mul]; exact mul_le_mul_left (by exact_mod_cast hn) _

variable {g B}
/-- A change of the oracle on `B` costs `n r` and the weight on `B` over `r`, for each `r` in `(0, 1]`. -/
theorem ends_change {g' : (x : X) → V x} (e : ∀ x, x ∉ B → g' x = g x) {Φ : α → (S.Basis → ℂ) → ℝ≥0∞} (hΦ : Later Φ)
    {t : Tree S X V α} {q d h n : ℕ} (c : Fits t q d h) (hn : d ≤ n) (ψ) {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
    ends g Φ t ψ ≤ ends g' Φ t ψ + (.ofReal (n * r) * M ψ + .ofReal (1 / r) * ∑ x, ind (· ∈ B) x * wt g t ψ x) := by
  refine le_of_small (M_ne_top ψ) fun η hη => (ends_near e hΦ c ψ (τ := n * r + η) (κ := η / r) (by positivity) (by positivity)).trans ?_
  have a1 : ENNReal.ofReal ((η / r + d) / (n * r + η)) ≤ .ofReal (1 / r) := ENNReal.ofReal_le_ofReal (by
    rw [div_le_div_iff₀ (by positivity) h0, add_mul, div_mul_cancel₀ _ h0.ne', one_mul, add_comm]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h0.le) _)
  have a2 : lost g B t ψ ≤ .ofReal (1 / r) * lost g B t ψ :=
    le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ((le_div_iff₀ h0).2 (by linarith)))
  rw [ENNReal.ofReal_add (by positivity) hη.le, add_mul]
  simp only [wt, mul_add, Finset.sum_add_distrib]
  have a3 := mul_le_mul' a1 (hits_points g B t ψ)
  have a4 := a2.trans (mul_le_mul_right (lost_points g B t ψ) _)
  refine (add_le_add (add_le_add_left (add_le_add_right a4 _) _) a3).trans (le_of_eq ?_)
  ring

omit [Fintype X] in
/-- A point at which a change of the oracle moves the chance from `3/4` to `1/4` has weight. -/
theorem heavy_of_gap {g' : (x : X) → V x} {x : X} (e : ∀ y, y ≠ x → g' y = g y) {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1)
    {t : Tree S X V α} {q d h : ℕ} (c : Fits t q d h) (ψ) (h3 : 3 * M ψ ≤ 4 * frm g φ t ψ) (h1 : 4 * frm g' φ t ψ ≤ M ψ) :
    M ψ ≤ 16 * d * hits g {x} t ψ + 4 * lost g {x} t ψ := by
  have fin : hits g {x} t ψ ≠ ⊤ := by
    have := (weights (fun _ : Unit => 1) (fun _ => {x}) 1 (fun y => by simpa using ind_le _ _) g c ψ).1
    simp only [one_mul, mul_one, tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at this
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (M_ne_top ψ)) this
  refine le_of_small (z := 16 * hits g {x} t ψ) (ENNReal.mul_ne_top (by simp) fin) fun κ hκ => ?_
  have key := mul_le_mul_right (ends_near (B := {x}) e (later_leaf hφ) c ψ (τ := 1 / 4) (by norm_num) hκ) 4
  rw [← frm_ends, ← frm_ends, show (κ + d) / (1 / 4) = 4 * (κ + d) by ring, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_add hκ.le (Nat.cast_nonneg d), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, mul_add, mul_add, mul_add,
    ← mul_assoc (4 : ℝ≥0∞) (ENNReal.ofReal (1 / 4)), show (4 : ℝ≥0∞) * .ofReal (1 / 4) = 1 by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]; norm_num, one_mul] at key
  have all := h3.trans (key.trans (add_le_add_left (add_le_add_left (add_le_add_left h1 _) _) _))
  refine (ENNReal.add_le_add_iff_right (a := 2 * M ψ) (ENNReal.mul_ne_top (by simp) (M_ne_top ψ))).1
    (le_trans (le_of_eq (by ring)) (all.trans (le_of_eq (by ring))))
end LowerBounds.Aggregate.Quantum
