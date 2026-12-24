import Quantum.Textbook.Proof.Basic
import Quantum.Proof.HideCoreMass
import Quantum.Proof.ReprogramCoreBase
/-! # One-way to hiding at two fixed functions

One induction on the tree gives both forms of the bound. It carries a linear inequality between two vectors, one in each
world, from the leaves to the root. A layer moves the vectors apart by twice the part that queries the set. -/
noncomputable section
namespace Quantum.Textbook
open Classical Common Matrix Reset
open scoped ENNReal
variable {X α β : Type} {V : X → Type} {S : Regs}

/-- The value of a routine under the function g. -/
def val [Zero β] (g : (x : X) → V x) : Prog X V β → β
  | .ret b => b
  | .draw .. => 0
  | .ask x k => val g (k (g x))
theorem law_val [Zero β] (g : (x : X) → V x) {o j} {f : Prog X V β} (h : Law.Plain o f j) :
    lawWith (fun x (_ : Unit) => .pure (g x, ())) f () = .pure (val g f, ()) := by
  induction f generalizing j with
  | ret b => rfl
  | draw p k _ => exact h.elim
  | ask x k ih => rw [lawWith, PMF.pure_bind]; exact ih _ (h.2.2 _)
/-- The squared norm in the extended reals. -/
def M (ψ : S.Basis → ℂ) : ℝ≥0∞ := .ofReal (mass ψ)
theorem M_op {m} {op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ} (h : ∑ i, (op i)ᴴ * op i = 1) (ψ) :
    ∑ i, M (op i *ᵥ ψ) = M ψ := by
  unfold M; rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => mass_nonneg _, sum_mass_op h]
theorem M_shift (l v) (ψ : S.Basis → ℂ) : M (shift l v ψ) = M ψ := by unfold M; rw [mass_shift]
/-- Born's rule as a sum over leaves. -/
def frm (g : (x : X) → V x) (φ : α → ℝ≥0∞) : Tree S X V α → (S.Basis → ℂ) → ℝ≥0∞
  | .ret a, ψ => φ a * M ψ
  | .draw p k, ψ => ∑' b, p b * frm g φ (k b) ψ
  | .ask x k, ψ => frm g φ (k (g x)) ψ
  | .act _ op k, ψ => ∑ o, frm g φ (k o) (op o *ᵥ ψ)
  | .layer l f k, ψ => frm g φ k (shift l (fun x => val g (f x)) ψ)
/-- The counts of Queries on a tree. -/
abbrev Fits (t : Tree S X V α) (q d h : ℕ) : Prop := t.Caps (fun _ => true) (Law.Plain (fun _ => true) · 1) q d h
theorem frm_eq (g : (x : X) → V x) (φ : α → ℝ≥0∞) {t : Tree S X V α} {q d h} (c : Fits t q d h) (ψ) :
    avg (fixed g (t.shadow ψ)) φ * M ψ = frm g φ t ψ := by
  induction t generalizing q d h ψ with
  | ret a => exact congrArg (· * M ψ) (avg_pure _ _)
  | draw p k ih =>
    rw [Tree.shadow, fixed, avg_bind, ← ENNReal.tsum_mul_right, frm]
    simp only [mul_assoc]
    exact le_antisymm (wsum_le fun b hb => (ih b (c b hb) ψ).le) (wsum_le fun b hb => (ih b (c b hb) ψ).ge)
  | ask x k ih => exact ih _ (c.2 _) ψ
  | act m op k ih =>
    rw [Tree.shadow, fixed, avg_bind, ← ENNReal.tsum_mul_right, tsum_fintype, frm]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← ih o (c.2 o), mul_right_comm, mul_comm]
    exact congrArg _ (born_mul_mass c.1 ψ o)
  | layer l f k ih =>
    rw [fixed_eq_lawWith, lawWith_layer fun x => law_val g (c.1 x), ← fixed_eq_lawWith, frm, ← ih c.2.2.2, M_shift]
theorem frm_le (g : (x : X) → V x) {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) {t : Tree S X V α} {q d h} (c : Fits t q d h) (ψ) :
    frm g φ t ψ ≤ M ψ := by rw [← frm_eq g φ c]; exact mul_le_of_le_one_left' (avg_le_one _ hφ)

/-- The routine queries a point of B. -/
def Hit (B : Set X) (f : Prog X V β) : Prop := ∃ x ∈ B, ∃ k, f = .ask x k
/-- The squared norm on the basis states that meet P. -/
def part (P : S.Basis → Prop) (ψ : S.Basis → ℂ) : ℝ≥0∞ := ∑ z, ind P z * .ofReal (‖ψ z‖ ^ 2)
theorem part_eq (P : S.Basis → Prop) (ψ : S.Basis → ℂ) : part P ψ = .ofReal (∑ z, if P z then ‖ψ z‖ ^ 2 else 0) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun z _ => by split_ifs <;> positivity]
  exact Finset.sum_congr rfl fun z _ => by unfold ind; split_ifs <;> simp
/-- The weight of layers that query B, and of classical queries in B. -/
def hits (g : (x : X) → V x) (B : Set X) : Tree S X V α → (S.Basis → ℂ) → ℝ≥0∞
  | .ret _, _ => 0
  | .draw p k, ψ => ∑' b, p b * hits g B (k b) ψ
  | .ask x k, ψ => hits g B (k (g x)) ψ
  | .act _ op k, ψ => ∑ o, hits g B (k o) (op o *ᵥ ψ)
  | .layer l f k, ψ => part (fun z => ∃ u ∈ l, Hit B (f (z.1 u))) ψ + hits g B k (shift l (fun x => val g (f x)) ψ)
def lost (g : (x : X) → V x) (B : Set X) : Tree S X V α → (S.Basis → ℂ) → ℝ≥0∞
  | .ret _, _ => 0
  | .draw p k, ψ => ∑' b, p b * lost g B (k b) ψ
  | .ask x k, ψ => ind (· ∈ B) x * M ψ + lost g B (k (g x)) ψ
  | .act _ op k, ψ => ∑ o, lost g B (k o) (op o *ᵥ ψ)
  | .layer l f k, ψ => lost g B k (shift l (fun x => val g (f x)) ψ)
theorem val_eq [Zero β] {g g' : (x : X) → V x} {B : Set X} (e : ∀ x, x ∉ B → g x = g' x) {f : Prog X V β}
    (h : Law.Plain (fun _ => true) f 1) (n : ¬ Hit B f) : val g f = val g' f := by
  cases f with
  | ret b => rfl
  | draw p k => rfl
  | ask x k =>
    have := h.2.2 (g' x)
    rw [val, val, e x fun hx => n ⟨x, hx, k, rfl⟩]
    cases hk : k (g' x) with
    | ret b => rfl
    | draw p k => rfl
    | ask y k' => rw [hk] at this; exact absurd this.2.1 (by simp)

/-- The inequality at a leaf of weight at most 1. -/
def Leaf (S : Regs) (K L a b a' b' : ℝ≥0∞) : Prop := 1 ≤ K ∧ ∀ φ ≤ 1, ∀ u w : S.Basis → ℂ,
  φ * M u + (a * M u + b * M w) ≤ K * (φ * M w) + (a' * M u + b' * M w) + L * M (u - w)
theorem layer_step (l : Finset (Fin S.K)) (v v' v₁ : S.X → S.V) (u w ψ : S.Basis → ℂ) (P : (Fin S.K → S.X) → Prop)
    (hP : ∀ z : S.Basis, ¬ P z.1 → ∀ i ∈ l, v (z.1 i) = v' (z.1 i)) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (e : shift l v u - shift l v' w = shift l v₁ (u - w) + (shift l v ψ - shift l v' ψ)) :
    ENNReal.ofReal (D / (c + 1) * mass (shift l v u - shift l v' w)) ≤
      .ofReal (D / c * mass (u - w)) + .ofReal (4 * D) * part (fun z => P z.1) ψ := by
  have h4 := Hiding.mass_shift_diff l v v' ψ P hP
  set W : ℝ := ∑ z : S.Basis, if P z.1 then ‖ψ z‖ ^ 2 else 0
  have W0 : 0 ≤ W := Finset.sum_nonneg fun z _ => by split_ifs <;> positivity
  have hM := mass_add_le (shift l v₁ (u - w)) (shift l v ψ - shift l v' ψ) (t := 1 / c) (by positivity)
  rw [← e, mass_shift] at hM
  have := mass_nonneg (u - w)
  rw [part_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hM.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left h4 (by positivity)) _)) (by positivity)).trans (le_of_eq ?_))
  field_simp; ring
theorem core {K L a b a' b' : ℝ≥0∞} (leaf : Leaf S K L a b a' b') (F : Bool → (x : X) → V x) {B : Set X}
    (e : ∀ x, x ∉ B → F true x = F false x) {φ : α → ℝ≥0∞} (hφ : ∀ y, φ y ≤ 1) (s : Bool) (t : Tree S X V α) :
    ∀ {q d n : ℕ} (u w : S.Basis → ℂ) (c : ℝ), 0 < c → Fits t q d n →
    frm (F s) φ t u + (a * M u + b * M w) ≤ K * (frm (F !s) φ t w + lost (F false) B t (cond s w u)) +
      (a' * M u + b' * M w) + L * (.ofReal ((c + d) / c * mass (u - w)) + .ofReal (4 * (c + d)) * hits (F false) B t (cond s w u)) := by
  have far (u w : S.Basis → ℂ) (c : ℝ) (hc : 0 < c) (d : ℕ) (y) : L * M (u - w) ≤ L * (.ofReal ((c + d) / c * mass (u - w)) + y) :=
    mul_le_mul_right (le_add_right (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (mass_nonneg _)
      ((le_div_iff₀ hc).2 (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))))) _
  induction t with
  | ret y => exact fun u w c hc _ => (leaf.2 _ (hφ y) u w).trans (add_le_add (by simp [frm, lost]) (far u w c hc _ _))
  | draw p k ih =>
    intro q d n u w c hc h
    simp only [frm, lost, hits]
    rw [← psum_const p (a * M u + b * M w), ← psum_const p (a' * M u + b' * M w),
      ← psum_const p (ENNReal.ofReal ((c + d) / c * mass (u - w)))]
    simp only [← wsum_add, ← wsum_mul]
    exact wsum_le fun y hy => ih y u w c hc (h y hy)
  | ask x k ih =>
    intro q d n u w c hc h
    simp only [frm, lost, hits]
    by_cases hx : x ∈ B
    · have top := frm_le (F s) hφ (h.2 (F s x)) u
      simp only [ind, hx, if_true, one_mul]
      cases s
      · have := leaf.2 0 zero_le u w
        simp only [zero_mul, mul_zero, zero_add] at this
        rw [add_assoc]
        exact add_le_add (top.trans ((le_add_left le_self_add).trans (le_mul_of_one_le_left' leaf.1)))
          (this.trans (add_le_add_right (far u w c hc _ _) _))
      · have := leaf.2 1 le_rfl u w
        simp only [one_mul] at this
        exact (add_le_add_left top _).trans (this.trans (add_le_add (add_le_add_left
          (mul_le_mul_right (le_add_left le_self_add) _) _) (far u w c hc _ _)))
    · have e1 : F s x = F false x := by cases s <;> simp [e x hx]
      have e2 : F (!s) x = F false x := by cases s <;> simp [e x hx]
      simp only [ind, hx, if_false, zero_mul, zero_add, e1, e2]
      exact ih _ u w c hc (h.2 _)
  | act m op k ih =>
    intro q d n u w c hc h
    have hd : ENNReal.ofReal ((c + d) / c * mass (u - w)) = ∑ i, .ofReal ((c + d) / c * mass (op i *ᵥ u - op i *ᵥ w)) := by
      simp only [← mulVec_sub]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (by positivity) (mass_nonneg _), ← Finset.mul_sum,
        sum_mass_op h.1]
    have hs (i) : op i *ᵥ cond s w u = cond s (op i *ᵥ w) (op i *ᵥ u) := by cases s <;> rfl
    simp only [frm, lost, hits, hs]
    rw [hd, ← M_op h.1 u, ← M_op h.1 w]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ih i _ _ c hc (h.2 i)
  | layer l f k ih =>
    intro q d n u w c hc h
    have key := ih (shift l (fun x => val (F s) (f x)) u) (shift l (fun x => val (F !s) (f x)) w) (c + 1) (by linarith) h.2.2.2
    have hs : cond s (shift l (fun x => val (F !s) (f x)) w) (shift l (fun x => val (F s) (f x)) u) =
        shift l (fun x => val (F false) (f x)) (cond s w u) := by cases s <;> rfl
    have hd : c + 1 + ((d - 1 : ℕ) : ℝ) = c + d := by rw [Nat.cast_sub h.2.2.1]; push_cast; ring
    rw [hs, hd, M_shift, M_shift] at key
    refine key.trans (add_le_add_right (mul_le_mul_right ?_ _) _)
    rw [hits, mul_add (ENNReal.ofReal (4 * (c + d))), ← add_assoc]
    refine add_le_add_left (layer_step l _ _ (fun x => val (F true) (f x)) u w _ (fun y => ∃ i ∈ l, Hit B (f (y i)))
      (fun z hz i hi => ?_) hc (by positivity) ?_) _
    · have := val_eq e (h.1 (z.1 i)) fun r => hz ⟨i, hi, r⟩
      cases s <;> simp [this]
    · cases s <;> simp only [cond, Bool.not_true, Bool.not_false, shift_sub] <;> abel

theorem leaf_root {t : ℝ} (ht : 0 < t) : Leaf S (.ofReal (1 + t)) (.ofReal (1 + 1 / t)) 0 0 0 0 := by
  refine ⟨ENNReal.one_le_ofReal.2 (by linarith), fun φ hφ u w => ?_⟩
  have : M u ≤ .ofReal (1 + t) * M w + .ofReal (1 + 1 / t) * M (u - w) := by
    have := mass_add_le w (u - w) ht
    have a := mass_nonneg w; have b := mass_nonneg (u - w)
    unfold M
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by rwa [add_sub_cancel] at this)
  simp only [zero_mul, add_zero]
  refine (mul_le_mul_right this φ).trans ?_
  rw [mul_add, mul_left_comm]
  exact add_le_add_right (mul_le_of_le_one_left' hφ) _
theorem leaf_add {t : ℝ} (ht : 0 < t) :
    Leaf S 1 (.ofReal (1 / (4 * t))) 0 (.ofReal (1 / 2)) (.ofReal (1 / 2 + t / 2)) (.ofReal (t / 2)) := by
  refine ⟨le_rfl, fun φ hφ u w => ?_⟩
  lift φ to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top hφ
  have h1 : (φ : ℝ) ≤ 1 := by exact_mod_cast hφ
  have h0 : (0 : ℝ) ≤ φ := φ.2
  have a := mass_nonneg w; have b := mass_nonneg (u - w); have c := mass_nonneg u
  have s1 := mass_signed u w ht
  have s2 := mass_signed w u ht
  rw [mass_sub_comm w] at s2
  have e : 1 / (4 * t) * mass (u - w) = 1 / (2 * t) * mass (u - w) / 2 := by field_simp; ring
  unfold M
  rw [zero_mul, zero_add, one_mul, ← ENNReal.ofReal_coe_nnreal]
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [e]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 s1), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 s2)]
end Quantum.Textbook
