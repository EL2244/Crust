import Graupel.Adaptive.Keygen.Proof.Back.RareForms
import Graupel.Adaptive.Keygen.Proof.Back.RareTable
import Graupel.Keygen.Whole.Proof.Laws.Chains
/-! # Means over sparse ternary values: signs, squares and bounds -/
noncomputable section
namespace Graupel.Keygen.Whole.BitRate.Tail
open Classical Finset Function Common
open Graupel.Adaptive.Keygen.Back.Forms
open Graupel.Proof.Noise.Tail (mean_sparse)
open scoped ENNReal
attribute [local irreducible] entries put

abbrev law : PMF Parts := partsOf sparseTernary
theorem small {v : Parts} (m : v ∈ law.support) (a : Index) : ((entries v a : ℝ) ^ 2) ^ 2 = (entries v a : ℝ) ^ 2 := by
  have u : entries v a ∈ sparseTernary.support := by unfold entries; exact Samplers.mem_each (Samplers.mem_each m _) _
  obtain ⟨i, -, e⟩ := (PMF.mem_support_map_iff ..).1 u
  rw [← e]; split_ifs <;> norm_num

/-! ## Signs -/
theorem sparse_neg (g : ℤ → ℝ≥0∞) : mean sparseTernary (fun z => g (-z)) = mean sparseTernary g := by
  rw [sparseTernary, mean_map, mean_map, ← mean_unif_congr (Equiv.swap (0 : Fin 32) 1)]
  refine congrArg _ (funext fun i => congrArg g ?_)
  revert i; decide
theorem flip_some (ε : Index → ℤ) (sign : ∀ a, ε a = 1 ∨ ε a = -1) (S : Finset Index) (g : (Index → ℤ) → ℝ≥0∞) :
    mean law (fun v => g (entries v)) = mean law fun v => g fun a => if a ∈ S then ε a * entries v a else entries v a := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [ih, redraw sparseTernary i, redraw sparseTernary i fun v => g fun a => if a ∈ insert i S then _ else _]
    have e (z : ℤ) (v : Parts) : (fun a => if a ∈ insert i S then ε a * entries (put i z v) a else entries (put i z v) a) =
        fun a => if a ∈ S then ε a * entries (put i (ε i * z) v) a else entries (put i (ε i * z) v) a := by
      funext a
      by_cases h : a = i
      · simp [h, hi, entries_put]
      · simp [h, entries_put]
    simp only [e]
    rcases sign i with h | h
    · simp only [h, one_mul]
    · simp only [h, neg_one_mul]
      exact (sparse_neg fun z => mean law fun v => g fun a => if a ∈ S then ε a * entries (put i z v) a else entries (put i z v) a).symm
def coin : PMF ℤ := (unif Bool).map fun b => if b then 1 else -1
def sgn (z : ℤ) : ℤ := if z = 1 then 1 else -1
theorem sgn_cases (z : ℤ) : sgn z = 1 ∨ sgn z = -1 := by unfold sgn; split_ifs <;> simp
/-- Fresh signs do not change the law. -/
theorem flip (g : (Index → ℤ) → ℝ≥0∞) : mean law (fun v => g (entries v)) =
    mean law fun v => mean (partsOf coin) fun u => g fun a => sgn (entries u a) * entries v a := by
  rw [mean_comm, ← mean_const (partsOf coin) (mean law fun v => g (entries v))]
  refine congrArg _ (funext fun u => ?_)
  simpa using flip_some (fun a => sgn (entries u a)) (fun a => sgn_cases _) univ g
theorem coin_moment (t u v : ℝ) (h : ∀ y, 0 ≤ t + u * y + v * y ^ 2) :
    mean coin (fun z => .ofReal (t + u * (sgn z : ℝ) + v * (sgn z : ℝ) ^ 2)) = .ofReal (t + v * 1) := by
  rw [coin, mean_map, mean, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, sgn]
  have half : ((2 : ℕ) : ℝ≥0∞)⁻¹ = .ofReal (1 / 2) := by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have a := h 1; have b := h (-1)
  rw [half, ← mul_add, ← ENNReal.ofReal_add (by simpa using a) (by simpa using b), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; simp; ring
theorem mean_signs (c : ℝ) {B : Index → Index → ℝ} {D} (hB : Sym2 B) (hD : Sym4 D) :
    mean (partsOf coin) (fun u => .ofReal (form univ c 0 B (fun _ _ _ => 0) D (fun a => (sgn (entries u a) : ℝ)) ^ 2)) =
      .ofReal (c ^ 2 + 2 * ∑ a, ∑ b, B a b ^ 2 + 24 * ∑ a, ∑ b, ∑ c, ∑ e, D a b c e ^ 2) := by
  rw [mean_form (φ := fun z => (sgn z : ℝ)) zero_le_one entries_put (redraw coin) coin_moment univ c 0 hB sym3_zero hD]
  simp [moment]

/-! ## Squares -/
/-- The square of an entry, less its mean. -/
def dev (v : Parts) (a : Index) : ℝ := (entries v a : ℝ) ^ 2 - 1 / 16
theorem mean_devs (c : ℝ) (a : Index → ℝ) {B : Index → Index → ℝ} (hB : Sym2 B) :
    mean law (fun v => .ofReal ((c + ∑ k, a k * dev v k + ∑ k, ∑ l, B k l * (dev v k * dev v l)) ^ 2)) =
      .ofReal (c ^ 2 + 15 / 256 * ∑ k, a k ^ 2 + 2 * (15 / 256) ^ 2 * ∑ k, ∑ l, B k l ^ 2) := by
  have := mean_form (φ := fun z => (z : ℝ) ^ 2 - 1 / 16) (s := 15 / 256) (by norm_num) entries_put (redraw sparseTernary)
    (fun t u v h => by rw [mean_sparse (f := fun z => t + u * ((z : ℝ) ^ 2 - 1 / 16) + v * ((z : ℝ) ^ 2 - 1 / 16) ^ 2) fun z => h _]
                       congr 1; push_cast; ring) univ c a hB sym3_zero sym4_zero
  simpa [form, moment, dev] using this
theorem pull (i : Index) (G : (Index → ℤ) → ℝ) (free : ∀ y z, G (update y i z) = G y) :
    mean law (fun v => .ofReal ((entries v i : ℝ) ^ 2 * G (entries v))) = .ofReal (1 / 16) * mean law fun v => .ofReal (G (entries v)) := by
  rw [redraw sparseTernary i]
  simp only [entries_put, update_self, free, ENNReal.ofReal_mul (sq_nonneg _), mean_mul, mean_mul_const]
  rw [mean_sparse (f := fun z => (z : ℝ) ^ 2) fun z => sq_nonneg _]
  norm_num

/-! ## Upper bounds on means -/
def Under (g : Parts → ℝ) (B : ℝ) : Prop := 0 ≤ B ∧ mean law (fun v => .ofReal (g v)) ≤ .ofReal B
theorem Under.mono {g g' : Parts → ℝ} {B B' : ℝ} (h : Under g' B') (l : ∀ v ∈ law.support, g v ≤ g' v) (b : B' ≤ B) : Under g B :=
  ⟨h.1.trans b, (mean_mono _ fun v m => ENNReal.ofReal_le_ofReal (l v m)).trans (h.2.trans (ENNReal.ofReal_le_ofReal b))⟩
theorem Under.add {g g' : Parts → ℝ} {B B' : ℝ} (h : Under g B) (h' : Under g' B') : Under (fun v => g v + g' v) (B + B') :=
  ⟨add_nonneg h.1 h'.1, (mean_mono _ fun _ _ => ENNReal.ofReal_add_le).trans (by
    rw [mean_add, ENNReal.ofReal_add h.1 h'.1]; exact add_le_add h.2 h'.2)⟩
theorem Under.times {g : Parts → ℝ} {B : ℝ} (h : Under g B) {c : ℝ} (c0 : 0 ≤ c) : Under (fun v => c * g v) (c * B) :=
  ⟨mul_nonneg c0 h.1, by simp only [ENNReal.ofReal_mul c0, mean_mul]; exact mul_le_mul_right h.2 _⟩
theorem Under.const {B : ℝ} (h : 0 ≤ B) : Under (fun _ => B) B := ⟨h, (mean_const ..).le⟩
theorem Under.sum {ι : Type} {g : ι → Parts → ℝ} {B : ι → ℝ} (s : Finset ι) (h : ∀ i, Under (g i) (B i)) :
    Under (fun v => ∑ i ∈ s, g i v) (∑ i ∈ s, B i) := by
  induction s using Finset.induction_on with
  | empty => exact Under.const le_rfl
  | insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih
theorem Under.pull {i : Index} {G : (Index → ℤ) → ℝ} {B : ℝ} (h : Under (fun v => G (entries v)) B) (free : ∀ y z, G (update y i z) = G y) :
    Under (fun v => (entries v i : ℝ) ^ 2 * G (entries v)) (1 / 16 * B) :=
  ⟨mul_nonneg (by norm_num) h.1, by rw [Tail.pull i G free, ENNReal.ofReal_mul (by norm_num)]; exact mul_le_mul_right h.2 _⟩
theorem under_line (c : ℝ) (a : Index → ℝ) : Under (fun v => (c + ∑ k, a k * dev v k) ^ 2) (c ^ 2 + 15 / 256 * ∑ k, a k ^ 2) :=
  ⟨by positivity, le_of_eq (by simpa using mean_devs c a sym2_zero)⟩
end Graupel.Keygen.Whole.BitRate.Tail
