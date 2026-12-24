import Common.Tools.Mean
import Common.Smoothing.Proof.Compute
/-! # Means of sums of independent integers, from bounds on the masses of a window -/
namespace Ogive.Ints
open Common
open Common.Smoothing (force force_eq)
open scoped ENNReal NNReal

/-! ## Programs on lists -/
/-- s plus the sum of l_j g(i + j). -/
def dotN (g : ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, s => s
  | x :: l, i, s => force (i + 1) fun j => force (s + x * g i) (dotN g l j)
/-- Evaluates a list before it is used. -/
def forceL {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | x :: l, k => force x fun x => forceL l fun l => k (x :: l)
theorem forceL_eq {α : Type} : ∀ (l : List ℕ) (k : List ℕ → α), forceL l k = k l
  | [], _ => rfl
  | _ :: l, _ => by rw [forceL, force_eq, forceL_eq l]
/-- x times the first list, plus the second. -/
def addL (x : ℕ) : List ℕ → List ℕ → List ℕ
  | [], c => c
  | y :: m, [] => x * y :: addL x m []
  | y :: m, z :: c => (x * y + z) :: addL x m c
/-- The convolution of two lists. -/
def convL (m : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: l => forceL (addL x m (0 :: convL m l)) id

noncomputable section
/-- The sum of l_j f(j). -/
def dot : List ℕ → (ℕ → ℝ≥0∞) → ℝ≥0∞
  | [], _ => 0
  | x :: l, f => x * f 0 + dot l fun j => f (j + 1)
theorem dot_mono : ∀ (l : List ℕ) {f g : ℕ → ℝ≥0∞}, (∀ j, f j ≤ g j) → dot l f ≤ dot l g
  | [], _, _, _ => le_rfl
  | _ :: l, _, _, h => add_le_add (mul_le_mul_right (h 0) _) (dot_mono l fun j => h (j + 1))
theorem dot_add : ∀ (l : List ℕ) (f g : ℕ → ℝ≥0∞), dot l (fun j => f j + g j) = dot l f + dot l g
  | [], _, _ => by simp [dot]
  | _ :: l, _, _ => by simp only [dot, dot_add l]; ring
theorem dot_mul (c : ℝ≥0∞) : ∀ (l : List ℕ) (f : ℕ → ℝ≥0∞), dot l (fun j => c * f j) = c * dot l f
  | [], _ => by simp [dot]
  | _ :: l, _ => by simp only [dot, dot_mul c l]; ring
theorem dotN_eq (g : ℕ → ℕ) : ∀ (l : List ℕ) (i s : ℕ), (dotN g l i s : ℝ≥0∞) = s + dot l fun j => g (i + j)
  | [], _, _ => by simp [dot, dotN]
  | x :: l, i, s => by
    simp only [dotN, force_eq, dot, dotN_eq g l, Nat.add_assoc, Nat.add_comm 1]; push_cast; simp only [add_zero, add_assoc]
theorem dot_addL (x : ℕ) : ∀ (m c : List ℕ) (f : ℕ → ℝ≥0∞), dot (addL x m c) f = x * dot m f + dot c f
  | [], _, _ => by simp [dot, addL]
  | _ :: m, [], _ => by simp only [dot, addL, dot_addL x m]; push_cast; ring
  | _ :: m, _ :: _, _ => by simp only [dot, addL, dot_addL x m]; push_cast; ring
theorem dot_convL (m : List ℕ) : ∀ (l : List ℕ) (f : ℕ → ℝ≥0∞), dot (convL m l) f = dot l fun i => dot m fun j => f (i + j)
  | [], _ => rfl
  | x :: l, f => by
    simp only [convL, forceL_eq, id, dot_addL, dot, dot_convL m l, Nat.cast_zero, zero_mul, zero_add, Nat.add_right_comm _ 1]

/-! ## Bounds on means -/
/-- The growth that a function may have. -/
def grow (r : ℝ) (n : ℤ) : ℝ≥0∞ := .ofReal (1 + r ^ n)
theorem grow_add {r : ℝ} (h : 0 < r) (i j : ℤ) : grow r (i + j) ≤ grow r i * grow r j := by
  have := zpow_pos h i; have := zpow_pos h j
  rw [grow, grow, grow, ← ENNReal.ofReal_mul (by positivity), zpow_add₀ h.ne']
  exact ENNReal.ofReal_le_ofReal (by nlinarith)
/-- The list l, in the unit η and from the place k on, bounds means under P from above, up to δ. -/
structure Above (r : ℝ) (P : PMF ℤ) (l : List ℕ) (k : ℤ) (η s δ : ℝ≥0∞) : Prop where
  size : η * dot l (fun j => grow r (k + j)) ≤ s
  le : ∀ F C, (∀ n, F n ≤ C * grow r n) → mean P F ≤ η * dot l (fun j => F (k + j)) + δ * C
def Below (P : PMF ℤ) (l : List ℕ) (k : ℤ) (η : ℝ≥0∞) : Prop := ∀ F, η * dot l (fun j => F (k + j)) ≤ mean P F
/-- S is the law of the sum of independent values of the laws P and Q. -/
def Sum (P Q S : PMF ℤ) : Prop := ∀ F, mean S F = mean P fun i => mean Q fun j => F (i + j)
variable {r : ℝ} {P Q S : PMF ℤ} {l m : List ℕ} {k k' : ℤ} {η η' s s' δ δ' : ℝ≥0∞}
theorem dot_two (F : ℤ → ℝ≥0∞) : η * η' * dot (convL m l) (fun j => F (k + k' + j)) =
    η * dot l fun i => η' * dot m fun j => F (k + i + (k' + j)) := by
  rw [dot_mul, dot_convL, mul_assoc]; congr 3; funext i; congr 1; funext j; congr 1; push_cast; ring
theorem Below.conv (a : Below P l k η) (b : Below Q m k' η') (h : Sum P Q S) : Below S (convL m l) (k + k') (η * η') := fun F => by
  rw [dot_two, h]
  exact (mul_le_mul_right (dot_mono _ fun i => b fun j => F (k + i + j)) _).trans (a fun i => mean Q fun j => F (i + j))
theorem Above.conv (hr : 0 < r) (a : Above r P l k η s δ) (b : Above r Q m k' η' s' δ') (h : Sum P Q S) :
    Above r S (convL m l) (k + k') (η * η') (s * s') (δ' * s + δ * (s' + δ')) := by
  have part (C : ℝ≥0∞) (F : ℤ → ℝ≥0∞) (hF : ∀ n, F n ≤ C * grow r n) (i : ℤ) : η' * dot m (fun j => F (i + (k' + j))) ≤ C * s' * grow r i :=
    calc _ ≤ η' * dot m fun j => C * grow r i * grow r (k' + j) :=
          mul_le_mul_right (dot_mono _ fun j => (hF _).trans (by rw [mul_assoc]; exact mul_le_mul_right (grow_add hr _ _) _)) _
      _ = C * grow r i * (η' * dot m fun j => grow r (k' + j)) := by rw [dot_mul]; ring
      _ ≤ C * grow r i * s' := mul_le_mul_right b.size _
      _ = _ := by ring
  constructor
  · rw [dot_two (grow r)]
    calc _ ≤ η * dot l fun i => 1 * s' * grow r (k + i) := mul_le_mul_right (dot_mono _ fun i => part 1 _ (fun n => by simp) _) _
      _ = (η * dot l fun i => grow r (k + i)) * s' := by rw [dot_mul]; ring
      _ ≤ _ := mul_le_mul_left a.size _
  · intro F C hF
    have one (i : ℤ) : mean Q (fun j => F (i + j)) ≤ η' * dot m (fun j => F (i + (k' + j))) + δ' * C * grow r i := by
      rw [mul_assoc]
      exact b.le _ _ fun n => (hF _).trans (by rw [mul_assoc]; exact mul_le_mul_right (grow_add hr _ _) _)
    rw [h, dot_two]
    calc _ ≤ η * dot l (fun i => mean Q fun j => F (k + i + j)) + δ * (C * s' + δ' * C) :=
          a.le _ _ fun i => (one i).trans (by rw [add_mul]; exact add_le_add (part C F hF i) le_rfl)
      _ ≤ η * dot l (fun i => η' * dot m (fun j => F (k + i + (k' + j))) + δ' * C * grow r (k + i)) + δ * (C * s' + δ' * C) :=
          add_le_add (mul_le_mul_right (dot_mono _ fun i => one _) _) le_rfl
      _ = (η * dot l fun i => η' * dot m fun j => F (k + i + (k' + j))) + δ' * C * (η * dot l fun i => grow r (k + i)) + δ * (C * s' + δ' * C) := by
          rw [dot_add, dot_mul (δ' * C)]; ring
      _ ≤ (η * dot l fun i => η' * dot m fun j => F (k + i + (k' + j))) + δ' * C * s + δ * (C * s' + δ' * C) :=
          add_le_add (add_le_add le_rfl (mul_le_mul_right a.size _)) le_rfl
      _ = _ := by ring
theorem Above.mono (a : Above r P l k η s δ) (hs : s ≤ s') (hδ : δ ≤ δ') : Above r P l k η s' δ' :=
  ⟨a.size.trans hs, fun F C h => (a.le F C h).trans (add_le_add le_rfl (mul_le_mul_left hδ _))⟩

/-! ## One value -/
/-- The part of a mean from the place a on. -/
def tail (P : PMF ℤ) (F : ℤ → ℝ≥0∞) (a : ℤ) : ℝ≥0∞ := ∑' n, if a ≤ n then P n * F n else 0
theorem tail_succ (F : ℤ → ℝ≥0∞) (a : ℤ) : tail P F a = P a * F a + tail P F (a + 1) := by
  rw [tail, tail, ← tsum_ite_eq a fun _ => P a * F a, ← ENNReal.tsum_add]
  congr 1; funext n
  by_cases h : n = a
  · subst h; simp
  · by_cases h' : a ≤ n
    · rw [if_pos h', if_neg h, if_pos (by omega), zero_add]
    · rw [if_neg h', if_neg h, if_neg (by omega), zero_add]
theorem tail_le (F : ℤ → ℝ≥0∞) : ∀ (l : List ℕ) (a : ℤ), (∀ i (h : i < l.length), P (a + i) ≤ η * (l[i] : ℕ)) →
    tail P F a ≤ η * dot l (fun j => F (a + j)) + tail P F (a + l.length)
  | [], _, _ => by simp [dot]
  | x :: l, a, h => by
    have h0 : P a ≤ η * x := by have := h 0 (Nat.succ_pos _); rwa [Nat.cast_zero, Int.add_zero] at this
    have := tail_le F l (a + 1) fun i hi => by
      have := h (i + 1) (by simpa using hi); rwa [Nat.cast_succ, add_comm (i : ℤ), ← add_assoc] at this
    rw [tail_succ, dot, mul_add, add_assoc, ← mul_assoc]
    refine add_le_add (by simpa using mul_le_mul_left h0 _) (by simpa [add_assoc, add_comm (1 : ℤ)] using this)
theorem le_tail (F : ℤ → ℝ≥0∞) : ∀ (l : List ℕ) (a : ℤ), (∀ i (h : i < l.length), η * (l[i] : ℕ) ≤ P (a + i)) →
    η * dot l (fun j => F (a + j)) ≤ tail P F a
  | [], _, _ => by simp [dot]
  | x :: l, a, h => by
    have h0 : η * x ≤ P a := by have := h 0 (Nat.succ_pos _); rwa [Nat.cast_zero, Int.add_zero] at this
    have := le_tail F l (a + 1) fun i hi => by
      have := h (i + 1) (by simpa using hi); rwa [Nat.cast_succ, add_comm (i : ℤ), ← add_assoc] at this
    rw [tail_succ, dot, mul_add, ← mul_assoc]
    refine add_le_add (by simpa using mul_le_mul_left h0 _) (by simpa [add_assoc, add_comm (1 : ℤ)] using this)
theorem Below.one (h : ∀ i (h : i < l.length), η * (l[i] : ℕ) ≤ P (k + i)) : Below P l k η := fun F =>
  (le_tail F l k h).trans (ENNReal.tsum_le_tsum fun n => by split_ifs <;> simp)
theorem Above.one (h0 : 0 < r) (h1 : r ≤ 1) (hk : k ≤ 0) (hl : 0 ≤ k + l.length) (h : ∀ i (h : i < l.length), P (k + i) ≤ η * (l[i] : ℕ))
    (low : ∑' n, (if n < k then P n * .ofReal (r ^ n) else 0) ≤ δ) (high : ∑' n, (if k + l.length ≤ n then P n else 0) ≤ δ)
    (size : η * dot l (fun j => grow r (k + j)) ≤ s) : Above r P l k η s (4 * δ) := by
  refine ⟨size, fun F C hF => ?_⟩
  have split : mean P F = tail P F k + ∑' n, if n < k then P n * F n else 0 := by
    rw [mean, tail, ← ENNReal.tsum_add]; congr 1; funext n
    by_cases c : k ≤ n
    · rw [if_pos c, if_neg (by omega), add_zero]
    · rw [if_neg c, if_pos (by omega), zero_add]
  have a : (∑' n, if n < k then P n * F n else 0) ≤ 2 * C * δ := by
    refine le_trans ?_ (mul_le_mul_right low _)
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    split_ifs with c
    · have : grow r n ≤ 2 * .ofReal (r ^ n) := by
        rw [grow, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by linarith [one_le_zpow_of_nonpos₀ h0 h1 (show n ≤ 0 by omega)])
      calc _ ≤ P n * (C * (2 * .ofReal (r ^ n))) := mul_le_mul_right ((hF n).trans (mul_le_mul_right this _)) _
        _ = _ := by ring
    · simp
  have b : tail P F (k + l.length) ≤ 2 * C * δ := by
    refine le_trans ?_ (mul_le_mul_right high _)
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    split_ifs with c
    · have : grow r n ≤ 2 := by
        rw [grow, ← ENNReal.ofReal_ofNat]
        exact ENNReal.ofReal_le_ofReal (by linarith [zpow_le_one₀ h0 h1 (show 0 ≤ n by omega)])
      calc _ ≤ P n * (C * 2) := mul_le_mul_right ((hF n).trans (mul_le_mul_right this _)) _
        _ = _ := by ring
    · simp
  calc _ ≤ η * dot l (fun j => F (k + j)) + 2 * C * δ + 2 * C * δ := split ▸ add_le_add ((tail_le F l k h).trans (add_le_add le_rfl b)) a
    _ = _ := by ring
end
end Ogive.Ints
