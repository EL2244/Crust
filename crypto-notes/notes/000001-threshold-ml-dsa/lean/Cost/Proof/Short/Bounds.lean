import Cost.Proof.Short.Centre
import Cost.Proof.Short.HintsNear
import ShortLived.Proof.Ledger
/-! # Bounds on the values that the samplers give -/
noncomputable section
namespace Cost.Short
open Classical Common Common.Negacyclic Common.Gauss ShortLived Finset
open Cost.Ladder (tabled thresholds lookUp bitsLaw)
variable {n m : ℕ}

theorem tab_support {ν : PMF ℤ} {B : ℕ} {x : ℤ} (hx : x ∈ (tab ν B).support) : |x| ≤ B := by
  simp only [tab, tabled, PMF.support_map, Set.mem_image] at hx
  obtain ⟨u, -, rfl⟩ := hx
  have hl : (thresholds ν B 256).length = 2 * B := by simp [thresholds]
  have := List.countP_le_length (p := fun y => decide (y ≤ u)) (l := thresholds ν B 256)
  rw [hl] at this
  simp only [lookUp, abs_le]; constructor <;> omega
theorem each_support {α : Type} {p : Fin n → PMF α} {x : Fin n → α} (hx : x ∈ (each n p).support) (i : Fin n) :
    x i ∈ (p i).support := by
  rw [PMF.mem_support_iff, each_apply] at hx
  exact (PMF.mem_support_iff _ _).2 fun h => hx (prod_eq_zero (mem_univ i) h)
/-- The sum of the absolute values of the coefficients. -/
def l1 (c : Fin 256 → ℤ) : ℤ := ∑ k, |c k|
theorem l1_conj (c : Fin 256 → ℤ) : l1 (conj c) = l1 c := by
  unfold l1; rw [← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.neg_apply, conj, neg_eq_zero, neg_neg]
  split_ifs with h
  · subst h; rfl
  · exact abs_neg _
theorem sum_shift_abs (a : Fin 256 → ℤ) (k : Fin 256) : ∑ e, |a (k - e)| = l1 a := by
  unfold l1; exact Equiv.sum_comp (Equiv.subLeft k) fun e => |a e|
theorem mul_abs_le (a b : Fin 256 → ℤ) {M : ℤ} (hb : ∀ e, |b e| ≤ M) (k : Fin 256) : |mul a b k| ≤ l1 a * M := by
  unfold mul
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ e, |(if e ≤ k then a (k - e) else -a (k - e)) * b e| ≤ ∑ e, |a (k - e)| * M := sum_le_sum fun e _ => by
        rw [abs_mul]
        have : |(if e ≤ k then a (k - e) else -a (k - e))| = |a (k - e)| := by split_ifs <;> simp
        rw [this]; exact mul_le_mul_of_nonneg_left (hb e) (abs_nonneg _)
    _ = l1 a * M := by rw [← sum_mul, sum_shift_abs]
theorem sum_mul_abs (a b : Fin 256 → ℤ) : ∑ k, |mul a b k| ≤ l1 a * l1 b := by
  calc ∑ k, |mul a b k| ≤ ∑ k, ∑ e, |a (k - e)| * |b e| := sum_le_sum fun k _ => by
        unfold mul; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
        rw [abs_mul]; split_ifs <;> simp
    _ = ∑ e, |b e| * ∑ k, |a (k - e)| := by rw [sum_comm]; exact sum_congr rfl fun e _ => by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ = l1 a * l1 b := by
        have : ∀ e : Fin 256, ∑ k, |a (k - e)| = l1 a := fun e => by unfold l1; exact Equiv.sum_comp (Equiv.subRight e) fun k => |a k|
        simp only [this]; rw [← sum_mul, mul_comm]; rfl
theorem l1_le {c : Fin 256 → ℤ} (h : Light c) : l1 c ≤ 49 := h
theorem scale_abs_le (c : Fin 256 → ℤ) (hc : Light c) {v : Vec m ℤ} {M : ℤ} (hv : ∀ i, |v i| ≤ M) (i : Fin (m * 256)) :
    |scale c v i| ≤ 49 * M := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hv ⟨0, by have := i.isLt; omega⟩)
  have e : scale c v i = mul c (elt v i.divNat) i.modNat := by
    rw [← elt_scale_int]; simp only [elt]
    congr 1; exact (finProdFinEquiv.apply_symm_apply i).symm
  rw [e]
  exact (mul_abs_le c _ (fun e => hv _) _).trans (mul_le_mul_of_nonneg_right (l1_le hc) M0)
theorem wide_support {y : ℝ} {x : ℤ} (hx : x ∈ (wide y).support) : |x| ≤ 298512 := by
  simp only [wide] at hx
  change x ∈ ((tab (gauss 200) 3600).bind fun a => (tab (gauss (√(y ^ 2 - 200 ^ 2) / 64)) 4608).bind fun b => PMF.pure (a + 64 * b)).support at hx
  simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  have := tab_support ha; have := tab_support hb
  rw [abs_le] at *; constructor <;> push_cast at * <;> omega
theorem indep₂_support {p1 : Fin (5 * 256) → PMF ℤ} {p2 : Fin (6 * 256) → PMF ℤ} {x : Pair} (hx : x ∈ (indep₂ p1 p2).support) :
    (∀ i, x.1 i ∈ (p1 i).support) ∧ ∀ i, x.2 i ∈ (p2 i).support := by
  rw [PMF.mem_support_iff, indep₂_apply] at hx
  exact ⟨fun i => (PMF.mem_support_iff _ _).2 fun h => hx (by rw [prod_eq_zero (mem_univ i) h, zero_mul]),
    fun i => (PMF.mem_support_iff _ _).2 fun h => hx (by rw [prod_eq_zero (mem_univ i) h, mul_zero])⟩
/-- **The hints are short.** -/
theorem hint_bound (W : Widths) (cs : Fin n → Fin 256 → ℤ) (hc : ∀ i, Light (cs i)) {h : Fin n → Pair}
    (hh : h ∈ (hintLaw W cs).support) (k : Fin n) : (∀ i, |(h k).1 i| ≤ 2 ^ 19) ∧ ∀ i, |(h k).2 i| ≤ 2 ^ 19 := by
  rw [hintLaw_eq] at hh
  simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hh
  obtain ⟨s, hs, ys, hys, rfl⟩ := hh
  obtain ⟨s1, s2⟩ := indep₂_support hs
  obtain ⟨y1, y2⟩ := indep₂_support (each_support hys k)
  have b1 : ∀ i, |s.1 i| ≤ 2304 := fun i => by simpa using tab_support (s1 i)
  have b2 : ∀ i, |s.2 i| ≤ 2304 := fun i => by simpa using tab_support (s2 i)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := scale_abs_le _ (hc k) b1 i; have := wide_support (y1 i)
    calc _ ≤ |scale (cs k) s.1 i| + |(ys k).1 i| := abs_add_le _ _
      _ ≤ _ := by norm_num at *; linarith
  · have := scale_abs_le _ (hc k) b2 i; have := wide_support (y2 i)
    calc _ ≤ |scale (cs k) s.2 i| + |(ys k).2 i| := abs_add_le _ _
      _ ≤ _ := by norm_num at *; linarith
theorem back_bound (cs : Fin n → Fin 256 → ℤ) (hc : ∀ i, Light (cs i)) (hn : n ≤ 2 ^ 13) (hb : Fin n → Vec m ℤ)
    (hhb : ∀ k i, |hb k i| ≤ 2 ^ 19) (p : Fin m) : ∑ k, |((elt (back cs hb) p k : ℤ) : ℝ)| ≤ 2 ^ 46 := by
  have e : ∀ k, elt (back cs hb) p k = ∑ i, mul (conj (cs i)) (elt (hb i) p) k := fun k => by
    simp only [back, elt, Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [← elt_scale_int]; rfl
  have one : ∀ k, |elt (back cs hb) p k| ≤ n * (49 * 2 ^ 19) := fun k => by
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |mul (conj (cs i)) (elt (hb i) p) k| ≤ ∑ _i : Fin n, (49 * 2 ^ 19 : ℤ) := sum_le_sum fun i _ => by
          refine (mul_abs_le _ _ (fun e => hhb i _) k).trans ?_
          rw [l1_conj]; exact mul_le_mul_of_nonneg_right (l1_le (hc i)) (by norm_num)
      _ = _ := by simp
  have : ∑ k, |((elt (back cs hb) p k : ℤ) : ℝ)| ≤ ∑ _k : Fin 256, ((n : ℝ) * (49 * 2 ^ 19)) :=
    sum_le_sum fun k _ => by rw [← Int.cast_abs]; exact_mod_cast one k
  refine this.trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) ≤ 2 ^ 13 := by exact_mod_cast hn
  calc (256 : ℝ) * ((n : ℝ) * (49 * 2 ^ 19)) ≤ 256 * (2 ^ 13 * (49 * 2 ^ 19)) := by gcongr
    _ ≤ _ := by norm_num
theorem gram_bound (cs : Fin n → Fin 256 → ℤ) (hc : ∀ i, Light (cs i)) (hn : n ≤ 2 ^ 13) :
    ∑ k, |((gram cs k : ℤ) : ℝ)| ≤ 2 ^ 34 := by
  have : ∑ k, |gram cs k| ≤ n * 49 ^ 2 := by
    calc ∑ k, |gram cs k| ≤ ∑ k, ∑ i, |mul (conj (cs i)) (cs i) k| := sum_le_sum fun k _ => by
          simp only [gram, Finset.sum_apply]; exact abs_sum_le_sum_abs _ _
      _ = ∑ i, ∑ k, |mul (conj (cs i)) (cs i) k| := sum_comm
      _ ≤ ∑ _i : Fin n, (49 * 49 : ℤ) := sum_le_sum fun i _ => (sum_mul_abs _ _).trans (by
          rw [l1_conj]; exact mul_le_mul (l1_le (hc i)) (l1_le (hc i)) (by unfold l1; positivity) (by norm_num))
      _ = _ := by simp
  have h' : ∑ k, |((gram cs k : ℤ) : ℝ)| ≤ (n : ℝ) * 49 ^ 2 := by
    simp only [← Int.cast_abs]; exact_mod_cast this
  refine h'.trans ?_
  have : (n : ℝ) ≤ 2 ^ 13 := by exact_mod_cast hn
  calc (n : ℝ) * 49 ^ 2 ≤ 2 ^ 13 * 49 ^ 2 := by gcongr
    _ ≤ _ := by norm_num
end Cost.Short
