import Quantum.Proof.WalkCallSums
/-! # First classical calls: one slice

A slice fixes the sector and the rest of the database. f gives the amplitudes after the call, m their mean, and xi the
held part before the call. -/
noncomputable section
open Classical Finset
open scoped ComplexConjugate
namespace Common.Walk
open Compressed
variable {V : Type} [Fintype V] [Nonempty V]

/-- The empty part has the squared norm M times that of the mean, and the two parts add up to the whole. -/
theorem slice_norms (f : V → ℂ) (al m : ℂ) (xi : V → ℂ) (hm : m = (∑ u, f u) / Fintype.card V)
    (hal : al = (∑ u, f u) / (√(Fintype.card V) : ℝ)) (hxi : ∀ u, xi u = f u - m) :
    ‖al‖ ^ 2 = Fintype.card V * ‖m‖ ^ 2 ∧ ∑ u, ‖f u‖ ^ 2 = ‖al‖ ^ 2 + ∑ u, ‖xi u‖ ^ 2 := by
  have hM : (0 : ℝ) < Fintype.card V := card_pos'
  have hM' : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have s1 : ∑ u, f u = Fintype.card V * m := by rw [hm]; field_simp
  have ea : ‖al‖ = √(Fintype.card V) * ‖m‖ := by
    rw [hal, s1, norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_div_right_comm, Real.div_sqrt]
  have ea2 : ‖al‖ ^ 2 = Fintype.card V * ‖m‖ ^ 2 := by rw [ea, mul_pow, Real.sq_sqrt hM.le]
  have ex : ∀ u, ‖f u‖ ^ 2 = ‖m‖ ^ 2 + 2 * (conj m * xi u).re + ‖xi u‖ ^ 2 := by
    intro u
    simp only [hxi, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have sx : ∑ u, xi u = 0 := by simp [hxi, s1]
  refine ⟨ea2, ?_⟩
  simp only [ex, sum_add_distrib, ← mul_sum, ← Complex.re_sum, sx, ea2]
  simp

/-- On a set of chance at most g, the amplitudes after the call have at most the root of the held weight plus sqrt g
times the empty part. -/
theorem slice_set (f : V → ℂ) (al m : ℂ) (xi : V → ℂ) (hal : ‖al‖ ^ 2 = Fintype.card V * ‖m‖ ^ 2)
    (hxi : ∀ u, xi u = f u - m) (L : Set V) (g : ℝ) (hL : (chance L : ℝ) ≤ g) :
    ∑ u, (if u ∈ L then ‖f u‖ ^ 2 else 0) ≤ (√(∑ u, if u ∈ L then ‖xi u‖ ^ 2 else 0) + √g * ‖al‖) ^ 2 := by
  have hM : (0 : ℝ) < Fintype.card V := card_pos'
  rw [chance_eq, div_le_iff₀ hM] at hL
  have hg : 0 ≤ g := by
    have : (0 : ℝ) ≤ ∑ u, if u ∈ L then 1 else 0 := sum_nonneg fun u _ => by split_ifs <;> norm_num
    nlinarith
  have k := sum_sq_add_le univ (fun u => if u ∈ L then ‖xi u‖ else 0) (fun u => if u ∈ L then ‖m‖ else 0)
  have e1 : ∑ u, (if u ∈ L then ‖xi u‖ else 0) ^ 2 = ∑ u, if u ∈ L then ‖xi u‖ ^ 2 else 0 :=
    sum_congr rfl fun u _ => by split_ifs <;> simp
  have e2 : √(∑ u, (if u ∈ L then ‖m‖ else 0) ^ 2) ≤ √g * ‖al‖ := by
    rw [← Real.sqrt_sq (norm_nonneg al), ← Real.sqrt_mul hg, hal]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ u, (if u ∈ L then ‖m‖ else 0) ^ 2 = (∑ u, if u ∈ L then (1 : ℝ) else 0) * ‖m‖ ^ 2 := by
          rw [sum_mul]; exact sum_congr rfl fun u _ => by split_ifs <;> simp
      _ ≤ g * Fintype.card V * ‖m‖ ^ 2 := by gcongr
      _ = g * (Fintype.card V * ‖m‖ ^ 2) := by ring
  rw [e1] at k
  refine le_trans (sum_le_sum fun u _ => ?_) (k.trans (by gcongr))
  split_ifs
  · have : ‖f u‖ ≤ ‖xi u‖ + ‖m‖ := by rw [hxi]; exact norm_le_norm_sub_add _ _
    gcongr
  · simp

/-- One slice of call_three. -/
theorem slice_three (f : V → ℂ) (pE : Prop) (pA pA' : V → Prop) (L1 L2 L3 : Set V) (g ε : ℝ) (hε : 0 ≤ ε)
    (hcase : (pE ∧ (∀ u, pA u) ∧ L2 = ∅ ∧ L3 = ∅) ∨ (Disjoint L1 L2 ∧ Disjoint L1 L3 ∧ Disjoint L2 L3 ∧
      (∀ u ∈ L1 ∪ L2 ∪ L3, pA u) ∧ (∀ u, pA' u → u ∈ L1 ∪ L2) ∧ (chance L1 : ℝ) ≤ g ∧ (chance L2 : ℝ) ≤ ε))
    (al : ℂ) (xi : V → ℂ) (hal : al = (∑ u, f u) / (√(Fintype.card V) : ℝ))
    (hxi : ∀ u, xi u = f u - (∑ u, f u) / Fintype.card V) :
    ∃ a t : ℝ, 0 ≤ a ∧ 0 ≤ t ∧
      ∑ u, (if pA' u then (1 : ℝ) else 0) * ‖f u‖ ^ 2 + ∑ u, (if u ∈ L3 then ‖xi u‖ ^ 2 else 0) ≤
        (√a + √g * ‖al‖) ^ 2 + t ∧
      a + t ≤ ((if pE then (1 : ℝ) else 0) * ‖al‖ ^ 2 + ∑ u, (if pA u then (1 : ℝ) else 0) * ‖xi u‖ ^ 2) +
        (ε * ‖al‖ ^ 2 + 2 * √ε * (‖al‖ * √(∑ u, if u ∈ L2 then ‖xi u‖ ^ 2 else 0))) := by
  obtain ⟨n1, n2⟩ := slice_norms f al _ xi rfl hal hxi
  have w0 : ∀ L : Set V, (0 : ℝ) ≤ ∑ u, if u ∈ L then ‖xi u‖ ^ 2 else 0 := fun L =>
    sum_nonneg fun u _ => by split_ifs <;> positivity
  rcases hcase with ⟨h1, h2, h3, h4⟩ | ⟨d12, d13, d23, hA, hA', c1, c2⟩
  · refine ⟨∑ u, ‖f u‖ ^ 2, 0, by positivity, le_rfl, ?_, ?_⟩
    · have k : ∑ u, (if pA' u then (1 : ℝ) else 0) * ‖f u‖ ^ 2 ≤ ∑ u, ‖f u‖ ^ 2 :=
        sum_le_sum fun u _ => by split_ifs <;> simp
      have s := Real.sq_sqrt (show 0 ≤ ∑ u, ‖f u‖ ^ 2 by positivity)
      have p1 : 0 ≤ √g * ‖al‖ := by positivity
      simp only [h4, Set.mem_empty_iff_false, if_false, sum_const_zero]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (∑ u, ‖f u‖ ^ 2)) p1, sq_nonneg (√g * ‖al‖)]
    · simp only [h1, h2, if_true, one_mul, add_zero, n2]
      exact le_add_of_nonneg_right (by positivity)
  · have k1 := slice_set f al _ xi n1 hxi L1 g c1
    have k2 := slice_set f al _ xi n1 hxi L2 ε c2
    have s2 := Real.sq_sqrt (w0 L2)
    have se := Real.sq_sqrt hε
    have split : ∑ u, (if pA' u then (1 : ℝ) else 0) * ‖f u‖ ^ 2 ≤
        ∑ u, (if u ∈ L1 then ‖f u‖ ^ 2 else 0) + ∑ u, (if u ∈ L2 then ‖f u‖ ^ 2 else 0) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun u _ => ?_
      by_cases h : pA' u
      · rcases hA' u h with a | a <;> simp only [h, a, if_true, one_mul] <;> split_ifs <;> simp
      · simp only [h, if_false, zero_mul]; split_ifs <;> positivity
    have held : ∑ u, (if u ∈ L1 then ‖xi u‖ ^ 2 else 0) + ∑ u, (if u ∈ L2 then ‖xi u‖ ^ 2 else 0) +
        ∑ u, (if u ∈ L3 then ‖xi u‖ ^ 2 else 0) ≤ ∑ u, (if pA u then (1 : ℝ) else 0) * ‖xi u‖ ^ 2 := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun u _ => ?_
      by_cases a1 : u ∈ L1
      · simp [a1, Set.disjoint_left.mp d12 a1, Set.disjoint_left.mp d13 a1, hA u (.inl (.inl a1))]
      by_cases a2 : u ∈ L2
      · simp [a1, a2, Set.disjoint_left.mp d23 a2, hA u (.inl (.inr a2))]
      by_cases a3 : u ∈ L3
      · simp [a1, a2, a3, hA u (.inr a3)]
      · simp only [a1, a2, a3, if_false, add_zero]; split_ifs <;> simp
    refine ⟨_, (√(∑ u, if u ∈ L2 then ‖xi u‖ ^ 2 else 0) + √ε * ‖al‖) ^ 2 + ∑ u, (if u ∈ L3 then ‖xi u‖ ^ 2 else 0),
      w0 L1, add_nonneg (sq_nonneg _) (w0 L3), by linarith, ?_⟩
    have e0 : 0 ≤ (if pE then (1 : ℝ) else 0) * ‖al‖ ^ 2 := by split_ifs <;> positivity
    have ex : (√(∑ u, if u ∈ L2 then ‖xi u‖ ^ 2 else 0) + √ε * ‖al‖) ^ 2 = (∑ u, if u ∈ L2 then ‖xi u‖ ^ 2 else 0) +
        (ε * ‖al‖ ^ 2 + 2 * √ε * (‖al‖ * √(∑ u, if u ∈ L2 then ‖xi u‖ ^ 2 else 0))) := by
      rw [add_sq, s2, mul_pow, se]; ring
    rw [ex]
    linarith

/-- One slice of call_flat, where nothing is held. -/
theorem slice_flat (f : V → ℂ) (pE : Prop) (pA' : V → Prop) (ε : ℝ) (hε : 0 ≤ ε)
    (hcase : pE ∨ (chance {u | pA' u} : ℝ) ≤ ε) (al : ℂ) (hal : al = (∑ u, f u) / (√(Fintype.card V) : ℝ))
    (h0 : ∀ u, f u - (∑ u, f u) / Fintype.card V = 0) :
    ∑ u, (if pA' u then (1 : ℝ) else 0) * ‖f u‖ ^ 2 ≤ (if pE then (1 : ℝ) else 0) * ‖al‖ ^ 2 + ε * ‖al‖ ^ 2 := by
  obtain ⟨n1, n2⟩ := slice_norms f al _ (fun _ => 0) rfl hal fun u => (h0 u).symm
  rcases hcase with h | h
  · have k : ∑ u, (if pA' u then (1 : ℝ) else 0) * ‖f u‖ ^ 2 ≤ ∑ u, ‖f u‖ ^ 2 :=
      sum_le_sum fun u _ => by split_ifs <;> simp
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, add_zero] at n2
    rw [if_pos h, one_mul]
    nlinarith [mul_nonneg hε (sq_nonneg ‖al‖)]
  · have k := slice_set f al _ (fun _ => 0) n1 (fun u => (h0 u).symm) {u | pA' u} ε h
    have e0 : 0 ≤ (if pE then (1 : ℝ) else 0) * ‖al‖ ^ 2 := by split_ifs <;> positivity
    have e1 : ∑ u, (if pA' u then (1 : ℝ) else 0) * ‖f u‖ ^ 2 = ∑ u, if u ∈ {u | pA' u} then ‖f u‖ ^ 2 else 0 :=
      sum_congr rfl fun u _ => by by_cases a : pA' u <;> simp [a]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ite_self, sum_const_zero,
      Real.sqrt_zero, zero_add, mul_pow, Real.sq_sqrt hε] at k
    rw [e1]
    linarith
end Common.Walk
