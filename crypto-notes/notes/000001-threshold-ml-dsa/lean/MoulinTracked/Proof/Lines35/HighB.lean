import MoulinTracked.Proof.Lines35.HighA
open MoulinTracked.Proof.Signs35.Names

open MeasureTheory Matrix Finset
open scoped Classical Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.High

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

lemma tail_sum {X : ℝ} (hX0 : 0 ≤ X) (hHX : Fintype.card ι * X ≤ 1 / 2) (D : ℕ) (F : Finset (Finset ι)) :
    ∑ R ∈ F.filter (fun R => D ≤ R.card), X ^ R.card ≤ 2 * (Fintype.card ι * X) ^ D / D ! := by
  refine (sum_le_sum_of_subset_of_nonneg (t := univ.filter fun R : Finset ι => D ≤ R.card)
    (fun R hR => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hR).2⟩) fun R _ _ => by positivity).trans ?_
  rcases D with _ | D
  · have h := Zero.big_sum hX0 hHX 0
    rw [← sum_filter_add_sum_filter_not _ (fun R : Finset ι => 0 < R.card), filter_filter, filter_filter]
    have e : (univ.filter fun R : Finset ι => 0 ≤ R.card ∧ ¬ 0 < R.card) = {∅} := by ext R; simp
    simp only [Nat.zero_le, true_and] at e ⊢
    rw [e]
    norm_num at h ⊢
    linarith
  · exact Zero.big_sum hX0 hHX D

structure Row where
  D : ℕ
  μ : ℕ → ℝ
  θ0 : ℕ → ℝ
  θ1 : ℕ → ℝ

noncomputable def Row.A0 (T : Row) (H : ℕ) (ν : ℝ) : ℝ := ∑ d ∈ range T.D, (H.choose d : ℝ) ^ 2 * ν ^ d * T.θ0 d / T.μ d
noncomputable def Row.A1 (T : Row) (H : ℕ) (ν : ℝ) : ℝ :=
  ∑ d ∈ range T.D, (H.choose d : ℝ) ^ 2 * ν ^ d * T.θ1 d / T.μ d + 2 * (H * ν) ^ T.D / T.D ! / T.μ T.D

structure Row.OK (T : Row) (U : Matrix ι ι ℝ) (x : ℝ) (r : ℕ) : Prop where
  pos : ∀ d, 0 < T.μ d
  sum : ∑ d ∈ range (T.D + 1), T.μ d ≤ 1
  n0 : ∀ d, 0 ≤ T.θ0 d
  n1 : ∀ d, 0 ≤ T.θ1 d
  con : ∀ d < T.D, ∀ J, 27 ≤ J → r + 4 * d ≤ 2 * J → Con U (r + d) (2 * J) (T.θ0 d * x ^ (2 * J) + T.θ1 d)

variable {G : PLines ι Pt XS} {ρ x ν0 ν1 : ℝ} {n0 n1 : ι → Finset (Fin XS) → ℝ} {U : Matrix ι ι ℝ}

structure LineOK (G : PLines ι Pt XS) (ρ x ν0 ν1 : ℝ) (n0 n1 : ι → Finset (Fin XS) → ℝ) : Prop where
  x0 : 0 ≤ x
  low : ∀ l, ∀ k < 4, Gen.dl G ρ l k = 0
  hn0 : ∀ l T N, ∑ k ∈ range N, x ^ k * lc G ρ l T k ^ 2 ≤ n0 l T
  hn1 : ∀ l T N, ∑ k ∈ range N, 1 ^ k * lc G ρ l T k ^ 2 ≤ n1 l T
  hν0 : ∀ l N, ∑ k ∈ range N, x ^ k * Gen.dl G ρ l k ^ 2 ≤ ν0
  hν1 : ∀ l N, ∑ k ∈ range N, 1 ^ k * Gen.dl G ρ l k ^ 2 ≤ ν1
  p0 : 0 ≤ ν0
  p1 : 0 ≤ ν1
  small : Fintype.card ι * ν1 ≤ 1 / 2

lemma dr_sum (S : Names.Sub ι XS) (d : ℕ) {f : Finset ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ R ∈ dr S d, f R ≤ c) :
    ∑ R ∈ dr S d, f R ≤ (Fintype.card ι).choose d * c :=
  (sum_le_card_nsmul _ _ _ h).trans (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (card_dr S d) hc)

theorem one_sub (hU : Uᵀ * U = 1) (h : LineOK G ρ x ν0 ν1 n0 n1) {S : Names.Sub ι XS} (hS : (lns S).Nonempty) {T : Row}
    (hT : T.OK U x (lns S).card) {Ks : Finset ℕ} (hKs : ∀ K ∈ Ks, 54 ≤ K ∧ Even K) :
    ∑ K ∈ Ks, ∫ y, GS G U ρ S K y ^ 2 ∂(γ ι) ≤
      T.A0 (Fintype.card ι) ν0 * ∏ l ∈ lns S, n0 l (S l) + T.A1 (Fintype.card ι) ν1 * ∏ l ∈ lns S, n1 l (S l) := by
  set P0 := ∏ l ∈ lns S, n0 l (S l)
  set P1 := ∏ l ∈ lns S, n1 l (S l)
  have q0 : 0 ≤ P0 := prod_nonneg fun l _ => by simpa using h.hn0 l (S l) 0
  have q1 : 0 ≤ P1 := prod_nonneg fun l _ => by simpa using h.hn1 l (S l) 0
  have g1 : ∀ R ∈ (univ \ lns S).powerset, ∑ K ∈ Ks, sz G ρ S R K ≤ P1 * ν1 ^ R.card := fun R hR => by
    simpa using sz_gen G ρ S zero_le_one h.hn1 h.hν1 hR Ks
  have hd : ∀ d ∈ range T.D, ∑ K ∈ Ks, ∫ y, GP G U ρ S K (dr S d) y ^ 2 ∂(γ ι) ≤ (Fintype.card ι).choose d *
      ((Fintype.card ι).choose d * (T.θ0 d * (P0 * ν0 ^ d) + T.θ1 d * (P1 * ν1 ^ d))) := fun d hd => by
    have e : ∀ K ∈ Ks, ∫ y, GP G U ρ S K (dr S d) y ^ 2 ∂(γ ι) ≤
        (Fintype.card ι).choose d * ∑ R ∈ dr S d, sz G ρ S R K * (T.θ0 d * x ^ K + T.θ1 d) := fun K hK => by
      by_cases hc : (lns S).card + 4 * d ≤ K
      · obtain ⟨h54, J, hJ⟩ := hKs K hK
        obtain rfl : K = 2 * J := by omega
        exact GP_small G ρ S hU hS (hT.con d (mem_range.1 hd) J (by omega) hc)
      · have z : ∀ R ∈ dr S d, sz G ρ S R K = 0 := fun R hR =>
          sz_zero G ρ S h.low (mem_filter.1 hR).1 (by rw [(mem_filter.1 hR).2]; omega)
        refine (GP_big G ρ S hU K _).trans (le_of_eq ?_)
        rw [sum_eq_zero z, sum_eq_zero fun R hR => by rw [z R hR, zero_mul], mul_zero]
    refine (sum_le_sum e).trans ?_
    rw [← mul_sum, sum_comm]
    have := hT.n0 d; have := hT.n1 d; have := h.p0; have := h.p1
    refine mul_le_mul_of_nonneg_left (dr_sum S d (by positivity) fun R hR => ?_) (Nat.cast_nonneg _)
    have a0 := sz_gen G ρ S h.x0 h.hn0 h.hν0 (mem_filter.1 hR).1 Ks
    have a1 := g1 R (mem_filter.1 hR).1
    rw [(mem_filter.1 hR).2] at a0 a1
    calc _ = T.θ0 d * ∑ K ∈ Ks, x ^ K * sz G ρ S R K + T.θ1 d * ∑ K ∈ Ks, sz G ρ S R K := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun K _ => by ring
      _ ≤ _ := by gcongr
  have ht : ∑ K ∈ Ks, ∫ y, GP G U ρ S K ((univ \ lns S).powerset.filter fun R => T.D ≤ R.card) y ^ 2 ∂(γ ι) ≤
      P1 * (2 * (Fintype.card ι * ν1) ^ T.D / T.D !) := by
    refine (sum_le_sum fun K _ => GP_big G ρ S hU K _).trans ?_
    rw [sum_comm]
    refine (sum_le_sum fun R hR => g1 R (mem_filter.1 hR).1).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (tail_sum h.p1 h.small T.D _) q1
  refine (sum_le_sum fun K _ => GS_split G ρ S hU K T.D hT.pos hT.sum).trans ?_
  rw [sum_add_distrib, sum_comm, ← sum_div]
  simp only [← sum_div]
  refine (add_le_add (sum_le_sum fun d hd' => div_le_div_of_nonneg_right (hd d hd') (hT.pos d).le)
    (div_le_div_of_nonneg_right ht (hT.pos _).le)).trans (le_of_eq ?_)
  simp only [Row.A0, Row.A1, sum_mul, add_mul, ← add_assoc, ← sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun d _ => by ring
  · ring

theorem all_sub (hU : Uᵀ * U = 1) (h : LineOK G ρ x ν0 ν1 n0 n1) {w0 w1 a0 a1 : ℝ} (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1)
    (hr : ∀ r, 1 ≤ r → ∃ T : Row, T.OK U x r ∧ T.A0 (Fintype.card ι) ν0 ≤ a0 * w0 ^ r ∧
      T.A1 (Fintype.card ι) ν1 ≤ a1 * w1 ^ r) {Ks : Finset ℕ} (hKs : ∀ K ∈ Ks, 54 ≤ K ∧ Even K) :
    ∑ K ∈ Ks, ∑ S ∈ EvN G, ∫ y, GS G U ρ S K y ^ 2 ∂(γ ι) ≤
      a0 * ∑ S ∈ univ.filter (EvenS G), w0 ^ (lns S).card * ∏ l ∈ lns S, n0 l (S l) +
      a1 * ∑ S ∈ univ.filter (EvenS G), w1 ^ (lns S).card * ∏ l ∈ lns S, n1 l (S l) := by
  have q0 : ∀ S : Names.Sub ι XS, 0 ≤ ∏ l ∈ lns S, n0 l (S l) := fun S => prod_nonneg fun l _ => by simpa using h.hn0 l (S l) 0
  have q1 : ∀ S : Names.Sub ι XS, 0 ≤ ∏ l ∈ lns S, n1 l (S l) := fun S => prod_nonneg fun l _ => by simpa using h.hn1 l (S l) 0
  rw [sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
  refine (sum_le_sum fun S hS => ?_).trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun S _ _ => ?_)
  · obtain ⟨T, t0, t1, t2⟩ := hr _ (card_pos.2 (lns_ne hS))
    refine (one_sub hU h (lns_ne hS) t0 hKs).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right t1 (q0 S)) (mul_le_mul_of_nonneg_right t2 (q1 S))
  · have := q0 S; have := q1 S; positivity

end MoulinTracked.Proof.Lines35.High
