import QuantumRewinding.ClassicalMainTheorem
/-! The main theorem with signed game terms, and its mean over keys. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section diag
open Classical
variable {B ι S D : Type} [Fintype B] [Fintype ι] [Fintype S]
  {c : ℝ} {p : ι → B → Prop} {dig : ι → D} {v : ι → S → B → Prop} {T : ι → Reg B ℂ →ₗ[ℂ] Reg B ℂ}
theorem diagG_sg (hc : 0 ≤ c) (h : ∀ b, ((univ.filter fun i => p i b).card : ℝ) ≤ c) (x : Reg B ℂ) {C : ℝ}
    (a : -(diagG c p dig v T).diff x ≤ C) :
    ∑ i, ∑ m, ev (T i) (pj (p i) (pj (v i m) x)) - ∑ i, ev (T i) (pj (p i) x) ≤ c * C := by
  rcases hc.eq_or_lt with rfl | c0
  · have z : ∀ i, pj (p i) = 0 := fun i => pj_false fun b hb => by
      have := h b
      rw [Nat.cast_nonpos, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
      exact this (mem_univ i) hb
    simp [z]
  · have e := a
    simp only [diagG, pick, Game.diff, Prog.ex_bind, Prog.ex_meas, Prog.ex_one, Module.End.one_apply,
      LinearMap.smul_apply, map_smul, ev_vsmul, inv_sqrt_sq' hc, ← Finset.mul_sum, ← mul_sub,
      Finset.sum_sub_distrib, ← Module.End.mul_apply, pj_comm (v _ _)] at e
    rw [← mul_neg, inv_mul_le_iff₀ c0, neg_sub] at e
    exact e
end diag

namespace Par
open Classical
set_option synthInstance.maxSize 1024
variable {M : Data} {P : Par M}
theorem nameG_sg (h : M.Hyp) {φ : M.Hs} {C : ℝ} (a : -P.nameG.diff φ ≤ C) : P.nameT1 φ - P.nameT2 φ ≤ M.rb * C := by
  have := diagG_sg rb_nonneg (cntT h) φ a
  simpa only [nameT1, nameT2, FT, Frames.ft_Pi _ (pj_proj _)] using this
theorem nameG1_sg (h : M.Hyp) {φ : M.Hs} {C : ℝ} (a : -P.nameG1.diff φ ≤ C) : P.nameR1 φ - P.nameR0 φ ≤ M.d * C := by
  have := diagG_sg (Nat.cast_nonneg _) (cnt1 h) φ a
  simpa only [nameR1, nameR0, FR, Frames.ft_Pi _ (pj_proj _)] using this
theorem nameG2_sg (h : M.Hyp) {φ : M.Hs} {C : ℝ} (a : -P.nameG2.diff φ ≤ C) : P.nameR2 φ - P.nameR1 φ ≤ M.d * C := by
  have := diagG_sg (Nat.cast_nonneg _) (cnt2 h) φ a
  have e : ∀ (β : M.RS) R R', pj (fun b => ∃ R', M.hasL (.inl (β, R, R')) b) (pj (M.hasL (.inl (β, R, R'))) φ)
      = pj (M.hasL (.inl (β, R, R'))) φ := fun β R R' => LinearMap.congr_fun (pj_mul_of' fun b hb => ⟨R', hb⟩) φ
  simp only [e] at this
  simpa only [nameR1, nameR2, Fintype.sum_prod_type] using this
theorem main_extraction_signed [Fintype M.Msg] (hP : P.Hyp) (h : M.Hyp) {Φ : FP M} (hΦ : Φ.Hyp P.ν) {t : Tree M} (ht : t.Hyp)
    {φ : M.Hs} (hφ : ‖φ‖ ^ 2 = 1) {B : ℝ} (k : P.Forks φ B) :
    ‖pj M.acc φ‖ ^ 2 - (extractor hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) φ ≤
      (1.03 * B * (P.εh + 2 * P.τ0) + Φ.ζ + M.d * (eta M.K P.C + Φ.ζ'))
      - P.α * (M.r * (M.d + 1)) * P.nameG.diff φ - M.d * P.nameG1.diff φ - M.d * P.nameG2.diff φ
      + (M.d + 1) * (6 / 14.21) * ∑ j ∈ range Φ.Jmax, ∑ i ∈ range M.r, ∑ l ∈ range (if i = 0 then t.lb + 1 else 1),
          (fillG hP h Φ t i j l).diff φ
      + (M.d + 1) * (finder hP h Φ).pr (coll t M.hdg 0) φ
      + (M.d + 1) * (finder hP h Φ).pr (fun o => ∃ l < t.lb, coll t t.htr (l + 1) o) φ := by
  have s := total hP h Φ hΦ φ
  simp only [fillGame_eq hP h hΦ ht, Finset.sum_product_right, hφ] at s
  have a := mul_le_mul_of_nonneg_left (names hP h k (nameG_sg h le_rfl)) hP.α_pos
  have e : P.α * P.τ0 = P.τ0 + P.εh := by have := hP.τ0.ne'; rw [α]; field_simp
  have e2 : P.α * (1.03 * (P.τ0 * B)) = 1.03 * B * (P.τ0 + P.εh) := by rw [← e]; ring
  have c := mul_le_mul_of_nonneg_left (colGame_le hP h hΦ ht φ) (show (0 : ℝ) ≤ M.d + 1 by positivity)
  rw [Data.rb] at a
  linarith [k.nameR0 hP h, nameG1_sg (P := P) (φ := φ) h le_rfl, nameG2_sg (P := P) (φ := φ) h le_rfl]
end Par

theorem mean_bound {κ : Type} [Fintype κ] (π : κ → ℝ) (π0 : ∀ x, 0 ≤ π x) {r d J lb : ℕ} {α Cdg Ctr Cnm Xdg Xtr : ℝ}
    (α0 : 0 ≤ α) (tr0 : 0 ≤ Ctr) {f c n0 n1 n2 x1 x2 : κ → ℝ} {g : κ → ℕ → ℕ → ℕ → ℝ}
    (h : ∀ x, f x ≤ c x - α * (r * (d + 1)) * n0 x - d * n1 x - d * n2 x
      + (d + 1) * (6 / 14.21) * ∑ j ∈ range J, ∑ i ∈ range r, ∑ l ∈ range (if i = 0 then lb + 1 else 1), g x i j l
      + (d + 1) * x1 x + (d + 1) * x2 x)
    (dg : ∀ i < r, ∀ j < J, |∑ x, π x * g x i j 0| ≤ Cdg) (tr : ∀ j < J, ∀ l < lb, |∑ x, π x * g x 0 j (l + 1)| ≤ Ctr)
    (a0 : |∑ x, π x * n0 x| ≤ Cnm) (a1 : |∑ x, π x * n1 x| ≤ Cnm) (a2 : |∑ x, π x * n2 x| ≤ Cnm)
    (c1 : ∑ x, π x * x1 x ≤ Xdg) (c2 : ∑ x, π x * x2 x ≤ Xtr) :
    ∑ x, π x * f x ≤ ∑ x, π x * c x + (d + 1) * (J / 2 * (r * Cdg + lb * Ctr) + Xdg + Xtr + (3 + r * α) * Cnm) := by
  have s := Finset.sum_le_sum fun x (_ : x ∈ univ) => mul_le_mul_of_nonneg_left (h x) (π0 x)
  simp only [mul_add (π _), mul_sub (π _), mul_left_comm (π _), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at s
  have e : ∑ x, π x * ∑ j ∈ range J, ∑ i ∈ range r, ∑ l ∈ range (if i = 0 then lb + 1 else 1), g x i j l
      = ∑ j ∈ range J, ∑ i ∈ range r, ∑ l ∈ range (if i = 0 then lb + 1 else 1), ∑ x, π x * g x i j l := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have t0 : 0 ≤ lb * Ctr := by positivity
  have b : ∀ j ∈ range J, ∑ i ∈ range r, ∑ l ∈ range (if i = 0 then lb + 1 else 1), |∑ x, π x * g x i j l|
      ≤ r * Cdg + lb * Ctr := fun j hj => by
    refine (Finset.sum_le_sum (g := fun i => Cdg + if i = 0 then lb * Ctr else 0) fun i hi => ?_).trans ?_
    · have := dg i (mem_range.1 hi) j (mem_range.1 hj)
      split_ifs with z
      · subst z
        rw [Finset.sum_range_succ', add_comm]
        exact add_le_add this ((Finset.sum_le_card_nsmul _ _ Ctr fun l hl =>
          tr j (mem_range.1 hj) l (mem_range.1 hl)).trans (by rw [card_range, nsmul_eq_mul]))
      · simpa using this
    · rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul, Finset.sum_ite_eq']
      split_ifs <;> linarith
  have b1 := Finset.sum_le_sum b
  rw [Finset.sum_const, card_range, nsmul_eq_mul] at b1
  have b2 : _ ≤ ∑ j ∈ range J, ∑ i ∈ range r, ∑ l ∈ range (if i = 0 then lb + 1 else 1), |∑ x, π x * g x i j l| :=
    e.le.trans (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => le_abs_self _)
  have b3 : 0 ≤ ∑ j ∈ range J, ∑ i ∈ range r, ∑ l ∈ range (if i = 0 then lb + 1 else 1), |∑ x, π x * g x i j l| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have d1 : (0 : ℝ) ≤ d + 1 := by positivity
  have m0 : 0 ≤ Cnm := (abs_nonneg _).trans a0
  have u0 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le a0) (show 0 ≤ α * (r * (d + 1)) by positivity)
  have u1 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le a1) d0
  have u2 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le a2) d0
  linarith [mul_le_mul_of_nonneg_left (b2.trans b1) d1, mul_nonneg d1 (b3.trans b1), mul_le_mul_of_nonneg_left c1 d1,
    mul_le_mul_of_nonneg_left c2 d1, mul_nonneg d0 m0]

end QuantumRewinding
