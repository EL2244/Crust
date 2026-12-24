import Common.Regularity.Proof.FineSplit
import Common.Regularity.Proof.FinePower
import Common.Regularity.Proof.Num

/-! # The mean of the finer bound over a uniform matrix is at most 2^-395

The term for three slots carries the bound. Each term for five slots or more is at most 2^-408. -/

noncomputable section
set_option exponentiation.threshold 1000
namespace Common.Regularity.Fine
open Classical Finset _root_.Common.Regularity.Num _root_.Common.Regularity.Slots
open scoped BigOperators
attribute [local irreducible] ideal slots total power

/-- The factor for level slot, when s is five or more. -/
def factor (s : ℕ) : ℝ := if s ≤ 8 then 2.4 ^ 5 * 8.5 ^ 6 / q ^ 5 else if s ≤ 32 then 19 ^ 5 * 19 ^ 6 / q ^ 5
  else if s ≤ 128 then 64 ^ 5 * 64 ^ 6 / q ^ 5 else 409 ^ 5 * 1123 ^ 6 / q ^ 5
/-- The bound on the vectors that live in one set of s slots. -/
def level (s : ℕ) : ℝ := if s = 0 then 0 else if s = 1 then 1 / 2 ^ 900 else if s = 2 then 1 / 2 ^ 430
  else if s = 3 then 1 / 2 ^ 420 else if s = 4 then 1 / 2 ^ 470 else factor s ^ s

theorem totalY_le {J : Finset (Fin 256)} {s m : ℕ} (hJ : #J = s) (hm : 0 < m) (hms : m * s ≤ 256) {y : ℝ}
    (hy : power psiY m ≤ y) : total psiY J ≤ y ^ s :=
  (blocks psiY J m shapes.1 hm (hJ ▸ hms)).trans (hJ ▸ pow_le_pow_left₀ (power_nonneg shapes.1 m) hy _)

theorem few_le (hF : Shape psiF) {J : Finset (Fin 256)} {s : ℕ} {y T : ℝ} (hy : total psiY J ≤ y) (T1 : 1 ≤ T)
    (hT : total psiF J ≤ T) : (total psiY J / q ^ s) ^ 5 * (total psiF J ^ 6 - 1) ≤ (y / q ^ s) ^ 5 * (T ^ 6 - 1) := by
  have y0 := total_nonneg shapes.1 J
  have f0 := total_nonneg hF J
  have p : 0 ≤ T ^ 6 - 1 := sub_nonneg.2 (one_le_pow₀ T1)
  generalize total psiY J = a at *
  generalize total psiF J = b at *
  calc (a / q ^ s) ^ 5 * (b ^ 6 - 1) ≤ (a / q ^ s) ^ 5 * (T ^ 6 - 1) := by gcongr
    _ ≤ _ := by gcongr

theorem large_le (hF : Shape psiF) {s r b m : ℕ} (large : Large s r b) (h0 : 10 < r) (h1 : r ≤ 8000) {c δ w : ℝ}
    (c0 : 0 ≤ c) (c1 : c ≤ 1) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (hδ : 10.19 / (r : ℝ) + 0.00076 ≤ δ * c) (hm : 0 < m)
    (hms : m * s ≤ 256) (hw : power psiF m ≤ w) {J : Finset (Fin 256)} (hJ : #J = s) :
    total psiF J ≤ 1 + δ ^ b * (w + q * c ^ m) ^ s := by
  have p0 := power_nonneg hF m
  refine (total_le_large hF large (by omega) c0 c1 δ0 δ1 (fun x hx => (phiF_le_from h0 h1 hx).trans hδ) hm hms
    hJ).trans ?_
  generalize power psiF m = p at *
  gcongr

theorem many_le (hF : Shape psiF) {J : Finset (Fin 256)} {m : ℕ} (hm : 0 < m) (hms : m * #J ≤ 256) {y w : ℝ}
    (hy : power psiY m ≤ y) (hw : power psiF m ≤ w) :
    (total psiY J / q ^ #J) ^ 5 * (total psiF J ^ 6 - 1) ≤ (y ^ 5 * w ^ 6 / q ^ 5) ^ #J := by
  have y0 := total_nonneg shapes.1 J
  have f0 := total_nonneg hF J
  have a := totalY_le rfl hm hms hy
  have b := (blocks psiF J m hF hm hms).trans (pow_le_pow_left₀ (power_nonneg hF m) hw _)
  generalize total psiY J = u at *
  generalize total psiF J = v at *
  have y1 := y0.trans a
  calc (u / q ^ #J) ^ 5 * (v ^ 6 - 1) ≤ (u / q ^ #J) ^ 5 * v ^ 6 := by gcongr; linarith
    _ ≤ (y ^ #J / q ^ #J) ^ 5 * (w ^ #J) ^ 6 := by gcongr
    _ = _ := by
      generalize (q : ℝ) = Q
      simp only [div_pow, mul_pow, ← pow_mul, mul_comm #J]
      ring

theorem level_le (few : FewSlots) (hF : Shape psiF) (J : Finset (Fin 256)) (hJ : J.Nonempty) :
    (total psiY J / q ^ #J) ^ 5 * (total psiF J ^ 6 - 1) ≤ level #J := by
  obtain ⟨⟨y128, y85, y64⟩, ⟨y32, y8, y2⟩, y1⟩ := powersY
  obtain ⟨⟨w128, w85, w64⟩, ⟨w32, w8, w2⟩, w1⟩ := powersF
  have hs : #J ≤ 256 := (card_le_univ J).trans_eq (Fintype.card_fin 256)
  rw [level, if_neg hJ.card_pos.ne']
  split_ifs with c1 c2 c3 c4
  · have hy := totalY_le c1 (by norm_num) (by norm_num) y128
    obtain ⟨i, rfl⟩ := card_eq_one.1 c1
    have hT := oneSlot psiF 0.006 i hF fun x hx => (phiF_le_from (by norm_num) (by norm_num) hx).trans (by norm_num)
    refine (few_le hF hy (le_add_of_nonneg_right (by positivity)) hT).trans ?_
    rw [card_singleton]
    norm_num [q]
  · refine (few_le hF (totalY_le c2 (by norm_num) (by norm_num) y128) (le_add_of_nonneg_right (by positivity))
      (large_le hF few.1 (c := 7 / 8) (δ := 0.0098) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w128 c2)).trans ?_
    rw [c2]
    norm_num [q]
  · refine (few_le hF (totalY_le c3 (by norm_num) (by norm_num) y85) (le_add_of_nonneg_right (by positivity))
      (large_le hF few.2.1 (c := 4 / 5) (δ := 0.00321) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w85 c3)).trans ?_
    rw [c3]
    norm_num [q]
  · refine (few_le hF (totalY_le c4 (by norm_num) (by norm_num) y64) (le_add_of_nonneg_right (by positivity))
      (large_le hF few.2.2 (c := 3 / 4) (δ := 0.0187) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w64 c4)).trans ?_
    rw [c4]
    norm_num [q]
  · unfold factor
    split_ifs
    · exact many_le hF (by norm_num) (by omega) y32 w32
    · exact many_le hF (by norm_num) (by omega) y8 w8
    · exact many_le hF (by norm_num) (by omega) y2 w2
    · exact many_le hF (by norm_num) (by omega) y1 w1

theorem term_le {s : ℕ} (h5 : 5 ≤ s) : Nat.choose 256 s * level s ≤ (1 / 2 ^ 408 : ℝ) := by
  rw [level, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), factor]
  split_ifs with h8 h32 h128
  · exact (choose_mul_le h5 (by positivity) (by norm_num [q]) le_rfl).trans (by norm_num [q])
  · exact (choose_mul_le (show 9 ≤ s by omega) (by positivity) (by norm_num [q]) le_rfl).trans (by norm_num [q])
  · exact (choose_mul_le (show 33 ≤ s by omega) (by positivity) (by norm_num [q]) le_rfl).trans (by norm_num [q])
  · have c : (Nat.choose 256 s : ℝ) ≤ 2 ^ 256 := by exact_mod_cast Nat.choose_le_two_pow 256 s
    exact (mul_le_mul c (pow_le_pow_of_le_one (by positivity) (by norm_num [q]) (show 129 ≤ s by omega))
      (by positivity) (by positivity)).trans (by norm_num [q])

theorem expect_iSup_le {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α] [Nonempty α] {f : α → ℝ}
    (f0 : ∀ a, 0 ≤ f a) : 𝔼 E : ι → α, ⨆ i, f (E i) ≤ Fintype.card ι * 𝔼 a, f a := by
  refine (expect_le_expect fun E _ => ciSup_le fun i =>
    single_le_sum (f := fun i => f (E i)) (fun i _ => f0 _) (mem_univ i)).trans_eq ?_
  rw [expect_sum_comm, sum_congr rfl fun i _ => expect_apply i f, sum_const, card_univ, nsmul_eq_mul]

end Common.Regularity.Fine

namespace Common.Regularity
open Finset _root_.Common.Regularity.Num _root_.Common.Regularity.Fine
open scoped BigOperators

theorem mean_fine_le (few : FewSlots) (shape : ShapeF) : 𝔼 A, fine A ≤ 1 / 2 ^ 395 := by
  refine (mean_le shapes.1 shape.1 (B := level) (by simp [level]) (level_le few shape.1)).trans ?_
  have rest := sum_le_card_nsmul (Ioc 4 256) _ _ fun s hs => Fine.term_le (mem_Ioc.1 hs).1
  have c (s : ℕ) : (Nat.choose 256 s : ℝ) ≤ 256 ^ s := by exact_mod_cast Nat.choose_le_pow 256 s
  have c3 : (Nat.choose 256 3 : ℝ) = 2763520 := by exact_mod_cast (by decide +kernel : Nat.choose 256 3 = 2763520)
  have split : ∑ s ∈ Icc 2 256, Nat.choose 256 s * level s = Nat.choose 256 2 * level 2 + Nat.choose 256 3 * level 3 +
      Nat.choose 256 4 * level 4 + ∑ s ∈ Ioc 4 256, Nat.choose 256 s * level s := by
    rw [← add_sum_Ioc_eq_sum_Icc (by norm_num), ← sum_Ioc_consecutive _ (show 2 ≤ 4 by norm_num) (by norm_num),
      sum_Ioc_succ_top (show 2 ≤ 3 by norm_num), sum_Ioc_succ_top le_rfl, Ioc_self, sum_empty]
    ring
  have e1 : level 1 = 1 / 2 ^ 900 := by simp [level]
  have e2 : level 2 = 1 / 2 ^ 430 := by simp [level]
  have e3 : level 3 = 1 / 2 ^ 420 := by simp [level]
  have e4 : level 4 = 1 / 2 ^ 470 := by simp [level]
  rw [split, e1, e2, e3, e4, c3]
  refine (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right (c 2) (by positivity))
    le_rfl) (mul_le_mul_of_nonneg_right (c 4) (by positivity))) rest)).trans ?_
  rw [Nat.card_Ioc]
  norm_num

/-- If E is drawn as a uniform function, the largest value of fine over all 2^256 seeds has mean at most 2^-139. -/
theorem everySeed (le : FineLe) (h : 𝔼 A, fine A ≤ 1 / 2 ^ 395) :
    𝔼 E : Rho → Mat, ⨆ rho, fine (E rho) ≤ 1 / 2 ^ 139 := by
  refine (expect_iSup_le (f := fine) fun A => (le A).1).trans ?_
  have e : (Fintype.card Rho : ℝ) = 2 ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  rw [e]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by norm_num)

end Common.Regularity
