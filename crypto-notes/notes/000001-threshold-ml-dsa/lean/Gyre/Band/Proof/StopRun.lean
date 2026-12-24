import Gyre.Band.Proof.Spread
/-! # The run behind an attempt that stops -/
noncomputable section
namespace Gyre.Band
open Classical Common.Regularity Common.Regularity.Windows
open Finset hiding image
open Common hiding law
open Gyre.Online (offset)
open scoped BigOperators

theorem expect_pair {α β M : Type} [Fintype α] [Fintype β] [AddCommMonoid M] [Module ℚ≥0 M] (f : α × β → M) :
    𝔼 p, f p = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← univ_product_univ, expect_product]
theorem prod_compl_ite {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p] (a : ι → ℝ) :
    ∏ k ∈ ({k | p k} : Finset ι)ᶜ, a k = ∏ k, if p k then 1 else a k := by
  rw [compl_filter, prod_filter]
  exact prod_congr rfl fun k _ => by by_cases h : p k <;> simp [h]

/-- The high bits with the scaled and masked commitment. -/
abbrev Low := Vec 6 (ZMod 16) × Vec 6 Fq
/-- For uniform `w₁` and `x`, the commitment that they fix is uniform. -/
theorem commit_flat (d b : Vec 6 Fq) (F : Vec 6 Fq → ℂ) :
    𝔼 v : Low, F (fun k => commitOf (d k) (v.1 k) (v.2 k - b k)) = 𝔼 u, F u := by
  refine (Fintype.expect_equiv (((Equiv.refl _).prodCongr (Equiv.subRight b)).trans (coordsVec d).symm) _
    (fun p => F p.1) fun _ => rfl).trans ?_
  rw [expect_pair]
  simp only [Fintype.expect_const]

/-- The window below `x` crosses the end of the lift. -/
def Crosses (d x : Fq) : Prop := Online.lift d x - (16 * 8191 : ℕ) < offset d
def crossed (d x : Vec 6 Fq) : Finset (Fin (6 * 256)) := {k | Crosses (d k) (x k)}
def stopRun (d : Vec 6 Fq) : Run (Vec 5 Fq) Low where
  y z _ i := fall (z i)
  w _ v k a := commitOf (d k) (v.1 k) (v.2 k - 16 * (a.val : Fq))
  I _ _ := ∅
  J _ v := crossed d v.2
  η z i := fall (z i)
  hy _ _ _ _ := ⟨0, fun _ => (zero_add _).symm⟩
  hw _ v k hk := ⟨_, fun a => commitOf_sub (d k) (v.2 k) (v.1 k) a.val (by
    have h : ¬ Crosses (d k) (v.2 k) := fun h => hk (mem_filter.2 ⟨mem_univ _, h⟩)
    have := a.isLt
    unfold Crosses at h
    omega)⟩
  flat z g := by
    rw [expect_comm, Fintype.expect_const]
    exact expect_congr rfl fun m _ =>
      commit_flat d (fun k => 16 * ((m.2 k).val : Fq)) fun u => g (fun i => fall (z i) (m.1 i)) u m

theorem cross_share (d : Fq) : (#{x : Fq | Crosses d x} : ℝ) / q ≤ 16 * 8191 / q :=
  div_le_div_of_nonneg_right (by
    have := card_cross d (16 * 8191)
    have e : #{x : Fq | Crosses d x} ≤ 16 * 8191 := by convert this using 3; exact Iff.rfl
    exact_mod_cast e) (Nat.cast_nonneg _)
theorem expect_snd {α β : Type} [Fintype α] [Fintype β] [Nonempty α] (F : β → ℝ) : 𝔼 v : α × β, F v.2 = 𝔼 x, F x := by
  rw [expect_pair]
  simp only [Fintype.expect_const]
theorem expect_low (F : Vec 6 Fq → ℝ) : 𝔼 v : Low, F v.2 = 𝔼 x, F x := expect_snd F

theorem stop_mixes (d : Vec 6 Fq) : (stopRun d).Mixes := by
  intro f x
  have d1 (y : Fq) : dir 8192 y ≤ 1 := dir_le_one (by norm_num [q]) y
  have hw : 𝔼 v : Low, ∏ k ∈ (crossed d v.2)ᶜ, dir 8192 (f k) ≤ ∏ k, mix chiR (dir 8192) (f k) := by
    rw [expect_low fun x => ∏ k ∈ (crossed d x)ᶜ, dir 8192 (f k)]
    simp only [crossed, prod_compl_ite]
    rw [expect_pi fun k x => if Crosses (d k) x then 1 else dir 8192 (f k)]
    refine prod_le_prod₀ (fun k _ => expect_nonneg fun x _ => ?_) fun k _ => ?_
    · split_ifs; exacts [zero_le_one, dir_nonneg _ _]
    · exact expect_mix (p := Crosses (d k)) (d1 _) (fun x => by split_ifs; exacts [le_rfl, d1 _])
        (fun x h => (if_neg h).le) ((cross_share _).trans (by unfold chiR; gcongr; norm_num))
  have hy : 𝔼 z : Vec 5 Fq, ∏ i, spread (fall (z i)) (x i) ≤ ∏ i, mix chiZ (dir 32768) (x i) := by
    rw [expect_pi fun i xi => spread (fall xi) (x i)]
    exact prod_le_prod₀ (fun i _ => expect_nonneg fun _ _ => spread_nonneg _ _) fun i _ => mean_spread_fall _
  have w0 : 0 ≤ 𝔼 v : Low, ∏ k ∈ (crossed d v.2)ᶜ, dir 8192 (f k) :=
    expect_nonneg fun _ _ => prod_nonneg fun _ _ => dir_nonneg _ _
  change (𝔼 z : Vec 5 Fq, 𝔼 v : Low, (∏ k ∈ (crossed d v.2)ᶜ, dir 8192 (f k)) *
    ∏ i ∈ (∅ : Finset (Fin (5 * 256)))ᶜ, spread (fall (z i)) (x i)) ≤ _
  simp only [compl_empty, ← expect_mul, ← mul_expect]
  exact mul_le_mul hw hy (expect_nonneg fun _ _ => prod_nonneg fun _ _ => spread_nonneg _ _) (w0.trans hw)

theorem stop_squares (d : Vec 6 Fq) (x : Vec 5 Fq) :
    (𝔼 z, ∏ i, spread ((stopRun d).η z i) (x i) ^ 2) ≤ ∏ i, meanSquare (x i) :=
  (expect_pi fun i xi => spread (fall xi) (x i) ^ 2).le

set_option exponentiation.threshold 2000 in
/-- More than 145 windows cross the end of the lift with chance at most `2^-208`. -/
theorem stop_tail (d : Vec 6 Fq) : 𝔼 v : Low, (if #(crossed d v.2) ≤ 145 then 0 else 1 : ℝ) ≤ 1 / 2 ^ 208 := by
  have one (k) : 𝔼 x : Fq, (if Crosses (d k) x then 6 else 1 : ℝ) ≤ 1.0782 := by
    have h := expect_mix (p := Crosses (d k)) (g := fun x => if Crosses (d k) x then 1 else 0) (b := 0) zero_le_one
      (fun x => by split_ifs <;> norm_num) (fun x h => (if_neg h).le) (cross_share _)
    have e : 𝔼 x : Fq, (if Crosses (d k) x then 6 else 1 : ℝ) = 1 + 5 * 𝔼 x : Fq, (if Crosses (d k) x then 1 else 0 : ℝ) := by
      rw [mul_expect, ← Fintype.expect_const (ι := Fq) (1 : ℝ), ← expect_add_distrib]
      exact expect_congr rfl fun x _ => by rw [Fintype.expect_const]; split_ifs <;> norm_num
    have : (16 * 8191 / q : ℝ) ≤ 0.01564 := by norm_num [q]
    rw [e]; linarith
  have mark (x : Vec 6 Fq) : (if #(crossed d x) ≤ 145 then 0 else 1 : ℝ) ≤
      (∏ k, if Crosses (d k) (x k) then 6 else 1) / 6 ^ 146 := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    split_ifs with h
    · positivity
    · exact (one_le_div (by positivity)).2 (pow_le_pow_right₀ (by norm_num) (not_le.1 h))
  rw [expect_low fun x => if #(crossed d x) ≤ 145 then 0 else 1]
  refine (expect_le_expect fun x _ => mark x).trans ?_
  simp only [div_eq_mul_inv, ← expect_mul]
  rw [expect_pi fun k x => if Crosses (d k) x then 6 else 1]
  refine (mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun k _ => expect_nonneg fun x _ => by split_ifs <;> norm_num)
    fun k _ => one k) (by positivity)).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin]
  norm_num
end Gyre.Band
