import Ml87.Glaze.Moulin.Engine.Simulator
import Ml87.Glaze.Moulin.Proof.Engine.FactsGamma
import Ml87.Glaze.Moulin.Proof.Engine.FactsMapsQuad
-- A copy of `Moulin.Proof.Engine.FormNormBase`, cut to what is used here, with no constant changed.
open Moulin.Sampler
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {ι κ : Type}
attribute [local irreducible] co poly lenSq

def Paid [Fintype ι] (d : ι → ℕ) (a : ℕ) (μ : ℝ) (l : Dist) {k : ℕ} (d' : Fin k → ℕ) (f : (ι → O) → Fin k → O) : Prop :=
  l.aim.2 = 0 ∧ 3 ≤ l.aim.1 ∧ l.aim.1 ≤ 2 ^ 150 ∧ (∀ r, d' r ∣ 16384) ∧
    (∀ x y : Coord d → ℤ, f (build (x + y)) = f (build x) + f (build y)) ∧ (∀ x : Coord d → ℤ, ∀ r, In (d' r) (f (build x) r)) ∧
    ∀ x : Coord d → ℤ, a ^ 2 * (len2 (f (build x)) : ℝ) ≤ μ * (l.aim.1 ^ 2 - 6.25) * ∑ k, (x k : ℝ) ^ 2
namespace Lengths

theorem built_add {d : ι → ℕ} (x y : Coord d → ℤ) : build (x + y) = build x + build y := by
  funext i
  simp only [build, Pi.add_apply, ← poly_add]
  exact poly_congr _ fun n _ => nth_add (fun n => x ⟨i, n⟩) (fun n => y ⟨i, n⟩) n
theorem sum_In {M : Type} [AddCommMonoid M] {d : ℕ} (hd : d ∣ 16384) {x : O} (hx : In d x) (f : ℕ → ℤ → M)
    (hf : ∀ n, f n 0 = 0) : ∑ n ∈ range 16384, f n (co x n) = ∑ e ∈ range (16384 / d), f (d * e) (co x (d * e)) := by
  have hpos := pos_of_dvd16384 hd
  rw [← sum_image (s := range (16384 / d)) (g := (d * ·)) (f := fun n => f n (co x n))
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hpos h]
  refine (sum_subset (fun i hi => ?_) fun n hn hn' => ?_).symm
  · obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((Nat.mul_lt_mul_of_pos_left (mem_range.mp he) hpos).trans_eq (Nat.mul_div_cancel' hd))
  · rw [(In_iff hd).1 hx n fun ⟨e, he⟩ => hn' (mem_image.2 ⟨e, mem_range.2 ?_, he.symm⟩), hf]
    rw [Nat.lt_div_iff_mul_lt' hd, ← he]; exact mem_range.1 hn
theorem len2_built [Fintype ι] {d : ι → ℕ} (hd : ∀ i, d i ∣ 16384) (x : Coord d → ℤ) : len2 (build x) = ∑ k, x k ^ 2 := by
  rw [len2_eq, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  unfold lenSq
  rw [sum_In (x := build x i) (hd i) (In_poly (hd i) _) (fun _ z => z ^ 2) fun _ => by simp, sum_range]
  refine sum_congr rfl fun e _ => ?_
  have hpos := pos_of_dvd16384 (hd i)
  rw [build, co_poly, Nat.mul_div_cancel_left _ hpos, if_pos ⟨dvd_mul_right _ _, e.2⟩]
  simp [nth]

def squared (i last : ℕ) : ℕ := ((weights i last).map (· ^ 2)).sum
theorem aim_sq (i last : ℕ) : (Dist.wide i last).aim.1 ^ 2 = 174.24 * squared i last := by
  have : ((weights i last).map fun k : ℕ => (k : ℝ) ^ 2).sum = squared i last := by
    simp [squared, Nat.cast_list_sum, List.map_map, Function.comp_def]
  simp only [Dist.aim, spread, this]
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
theorem aim_nonneg (i last : ℕ) : 0 ≤ (Dist.wide i last).aim.1 := by
  simp only [Dist.aim, spread]; positivity
theorem squared_3 : squared 3 0 = 1718 := by decide
theorem squared_6 : squared 6 0 = 178056556 := by decide
theorem squared_5 : squared 5 5778 = 37175439 := by decide
theorem squared_nz : squared 16 9062201101803 = 91446778649650969693940600 := by decide +kernel
theorem squared_13 : 8819928 * 10 ^ 14 ≤ squared 13 28143753123 ∧ squared 13 28143753123 ≤ 2 ^ 290 := by decide +kernel
theorem squared_21 : 3554141 * 10 ^ 28 ≤ squared 21 182778553957199204 ∧ squared 21 182778553957199204 ≤ 2 ^ 290 := by decide +kernel
theorem squared_15 : 9753910 * 10 ^ 17 ≤ squared 15 881438214802 ∧ squared 15 881438214802 ≤ 2 ^ 290 := by decide +kernel
theorem squared_45 : 2849060 * 10 ^ 67 ≤ squared 45 0 ∧ squared 45 0 ≤ 2 ^ 290 := by decide +kernel
theorem squared_51 : 3062728 * 10 ^ 77 ≤ squared 51 0 ∧ squared 51 0 ≤ 2 ^ 290 := by decide +kernel

theorem paid_of [Fintype ι] {d : ι → ℕ} {a : ℕ} {μ : ℝ} {i last k : ℕ} {d' : Fin k → ℕ} {f : (ι → O) → Fin k → O} (B S : ℝ)
    (hS : S ≤ squared i last) (h1 : 1 ≤ S) (h2 : squared i last ≤ 2 ^ 290) (hμ : 0 ≤ μ) (hd : ∀ i, d i ∣ 16384)
    (hd' : ∀ r, d' r ∣ 16384) (hadd : ∀ v w, f (v + w) = f v + f w)
    (hin : ∀ v, (∀ i, In (d i) (v i)) → ∀ r, In (d' r) (f v r))
    (hB : ∀ v, (∀ i, In (d i) (v i)) → (len2 (f v) : ℝ) ≤ B * len2 v) (hnum : a ^ 2 * B ≤ μ * (174.24 * S - 6.25)) :
    Paid d a μ (.wide i last) d' f := by
  have hsq := aim_sq i last
  have h0 := aim_nonneg i last
  have h2' : (squared i last : ℝ) ≤ 2 ^ 290 := by exact_mod_cast h2
  refine ⟨rfl, by nlinarith, ?_, hd', fun x y => by rw [built_add, hadd], fun x => hin _ fun i => In_poly (hd i) _,
    fun x => ?_⟩
  · exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 (by
      rw [hsq, ← pow_mul, show 150 * 2 = 10 + 290 from rfl, pow_add, show (2 : ℝ) ^ 10 = 1024 by norm_num]
      generalize (2 : ℝ) ^ 290 = y at h2' ⊢
      have : (0 : ℝ) ≤ squared i last := Nat.cast_nonneg _
      linarith)
  · have hx := hB (build x) fun i => In_poly (hd i) _
    rw [len2_built hd x] at hx; push_cast at hx
    have hs : 0 ≤ ∑ k, (x k : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    calc _ ≤ a ^ 2 * (B * ∑ k, (x k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
      _ = a ^ 2 * B * ∑ k, (x k : ℝ) ^ 2 := by ring
      _ ≤ _ := by rw [hsq]; exact mul_le_mul_of_nonneg_right (hnum.trans (by gcongr)) hs

theorem lenSq_add_le (x y : O) : lenSq (x + y) ≤ 2 * lenSq x + 2 * lenSq y := by
  unfold lenSq
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [co_add]; nlinarith [sq_nonneg (co x i - co y i)]
theorem lenSq_intCast (z : ℤ) : lenSq (z : O) = z ^ 2 := by
  unfold lenSq
  rw [sum_eq_single_of_mem 0 (mem_range.2 (by norm_num)) fun n _ hn => by rw [co_intCast, if_neg hn, zero_pow two_ne_zero],
    co_intCast, if_pos rfl]
theorem len2_intCast [Fintype κ] (z : κ → ℤ) : len2 (fun r => (z r : O)) = ∑ r, z r ^ 2 := by
  simp only [len2_eq, lenSq_intCast]
theorem len2_nonneg [Fintype κ] (v : κ → O) : 0 ≤ len2 v := by
  rw [len2_eq]; exact sum_nonneg fun _ _ => lenSq_nonneg _
theorem len2_gamma [Fintype κ] (c : Coin3) (v : κ → O) : len2 (challenge c • v) ≤ 1024 * len2 v := by
  rw [len2_eq, len2_eq, mul_sum]
  exact sum_le_sum fun i _ => lenSq_gamma_mul c (v i)
end Lengths
end Moulin.Engine.Hiding
