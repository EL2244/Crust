import Rime.Proof.Lemmas.Sampler.Analysis2
import Rime.Proof.Lemmas.Sampler.SFixD
import Rime.Proof.Lemmas.Sampler.WAllS

open scoped BigOperators

namespace Rime.Lemmas.Sampler.S.Fix
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

noncomputable def cc (m : List ℕ) (r : ℕ) : ℝ := (cQ m r : ℝ) / TT m ^ (2 * r)

noncomputable def dd (m : List ℕ) (r : ℕ) : ℝ := dR m r / TT m ^ (2 * r)

theorem list_sum_range' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a k : ℕ) :
    ((List.range' a k).map f).sum = ∑ i ∈ Finset.range k, f (a + i) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih, Finset.sum_range_succ', Nat.add_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1; omega

theorem TT_pos (m : List ℕ) : 0 < TT m := by unfold TT; positivity

theorem dd_rec (m : List ℕ) (n : ℕ) (h2 : 2 ≤ n) (h10 : n ≤ 10) :
    dd m n = (∑ i ∈ Finset.range (n - 1), ((2 + i : ℕ) : ℝ) * (cc m (2 + i) * dd m (n - (2 + i)))) / n := by
  have hT := TT_pos m
  have key : ∀ i ∈ Finset.range (n - 1), ((2 + i : ℕ) : ℝ) * (cc m (2 + i) * dd m (n - (2 + i))) =
      ((2 + i : ℕ) : ℝ) * ((cQ m (2 + i) : ℝ) * dR m (n - (2 + i))) / TT m ^ (2 * n) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hp : TT m ^ (2 * n) = TT m ^ (2 * (2 + i)) * TT m ^ (2 * (n - (2 + i))) := by
      rw [← pow_add]; congr 1; omega
    unfold cc dd
    rw [hp]
    field_simp
  rw [Finset.sum_congr rfl key, ← Finset.sum_div]
  unfold dd
  conv_lhs => unfold dR; rw [dQ_rec m n h2 h10]
  unfold fQ
  rw [list_sum_range']
  push_cast
  unfold dR
  rw [div_div, div_div, mul_comm ((n : ℝ))]

theorem cCoef_bounds (m : List ℕ) (r : ℕ) :
    (2 : ℝ) ^ 256 * cc m r - 1 < (cCoef m r : ℝ) ∧ (cCoef m r : ℝ) ≤ 2 ^ 256 * cc m r := by
  have hb : (0 : ℤ) < ((2 * r).factorial : ℤ) * 4 ^ (r * (m.length + 1)) := by positivity
  have h1 := Analysis.fdiv_le (a := one * tanN r * Asum m r) hb
  have h2 := Analysis.lt_fdiv (a := one * tanN r * Asum m r) hb
  have heq : ((one * tanN r * Asum m r : ℤ) : ℝ) / ((((2 * r).factorial : ℤ) * 4 ^ (r * (m.length + 1)) : ℤ) : ℝ) =
      2 ^ 256 * cc m r := by
    unfold cc cQ TT one
    have h4 : (4 : ℝ) ^ (r * (m.length + 1)) = ((2 : ℝ) ^ (m.length + 1)) ^ (2 * r) := by
      rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    push_cast
    rw [h4]
    field_simp
    ring
  unfold cCoef
  rw [heq] at h1 h2
  exact ⟨h2, h1⟩

theorem mul_err {C X : ℤ} {c d : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 128) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hC1 : (2 : ℝ) ^ 256 * c - 1 < C) (hC2 : (C : ℝ) ≤ 2 ^ 256 * c) (hX : |(X : ℝ) - 2 ^ 256 * d| ≤ 16) :
    |((mulF C X : ℤ) : ℝ) - 2 ^ 256 * (c * d)| ≤ 2.25 := by
  have m1 := Analysis.mulF_le C X
  have m2 := Analysis.lt_mulF C X
  have hK : (0 : ℝ) < 2 ^ 256 := by positivity
  set K : ℝ := 2 ^ 256 with hKdef
  set γ : ℝ := K * c - C with hγ
  set ε : ℝ := X - K * d with hε
  have hγ0 : 0 ≤ γ := by rw [hγ]; linarith
  have hγ1 : γ < 1 := by rw [hγ]; linarith
  have hC : (C : ℝ) = K * c - γ := by rw [hγ]; ring
  have hXe : (X : ℝ) = K * d + ε := by rw [hε]; ring
  have e : (C : ℝ) * X / K - K * (c * d) = c * ε - γ * d - γ * ε / K := by
    rw [hC, hXe]; field_simp; ring
  have b1 : |c * ε| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_nonneg hc0]
    calc c * |ε| ≤ (1 / 128) * 16 := by gcongr
      _ = 1 / 8 := by norm_num
  have b2 : |γ * d| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hγ0, abs_of_nonneg hd0]
    nlinarith
  have b3 : |γ * ε / K| ≤ 1 / 8 := by
    rw [abs_div, abs_mul, abs_of_nonneg hγ0, abs_of_pos hK]
    rw [div_le_iff₀ hK]
    have : γ * |ε| ≤ 1 * 16 := by
      apply mul_le_mul hγ1.le hX (abs_nonneg _) (by norm_num)
    have hK16 : (16 : ℝ) ≤ 1 / 8 * K := by rw [hKdef]; norm_num
    linarith
  have key : |(C : ℝ) * X / K - K * (c * d)| ≤ 5 / 4 := by
    rw [e]
    calc |c * ε - γ * d - γ * ε / K| ≤ |c * ε - γ * d| + |γ * ε / K| := abs_sub _ _
      _ ≤ |c * ε| + |γ * d| + |γ * ε / K| := by gcongr; exact abs_sub _ _
      _ ≤ 1 / 8 + 1 + 1 / 8 := by gcongr
      _ = 5 / 4 := by norm_num
  have hmC : |((mulF C X : ℤ) : ℝ) - (C : ℝ) * X / K| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  calc |((mulF C X : ℤ) : ℝ) - K * (c * d)|
      ≤ |((mulF C X : ℤ) : ℝ) - (C : ℝ) * X / K| + |(C : ℝ) * X / K - K * (c * d)| := abs_sub_le _ _ _
    _ ≤ 1 + 5 / 4 := add_le_add hmC key
    _ = 2.25 := by norm_num

theorem dMax_le_one (r : ℕ) : (dMax r : ℝ) ≤ 1 := by
  rcases Nat.lt_or_ge r 11 with h | h
  · interval_cases r <;> norm_num [dMax]
  · have : dMax r = 0 := by
      unfold dMax; rw [List.getD_eq_default]; simp; omega
    rw [this]; norm_num

theorem dMax_le_small (r : ℕ) (hr : 2 ≤ r) : (dMax r : ℝ) ≤ 1 / 128 := by
  rcases Nat.lt_or_ge r 11 with h | h
  · interval_cases r <;> norm_num [dMax]
  · have : dMax r = 0 := by
      unfold dMax; rw [List.getD_eq_default]; simp; omega
    rw [this]; norm_num

theorem sum_two_add_le (n : ℕ) (h2 : 2 ≤ n) (h10 : n ≤ 10) :
    2.25 * (∑ i ∈ Finset.range (n - 1), ((2 + i : ℕ) : ℝ)) / n + 1 ≤ 16 := by
  interval_cases n <;> norm_num [Finset.sum_range_succ]

theorem dErr : DErr := by
  intro m hm
  have hT := TT_pos m
  have hdd : ∀ r, 0 ≤ dd m r ∧ dd m r ≤ dMax r := by
    intro r
    have hp : 0 < TT m ^ (2 * r) := pow_pos hT _
    unfold dd
    refine ⟨div_nonneg (hm r).1 hp.le, ?_⟩
    rw [div_le_iff₀ hp]; exact (hm r).2
  have hd0 : dd m 0 = 1 := by unfold dd; rw [(dHead m).2.2.1]; simp
  have hcc0 : ∀ r, 0 ≤ cc m r := by
    intro r
    unfold cc cQ
    apply div_nonneg _ (pow_pos hT _).le
    have := WAll.Asum_nonneg m r
    push_cast
    apply div_nonneg (mul_nonneg (by positivity) (by exact_mod_cast this)) (by positivity)
  have hccle : ∀ r, 2 ≤ r → r ≤ 10 → cc m r ≤ dd m r := by
    intro r h2 h10
    rw [dd_rec m r h2 h10]
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
    have hmem : r - 2 ∈ Finset.range (r - 1) := by rw [Finset.mem_range]; omega
    have hterm : ((2 + (r - 2) : ℕ) : ℝ) * (cc m (2 + (r - 2)) * dd m (r - (2 + (r - 2)))) = cc m r * r := by
      rw [show 2 + (r - 2) = r by omega, Nat.sub_self, hd0]; ring
    rw [← hterm]
    apply Finset.single_le_sum (f := fun i => ((2 + i : ℕ) : ℝ) * (cc m (2 + i) * dd m (r - (2 + i)))) _ hmem
    intro i _
    exact mul_nonneg (by positivity) (mul_nonneg (hcc0 _) (hdd _).1)
  suffices H : ∀ n, n ≤ 10 → |(((dList m).getD n 0 : ℤ) : ℝ) - 2 ^ 256 * dd m n| ≤ 16 by
    intro r hr; exact H r hr
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h10
  rcases Nat.lt_or_ge n 2 with hn | h2
  · interval_cases n
    · rw [(dHead m).1, hd0]; norm_num [one]
    · rw [(dHead m).2.1]; unfold dd; rw [(dHead m).2.2.2]; simp
  · rw [dList_rec m n h2 h10]
    unfold fL
    rw [list_sum_range']
    set S : ℤ := ∑ i ∈ Finset.range (n - 1),
      ((2 + i : ℕ) : ℤ) * mulF (cCoef m (2 + i)) ((dList m).getD (n - (2 + i)) 0) with hSdef
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hS : |(S : ℝ) - 2 ^ 256 * (n * dd m n)| ≤ 2.25 * ∑ i ∈ Finset.range (n - 1), ((2 + i : ℕ) : ℝ) := by
      have hrec : (n : ℝ) * dd m n =
          ∑ i ∈ Finset.range (n - 1), ((2 + i : ℕ) : ℝ) * (cc m (2 + i) * dd m (n - (2 + i))) := by
        rw [dd_rec m n h2 h10]; field_simp
      rw [hrec, hSdef, Finset.mul_sum]
      push_cast
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [Finset.mem_range] at hi
      have hr2 : 2 ≤ 2 + i := by omega
      have hr10 : 2 + i ≤ 10 := by omega
      have hcb := cCoef_bounds m (2 + i)
      have hcs : cc m (2 + i) ≤ 1 / 128 :=
        (hccle _ hr2 hr10).trans ((hdd _).2.trans (dMax_le_small _ hr2))
      have hIH := ih (n - (2 + i)) (by omega) (by omega)
      have hme := mul_err (hcc0 _) hcs (hdd _).1 ((hdd _).2.trans (dMax_le_one _)) hcb.1 hcb.2 hIH
      have e : (2 + (i : ℝ)) * ((mulF (cCoef m (2 + i)) ((dList m).getD (n - (2 + i)) 0) : ℤ) : ℝ) -
          2 ^ 256 * ((2 + (i : ℝ)) * (cc m (2 + i) * dd m (n - (2 + i)))) =
          (2 + (i : ℝ)) * (((mulF (cCoef m (2 + i)) ((dList m).getD (n - (2 + i)) 0) : ℤ) : ℝ) -
            2 ^ 256 * (cc m (2 + i) * dd m (n - (2 + i)))) := by ring
      rw [e, abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [abs_nonneg (((mulF (cCoef m (2 + i)) ((dList m).getD (n - (2 + i)) 0) : ℤ) : ℝ) -
            2 ^ 256 * (cc m (2 + i) * dd m (n - (2 + i))))]
    have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (show 0 < n by omega)
    have f1 := Analysis.fdiv_le (a := S) hnZ
    have f2 := Analysis.lt_fdiv (a := S) hnZ
    push_cast at f1 f2
    have hfin := sum_two_add_le n h2 h10
    have hdiv : |(S : ℝ) / n - 2 ^ 256 * dd m n| ≤
        2.25 * (∑ i ∈ Finset.range (n - 1), ((2 + i : ℕ) : ℝ)) / n := by
      have : (S : ℝ) / n - 2 ^ 256 * dd m n = ((S : ℝ) - 2 ^ 256 * (n * dd m n)) / n := by
        field_simp
      rw [this, abs_div, abs_of_pos hnpos]
      exact div_le_div_of_nonneg_right hS hnpos.le
    have hx : |((Int.fdiv S (n : ℤ) : ℤ) : ℝ) - (S : ℝ) / n| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    calc |((Int.fdiv S (n : ℤ) : ℤ) : ℝ) - 2 ^ 256 * dd m n|
        ≤ |((Int.fdiv S (n : ℤ) : ℤ) : ℝ) - (S : ℝ) / n| + |(S : ℝ) / n - 2 ^ 256 * dd m n| := abs_sub_le _ _ _
      _ ≤ 1 + 2.25 * (∑ i ∈ Finset.range (n - 1), ((2 + i : ℕ) : ℝ)) / n := add_le_add hx hdiv
      _ ≤ 16 := by linarith

end Rime.Lemmas.Sampler.S.Fix
