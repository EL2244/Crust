import Rime.Proof.Lemmas.Sampler.Analysis2
import Rime.Proof.Lemmas.Sampler.SFixS
import Rime.Proof.Lemmas.Sampler.SFixStmt

open scoped BigOperators

namespace Rime.Lemmas.Sampler.S.Fix
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S Rime.Lemmas.Sampler.Analysis

def hseq (w : ℤ) (g : ℕ) : ℕ → ℤ
  | 0 => one
  | 1 => (g : ℤ) * w
  | n + 2 => mulF ((g : ℤ) * hseq w g (n + 1) - ((n + 1 : ℕ) : ℤ) * hseq w g n) w

def sterm (w : ℤ) (d : List ℤ) (g : ℕ) (n : ℕ) : ℤ :=
  if n % 2 = 1 then (-1) ^ ((n + 1) / 2) * mulF (d.getD ((n + 1) / 2) 0) (hseq w g (n + 1)) else 0

theorem sHerm_fold (w : ℤ) (d : List ℤ) (g : ℕ) : ∀ k : ℕ,
    (List.range' 1 k).foldl (fun (st : ℤ × ℤ × ℤ) (n : ℕ) =>
      let h2 := mulF ((g : ℤ) * st.2.1 - (n : ℤ) * st.1) w
      (st.2.1, h2, if n % 2 = 1 then st.2.2 + (-1) ^ ((n + 1) / 2) * mulF (d.getD ((n + 1) / 2) 0) h2
        else st.2.2)) (one, (g : ℤ) * w, one) =
      (hseq w g k, hseq w g (k + 1), one + ((List.range' 1 k).map (sterm w d g)).sum)
  | 0 => by simp [hseq]
  | k + 1 => by
    rw [List.range'_concat, List.foldl_append, sHerm_fold w d g k]
    simp only [List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero]
    have hh : hseq w g (k + 2) = mulF ((g : ℤ) * hseq w g (k + 1) - ((1 + 1 * k : ℕ) : ℤ) * hseq w g k) w := by
      rw [hseq]; congr 3; push_cast; ring
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact hh.symm
    · simp only [sterm]
      rw [show 1 + 1 * k + 1 = k + 2 by ring, ← hh]
      split_ifs <;> ring

theorem sHerm_eq (w : ℤ) (d : List ℤ) (g : ℕ) :
    sHerm w d g = one + ((List.range' 1 19).map (sterm w d g)).sum := by
  unfold sHerm
  rw [sHerm_fold w d g 19]

theorem abs_psi_le_22 {v : ℝ} {g : ℕ} (hv : 123 ≤ v) (hg : (g : ℝ) ≤ 1.09 * v) (n : ℕ) (hn : n ≤ 21) :
    |psi v (g : ℝ) n| ≤ 22 := by
  have hv0 : 0 < v := by linarith
  have h1 := abs_psi_le hv0 (le_of_eq (abs_of_nonneg (Nat.cast_nonneg g))) n
  have h2 := (psiM_le_Pq (κ := 109 / 100) (β := 1 / 123) hv0 (Nat.cast_nonneg g) zero_le_one (by norm_num)
    (by norm_num) (by push_cast; linarith) (by push_cast; linarith) n).1
  rw [one_pow, one_mul] at h2
  have h3 : ∀ n ≤ 21, Pq (109 / 100) (1 / 123) n ≤ 22 := by decide +kernel
  have h4 : (Pq (109 / 100) (1 / 123) n : ℝ) ≤ 22 := by exact_mod_cast h3 n hn
  linarith

theorem hseq_err {w : ℤ} {g : ℕ} {v : ℝ} (hv : 123 ≤ v) (hw : |(w : ℝ) - 2 ^ 256 / v| ≤ 1)
    (hg : (g : ℝ) ≤ 1.09 * v) (hv2 : v ≤ 496) : ∀ n, n + 1 ≤ 20 →
    |((hseq w g n : ℤ) : ℝ) - 2 ^ 256 * psi v g n| ≤ 2 ^ 14 * 2 ^ n ∧
      |((hseq w g (n + 1) : ℤ) : ℝ) - 2 ^ 256 * psi v g (n + 1)| ≤ 2 ^ 14 * 2 ^ (n + 1)
  | 0, _ => by
    have hv0 : 0 < v := by linarith
    refine ⟨?_, ?_⟩
    · show |((one : ℤ) : ℝ) - 2 ^ 256 * 1| ≤ 2 ^ 14 * 2 ^ 0
      unfold one; push_cast; norm_num
    rw [show psi v (g : ℝ) (0 + 1) = (g : ℝ) / v from rfl, show hseq w g (0 + 1) = (g : ℤ) * w from rfl]
    push_cast
    have e : (g : ℝ) * w - 2 ^ 256 * ((g : ℝ) / v) = g * ((w : ℝ) - 2 ^ 256 / v) := by field_simp
    rw [e, abs_mul, abs_of_nonneg (Nat.cast_nonneg g)]
    calc (g : ℝ) * |(w : ℝ) - 2 ^ 256 / v| ≤ 1.09 * 496 * 1 := by
          gcongr; linarith
      _ ≤ 2 ^ 14 * 2 ^ (0 + 1) := by norm_num
  | n + 1, hn => by
    obtain ⟨ih0, ih1⟩ := hseq_err hv hw hg hv2 n (by omega)
    refine ⟨ih1, ?_⟩
    have hv0 : 0 < v := by linarith
    have hK : (0 : ℝ) < 2 ^ 256 := by positivity
    rw [show n + 1 + 1 = n + 2 by ring]
    set a : ℤ := (g : ℤ) * hseq w g (n + 1) - ((n + 1 : ℕ) : ℤ) * hseq w g n with ha
    set A : ℝ := 2 ^ 256 * ((g : ℝ) * psi v g (n + 1) - ((n : ℝ) + 1) * psi v g n) with hA
    have hx : hseq w g (n + 2) = mulF a w := rfl
    have hpsi : 2 ^ 256 * psi v g (n + 2) = A / v := by
      rw [psi_succ_succ, hA]; field_simp
    rw [hx, hpsi]
    have m1 := mulF_le a w
    have m2 := lt_mulF a w
    have haA : |(a : ℝ) - A| ≤ g * (2 ^ 14 * 2 ^ (n + 1)) + ((n : ℝ) + 1) * (2 ^ 14 * 2 ^ n) := by
      have e : (a : ℝ) - A = g * (((hseq w g (n + 1) : ℤ) : ℝ) - 2 ^ 256 * psi v g (n + 1)) -
          ((n : ℝ) + 1) * (((hseq w g n : ℤ) : ℝ) - 2 ^ 256 * psi v g n) := by
        rw [ha, hA]; push_cast; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg g), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      gcongr
    have hAb : |A| ≤ 2 ^ 256 * (1.09 * v * 22 + 21 * 22) := by
      rw [hA, abs_mul, abs_of_pos hK]
      gcongr
      have p1 := abs_psi_le_22 hv hg (n + 1) (by omega)
      have p0 := abs_psi_le_22 hv hg n (by omega)
      have hn21 : (n : ℝ) + 1 ≤ 21 := by
        have : n + 1 ≤ 21 := by omega
        exact_mod_cast this
      calc |(g : ℝ) * psi v g (n + 1) - ((n : ℝ) + 1) * psi v g n|
          ≤ |(g : ℝ) * psi v g (n + 1)| + |((n : ℝ) + 1) * psi v g n| := abs_sub _ _
        _ = g * |psi v g (n + 1)| + ((n : ℝ) + 1) * |psi v g n| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg g), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
        _ ≤ 1.09 * v * 22 + 21 * 22 := by
            gcongr
    have hwv : |(w : ℝ) / 2 ^ 256 - 1 / v| ≤ 1 / 2 ^ 256 := by
      have e : (w : ℝ) / 2 ^ 256 - 1 / v = ((w : ℝ) - 2 ^ 256 / v) / 2 ^ 256 := by field_simp
      rw [e, abs_div, abs_of_pos hK]
      exact div_le_div_of_nonneg_right hw hK.le
    have hw0 : 0 ≤ (w : ℝ) / 2 ^ 256 := by
      have : (2 : ℝ) ^ 256 / v - 1 ≤ w := by rw [abs_le] at hw; linarith
      have h2 : (1 : ℝ) ≤ 2 ^ 256 / v := by rw [le_div_iff₀ hv0]; nlinarith
      exact div_nonneg (by linarith) hK.le
    have hw1 : (w : ℝ) / 2 ^ 256 ≤ 1 / v + 1 / 2 ^ 256 := by rw [abs_le] at hwv; linarith
    have key : |(a : ℝ) * w / 2 ^ 256 - A / v| ≤
        |(a : ℝ) - A| * ((w : ℝ) / 2 ^ 256) + |A| * |(w : ℝ) / 2 ^ 256 - 1 / v| := by
      have e : (a : ℝ) * w / 2 ^ 256 - A / v = ((a : ℝ) - A) * ((w : ℝ) / 2 ^ 256) + A * ((w : ℝ) / 2 ^ 256 - 1 / v) := by
        field_simp; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hw0]
    have hgv : (g : ℝ) * (1 / v + 1 / 2 ^ 256) ≤ 1.1 := by
      have : (g : ℝ) / v ≤ 1.09 := by rw [div_le_iff₀ hv0]; linarith
      have hg2 : (g : ℝ) ≤ 541 := by linarith
      have : (g : ℝ) / 2 ^ 256 ≤ 1 / 100 := by rw [div_le_iff₀ hK]; nlinarith
      calc (g : ℝ) * (1 / v + 1 / 2 ^ 256) = g / v + g / 2 ^ 256 := by ring
        _ ≤ 1.1 := by linarith
    have hnv : ((n : ℝ) + 1) * (1 / v + 1 / 2 ^ 256) ≤ 1 / 5 := by
      have hn21 : (n : ℝ) + 1 ≤ 21 := by
        have : n + 1 ≤ 21 := by omega
        exact_mod_cast this
      have : 1 / v ≤ 1 / 123 := by gcongr
      have : (1 : ℝ) / 2 ^ 256 ≤ 1 / 10000 := by rw [div_le_div_iff₀ hK (by norm_num)]; norm_num
      nlinarith
    have T1 : |(a : ℝ) - A| * ((w : ℝ) / 2 ^ 256) ≤ 2 ^ 14 * 2 ^ (n + 1) * 1.1 + 2 ^ 14 * 2 ^ n * (1 / 5) := by
      calc |(a : ℝ) - A| * ((w : ℝ) / 2 ^ 256)
          ≤ (g * (2 ^ 14 * 2 ^ (n + 1)) + ((n : ℝ) + 1) * (2 ^ 14 * 2 ^ n)) * (1 / v + 1 / 2 ^ 256) := by
            gcongr
        _ = 2 ^ 14 * 2 ^ (n + 1) * ((g : ℝ) * (1 / v + 1 / 2 ^ 256)) +
            2 ^ 14 * 2 ^ n * (((n : ℝ) + 1) * (1 / v + 1 / 2 ^ 256)) := by ring
        _ ≤ 2 ^ 14 * 2 ^ (n + 1) * 1.1 + 2 ^ 14 * 2 ^ n * (1 / 5) := by gcongr
    have T2 : |A| * |(w : ℝ) / 2 ^ 256 - 1 / v| ≤ 1.09 * 496 * 22 + 21 * 22 := by
      calc |A| * |(w : ℝ) / 2 ^ 256 - 1 / v| ≤ (2 ^ 256 * (1.09 * v * 22 + 21 * 22)) * (1 / 2 ^ 256) := by
            gcongr
        _ = 1.09 * v * 22 + 21 * 22 := by field_simp
        _ ≤ 1.09 * 496 * 22 + 21 * 22 := by gcongr
    have hpow : (2 : ℝ) ^ 14 * 2 ^ (n + 1) * 1.1 + 2 ^ 14 * 2 ^ n * (1 / 5) + (1.09 * 496 * 22 + 21 * 22) + 1 ≤
        2 ^ 14 * 2 ^ (n + 2) := by
      have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      rw [show (2 : ℝ) ^ (n + 2) = 4 * 2 ^ n by ring, show (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n by ring]
      nlinarith
    rw [abs_le] at key ⊢
    constructor <;> nlinarith

theorem hseq_err' {w : ℤ} {g : ℕ} {v : ℝ} (hv : 123 ≤ v) (hw : |(w : ℝ) - 2 ^ 256 / v| ≤ 1)
    (hg : (g : ℝ) ≤ 1.09 * v) (hv2 : v ≤ 496) (n : ℕ) (hn : n ≤ 20) :
    |((hseq w g n : ℤ) : ℝ) - 2 ^ 256 * psi v g n| ≤ 2 ^ 14 * 2 ^ n := by
  rcases n with _ | k
  · exact (hseq_err hv hw hg hv2 0 (by omega)).1
  · exact (hseq_err hv hw hg hv2 k (by omega)).2

theorem term_err {w : ℤ} {d : List ℤ} {g : ℕ} {v : ℝ} {dr : ℕ → ℝ} (hv : 123 ≤ v) (hv2 : v ≤ 496)
    (hw : |(w : ℝ) - 2 ^ 256 / v| ≤ 1) (hg : (g : ℝ) ≤ 1.09 * v)
    (hd : ∀ r ≤ 10, |((d.getD r 0 : ℤ) : ℝ) - 2 ^ 256 * dr r| ≤ 16) (hdr : ∀ r, 0 ≤ dr r ∧ dr r ≤ (dMax r : ℝ))
    (r : ℕ) (hr : r ≤ 10) :
    |((mulF (d.getD r 0) (hseq w g (2 * r)) : ℤ) : ℝ) - 2 ^ 256 * (dr r * psi v g (2 * r))| ≤ 2 ^ 35 := by
  have hK : (0 : ℝ) < 2 ^ 256 := by positivity
  have hE := hseq_err' hv hw hg hv2 (2 * r) (by omega)
  have hP := abs_psi_le_22 hv hg (2 * r) (by omega)
  have hdm : dr r ≤ 1 := by
    have h1 := (hdr r).2
    have h2 : dMax r ≤ 1 := by
      unfold dMax
      rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;> norm_num
    have h3 : (dMax r : ℝ) ≤ 1 := by exact_mod_cast h2
    linarith
  have hd0 := (hdr r).1
  have m1 := mulF_le (d.getD r 0) (hseq w g (2 * r))
  have m2 := lt_mulF (d.getD r 0) (hseq w g (2 * r))
  set D := ((d.getD r 0 : ℤ) : ℝ)
  set h := ((hseq w g (2 * r) : ℤ) : ℝ)
  set H := psi v g (2 * r)
  have hh : |h| / 2 ^ 256 ≤ 23 := by
    have : |h| ≤ 2 ^ 256 * 22 + 2 ^ 14 * 2 ^ (2 * r) := by
      have e1 : |h| ≤ |2 ^ 256 * H| + |h - 2 ^ 256 * H| := by
        calc |h| = |2 ^ 256 * H + (h - 2 ^ 256 * H)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      rw [abs_mul, abs_of_pos hK] at e1
      nlinarith
    have h2r : (2 : ℝ) ^ 14 * 2 ^ (2 * r) ≤ 2 ^ 256 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_le_iff₀ hK]; nlinarith
  have key : |D * h / 2 ^ 256 - 2 ^ 256 * (dr r * H)| ≤ 16 * 23 + 1 * (2 ^ 14 * 2 ^ (2 * r)) := by
    have e : D * h / 2 ^ 256 - 2 ^ 256 * (dr r * H) = (D - 2 ^ 256 * dr r) * (h / 2 ^ 256) + dr r * (h - 2 ^ 256 * H) := by
      generalize (2 : ℝ) ^ 256 = K at hK ⊢
      have hK' := hK.ne'
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hK, abs_of_nonneg hd0]
    gcongr
    · exact hd r hr
  have h2r : (2 : ℝ) ^ (2 * r) ≤ 2 ^ 20 := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [abs_le] at key ⊢
  constructor <;> nlinarith

theorem real_sum_eq (K v : ℝ) (g : ℕ) (dr : ℕ → ℝ) (hd0 : dr 0 = 1) :
    K * ∑ r ∈ Finset.range 11, (-1) ^ r * dr r * psi v g (2 * r) =
      K + ((List.range' 1 19).map fun n =>
        if n % 2 = 1 then (-1) ^ ((n + 1) / 2) * (K * (dr ((n + 1) / 2) * psi v g (2 * ((n + 1) / 2))))
        else (0 : ℝ)).sum := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.range', List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, hd0, psi_zero, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul,
    ↓reduceIte, Nat.zero_ne_one, add_zero]
  ring

theorem hErr : HErr := by
  intro w d g v dr hv hv2 hw hg hd hdr hd0
  rw [sHerm_eq]
  have hone : ((one : ℤ) : ℝ) = 2 ^ 256 := by unfold one; push_cast; ring
  have hcast : (((one + ((List.range' 1 19).map (sterm w d g)).sum : ℤ)) : ℝ) =
      2 ^ 256 + ((List.range' 1 19).map fun n => ((sterm w d g n : ℤ) : ℝ)).sum := by
    rw [Int.cast_add, Int.cast_list_sum, List.map_map, hone]; rfl
  rw [hcast, real_sum_eq _ v g dr hd0, add_sub_add_left_eq_sub]
  set f : ℕ → ℝ := fun n => if n % 2 = 1 then (-1) ^ ((n + 1) / 2) *
    (2 ^ 256 * (dr ((n + 1) / 2) * psi v g (2 * ((n + 1) / 2)))) else (0 : ℝ) with hf
  have hterm : ∀ n ∈ List.range' 1 19, |((sterm w d g n : ℤ) : ℝ) - f n| ≤ 2 ^ 35 := by
    intro n hn
    rw [List.mem_range'] at hn
    simp only [hf]
    unfold sterm
    split_ifs with hodd
    · obtain ⟨r, hrr⟩ : ∃ r, (n + 1) / 2 = r := ⟨_, rfl⟩
      have hr : r ≤ 10 := by omega
      have hn1 : n + 1 = 2 * r := by omega
      simp only [hrr]
      rw [hn1]
      push_cast
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact term_err hv hv2 hw hg hd hdr r hr
    · simp
  have hlist : ∀ L : List ℕ, (∀ n ∈ L, |((sterm w d g n : ℤ) : ℝ) - f n| ≤ 2 ^ 35) →
      |(L.map fun n => ((sterm w d g n : ℤ) : ℝ)).sum - (L.map f).sum| ≤ L.length * 2 ^ 35 := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a L ih =>
      intro hL
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hL a List.mem_cons_self
      have h2 := ih fun n hn => hL n (List.mem_cons_of_mem _ hn)
      rw [show ∀ x y z t : ℝ, x + y - (z + t) = (x - z) + (y - t) by intros; ring]
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith
  have := hlist _ hterm
  rw [List.length_range'] at this
  calc _ ≤ ((19 : ℕ) : ℝ) * 2 ^ 35 := this
    _ ≤ 2 ^ 40 := by norm_num

end Rime.Lemmas.Sampler.S.Fix
