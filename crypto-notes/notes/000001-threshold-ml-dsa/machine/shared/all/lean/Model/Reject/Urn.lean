import Model.Reject.Kappa
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

namespace UrnAux
open KapAux

noncomputable def aa (ν r : Nat) : ℝ := ((min r ν : Nat) : ℝ) / (ν : ℝ)
noncomputable def ehr (ν : Nat) : Nat → Nat → ℝ
  | 0, r => iv (r = 0)
  | m + 1, r => aa ν r * ehr ν m (r - 1) + (1 - aa ν r) * ehr ν m (r + 1)

variable {ν : Nat}

theorem aa_mul (hν : 0 < ν) (r : Nat) : aa ν r * (ν : ℝ) = ((min r ν : Nat) : ℝ) :=
  Field.div_mul_cancel (Noise.cast_ne hν)
theorem aa_range (hν : 0 < ν) (r : Nat) : 0 ≤ aa ν r ∧ aa ν r ≤ 1 := by
  have e := aa_mul hν r
  have p := Noise.cast_pos (K := ℝ) hν
  have a := Noise.cast_nonneg (K := ℝ) (min r ν)
  have b := Noise.cast_le (K := ℝ) (Nat.min_le_right r ν)
  exact ⟨Noise.le_of_mul_le p (by grind), Noise.le_of_mul_le p (by grind)⟩
theorem aa_zero (ν : Nat) : aa ν 0 = 0 := by rw [aa, Nat.zero_min, Noise.cast_zero, Field.div_eq_mul_inv, Semiring.zero_mul]

theorem ehr_nonneg (hν : 0 < ν) : ∀ m r, 0 ≤ ehr ν m r
  | 0, _ => Noise.iv_nonneg _
  | m + 1, r => by
    have a := aa_range hν r
    have := mul_nonneg' a.1 (ehr_nonneg hν m (r - 1))
    have := mul_nonneg' (show 0 ≤ 1 - aa ν r by grind) (ehr_nonneg hν m (r + 1))
    rw [ehr]; grind

theorem ehr_up (hν : 0 < ν) {m : Nat} (h : ∀ r, ehr ν m (r + 2) ≤ ehr ν m r) (r : Nat) : ehr ν m (r + 1) ≤ ehr ν (m + 1) r := by
  rw [ehr]
  cases r with
  | zero => rw [aa_zero]; grind
  | succ r =>
    have := mul_nonneg' (aa_range hν (r + 1)).1 (show 0 ≤ ehr ν m r - ehr ν m (r + 2) by have := h r; grind)
    rw [Nat.add_sub_cancel, show r + 1 + 1 = r + 2 by omega]; grind

theorem ehr_anti (hν : 0 < ν) : ∀ m r, ehr ν m (r + 2) ≤ ehr ν m r
  | 0, r => by rw [ehr, ehr, iv_false (by omega)]; exact Noise.iv_nonneg _
  | m + 1, r => by
    refine Std.le_trans ?_ (ehr_up hν (ehr_anti hν m) r)
    have a := aa_range hν (r + 2)
    have := mul_nonneg' (show 0 ≤ 1 - aa ν (r + 2) by grind)
      (show 0 ≤ ehr ν m (r + 1) - ehr ν m (r + 1 + 2) by have := ehr_anti hν m (r + 1); grind)
    rw [ehr, show r + 2 - 1 = r + 1 by omega, show r + 2 + 1 = r + 1 + 2 by omega]; grind

theorem ehr_odd (ν : Nat) : ∀ m r, (m + r) % 2 = 1 → ehr ν m r = 0
  | 0, r, h => iv_false (by omega)
  | m + 1, 0, h => by rw [ehr, aa_zero, ehr_odd ν m (0 + 1) (by omega)]; grind
  | m + 1, r + 1, h => by rw [ehr, ehr_odd ν m (r + 1 - 1) (by omega), ehr_odd ν m (r + 1 + 1) (by omega)]; grind

theorem ehr_le (hν : 0 < ν) (m r : Nat) : ehr ν m r ≤ ehr ν (2 * ((m + 1) / 2)) 0 := by
  have key : ∀ t e, ehr ν m (e + 2 * t) ≤ ehr ν m e := fun t e => by
    induction t with
    | zero => exact Std.le_refl _
    | succ t ih => exact Std.le_trans (ehr_anti hν m (e + 2 * t)) ih
  by_cases c : (m + r) % 2 = 1
  · rw [ehr_odd ν m r c]; exact ehr_nonneg hν _ _
  have a := key (r / 2) (r % 2)
  rw [show r % 2 + 2 * (r / 2) = r by omega] at a
  by_cases d : m % 2 = 0
  · rw [show r % 2 = 0 by omega] at a
    rwa [show 2 * ((m + 1) / 2) = m by omega]
  · rw [show r % 2 = 0 + 1 by omega] at a
    rw [show 2 * ((m + 1) / 2) = m + 1 by omega]
    exact Std.le_trans a (ehr_up hν (ehr_anti hν m) 0)

theorem kap_ehr {n k : Nat} {A : Nat → Nat → ℝ} {x : ℝ} (hA : Orth n k A) (hx : Rows n k A x) (hν : 0 < ν)
    (hxν : x * (ν : ℝ) ≤ 1) (m : Nat) : KapAt n k A m (ehr ν m) := by
  induction m with
  | zero => exact kap_zero n k A
  | succ m ih =>
    refine ih.step hA hx (ehr_nonneg hν m) (ehr_up hν (ehr_anti hν m)) (fun r => ?_)
    have e := aa_mul hν (r + 1)
    have p := Noise.cast_pos (K := ℝ) hν
    rw [ehr, Nat.add_sub_cancel, show r + 1 + 1 = r + 2 by omega]
    by_cases c : r + 1 ≤ ν
    · left
      rw [Nat.min_eq_left c, Noise.cast_add, Noise.cast_one] at e
      have r0 := Noise.cast_nonneg (K := ℝ) r
      have a := mul_le_left (show (0 : ℝ) ≤ (r : ℝ) + 1 by grind) hxν
      have b : ((r : ℝ) + 1) * x ≤ aa ν (r + 1) := Noise.le_of_mul_le p (by grind)
      have d := mul_le_right (show 0 ≤ ehr ν m r - ehr ν m (r + 2) by have := ehr_anti hν m r; grind) b
      grind
    · right
      rw [Nat.min_eq_right (by omega)] at e
      have : aa ν (r + 1) = 1 := by
        have a : (ν : ℝ) * aa ν (r + 1) ≤ (ν : ℝ) * 1 := by grind
        have b : (ν : ℝ) * 1 ≤ (ν : ℝ) * aa ν (r + 1) := by grind
        have := Noise.le_of_mul_le p a; have := Noise.le_of_mul_le p b; grind
      rw [this]; grind

theorem nsum_le {n : Nat} {π : Nat → Nat} (h : ∀ i, π i ≤ 1) : sumTo n π ≤ n := by
  induction n with
  | zero => rw [nsum_zero]; omega
  | succ n ih => rw [nsum_succ]; have := h n; omega

theorem count_par (hν : 0 < ν) (m : Nat) : ∀ π : Nat → Nat, (∀ i, π i ≤ 1) →
    sumVec ν m (parI ν π) = (ν : ℝ) ^ m * ehr ν m (ones ν π) := by
  induction m with
  | zero =>
    intro π _
    rw [sumVec_zero, Semiring.pow_zero, Semiring.one_mul, ehr]
    by_cases h : ones ν π = 0
    · rw [iv_true h, parI, prodTo_congr (g := fun _ => 1) (fun i hi => iv_true (by
        have := nsum_term hi π; unfold ones at h; simp; omega)), prodTo_one]
    · have a := parI_nil ν π
      rw [iv_false h] at a ⊢
      rcases parI_01 ν π [] with e | e <;> rw [e] at a ⊢ <;> grind
  | succ m ih =>
    intro π hπ
    have e : sumVec ν (m + 1) (parI ν π) = sumTo ν (fun i => (ν : ℝ) ^ m * ehr ν m (ones ν π + 1)
        + (ν : ℝ) ^ m * (ehr ν m (ones ν π - 1) - ehr ν m (ones ν π + 1)) * ((π i : Nat) : ℝ)) := by
      rw [sumVec_succ]
      apply sumTo_congr; intro i hi
      have hi1 := hπ i
      rw [sumVec_congr (G := parI ν (upd π i (1 - π i))) (fun w _ _ => parI_cons hi π hi1 w), ih _ (fun j => by
        by_cases e : j = i
        · subst e; rw [upd_self]; omega
        · rw [upd_ne _ _ e]; exact hπ j)]
      have u := nsum_upd hi π (1 - π i)
      by_cases c : π i = 0
      · rw [show ones ν (upd π i (1 - π i)) = ones ν π + 1 by unfold ones; omega, c, Noise.cast_zero]; grind
      · rw [show ones ν (upd π i (1 - π i)) = ones ν π - 1 by unfold ones; omega, show π i = 1 by omega, Noise.cast_one]
        grind
    have a := aa_mul hν (ones ν π)
    rw [Nat.min_eq_left (show ones ν π ≤ ν from nsum_le hπ)] at a
    rw [e, sumTo_add, sumTo_const, sumTo_mul_left, ← cast_nsum, ehr, Semiring.pow_succ]
    show _ + _ * ((ones ν π : Nat) : ℝ) = _
    rw [← a]; grind

theorem count_even (hν : 0 < ν) (m : Nat) : sumVec ν m (evenI ν) = (ν : ℝ) ^ m * ehr ν m 0 := by
  have := count_par hν m (fun _ => 0) (fun _ => by omega)
  rwa [ones, nsum_const, Nat.mul_zero] at this

theorem even_le (n j : Nat) : sumVec n (2 * j) (evenI n) ≤ (dfact j : ℝ) * (n : ℝ) ^ j := by
  induction j with
  | zero => rw [Nat.mul_zero, sumVec_zero, dfact, Noise.cast_one, Semiring.pow_zero]
            rcases parI_01 n (fun _ => 0) [] with e | e <;> rw [evenI, e] <;> grind
  | succ j ih =>
    have j0 := Noise.cast_nonneg (K := ℝ) j
    have a : sumVec n (2 * (j + 1)) (evenI n) ≤ sumTo n (fun _ => (2 * (j : ℝ) + 1) * ((dfact j : ℝ) * (n : ℝ) ^ j)) := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, sumVec_succ]
      apply sumTo_le; intro i hi
      have s : Sym (fun w => evenI n (w.erase i)) := fun _ _ e => sym_parI n _ _ _ (e.erase i)
      have c := sum_count hi (2 * j) s
      simp only [List.erase_cons_head] at c
      rw [Noise.cast_mul, Noise.cast_lit 2] at c
      refine Std.le_trans (sumVec_mono (fun w _ _ => evenI_cons_le hi w)) ?_
      rw [c]
      exact mul_le_left (by grind) ih
    rw [sumTo_const] at a
    rw [dfact, Noise.cast_mul, Noise.cast_add, Noise.cast_mul, Noise.cast_one, Noise.cast_lit 2, Semiring.pow_succ]
    grind

theorem pow_words (n : Nat) (a : Nat → ℝ) (m : Nat) :
    sumTo n a ^ m = sumVec n m (fun w => prodTo n (fun i => a i ^ w.count i)) := by
  induction m with
  | zero =>
    rw [Semiring.pow_zero, sumVec_zero]
    simp only [List.count_nil, Semiring.pow_zero, prodTo_one]
  | succ m ih =>
    rw [Semiring.pow_succ, ih, sumVec_succ, ← sumTo_mul_left]
    apply sumTo_congr; intro i hi
    rw [CommSemiring.mul_comm, ← sumVec_mul_left]
    apply sumVec_congr; intro w _ _
    rw [prodTo_upd hi (fun j => a j ^ w.count j), prodTo_upd hi (fun j => a j ^ (i :: w).count j), List.count_cons_self,
      Semiring.pow_succ]
    have : upd (fun j => a j ^ (i :: w).count j) i 1 = upd (fun j => a j ^ w.count j) i 1 := by
      funext j
      by_cases e : j = i
      · subst e; rw [upd_self, upd_self]
      · rw [upd_ne _ _ e, upd_ne _ _ e, List.count_cons_of_ne (Ne.symm e)]
    rw [this]; grind

theorem ch_big : ∀ n k, n < k → choose n k = 0
  | _, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by rw [choose, ch_big n k (by omega), ch_big n (k + 1) (by omega)]
theorem ch_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl
theorem ch_step : ∀ n k, choose n (k + 1) * (k + 1) = choose n k * (n - k)
  | 0, k => by rw [choose, Nat.zero_mul, Nat.zero_sub, Nat.mul_zero]
  | n + 1, 0 => by
    have := ch_step n 0
    rw [ch_zero] at this
    rw [show choose (n + 1) (0 + 1) = choose n 0 + choose n (0 + 1) from rfl, ch_zero, ch_zero]; omega
  | n + 1, k + 1 => by
    have a := ch_step n (k + 1)
    have b := ch_step n k
    rw [choose, choose, show n + 1 - (k + 1) = n - k by omega]
    by_cases c : k + 1 ≤ n
    · obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
      rw [show k + 1 + d - (k + 1) = d by omega] at a
      rw [show k + 1 + d - k = d + 1 by omega] at b ⊢
      grind
    · rw [ch_big n (k + 1) (by omega), ch_big n (k + 1 + 1) (by omega), show n - k = 0 by omega]; omega

theorem sgnE_sum (n : Nat) : ∀ g : ℝ → ℝ, sgnE n (fun o => g (sumTo n (fun i => ((o i : Int) : ℝ)))) * 2 ^ n
    = sumTo (n + 1) (fun i => (choose n i : ℝ) * g ((n : ℝ) - 2 * (i : ℝ))) := by
  induction n with
  | zero =>
    intro g
    rw [sumTo_succ, sumTo_zero, choose, Noise.cast_one, Noise.cast_zero, Semiring.pow_zero]
    simp only [sumTo_zero]
    rw [(mean_sgnE 0).const, show (0 : ℝ) - 2 * 0 = 0 by grind]; grind
  | succ n ih =>
    intro g
    have e : sgnE (n + 1) (fun o => g (sumTo (n + 1) (fun i => ((o i : Int) : ℝ))))
        = sgnE n (fun o => (fun S => (g (S + 1) + g (S - 1)) / 2) (sumTo n (fun i => ((o i : Int) : ℝ)))) := by
      rw [sgnE, vecE_snoc, sgnE]
      congr 1; funext x
      have s : ∀ a : Int, sumTo (n + 1) (fun i => ((upd x n a i : Int) : ℝ)) = sumTo n (fun i => ((x i : Int) : ℝ)) + (a : ℝ) :=
        fun a => by rw [sumTo_succ, upd_self, sumTo_congr (fun i hi => by rw [upd_ne x a (show i ≠ n by omega)])]
      simp only [sgnR, s]
      rw [Ring.intCast_one, Ring.intCast_neg, Ring.intCast_one, ← Ring.sub_eq_add_neg]
    have h := ih (fun S => (g (S + 1) + g (S - 1)) / 2)
    rw [e, Semiring.pow_succ, ← Semiring.mul_assoc, h, sumTo_succ' (n + 1), ch_zero]
    have a : sumTo (n + 1) (fun i => (choose n i : ℝ) * ((g ((n : ℝ) - 2 * (i : ℝ) + 1) + g ((n : ℝ) - 2 * (i : ℝ) - 1)) / 2)) * 2
        = sumTo (n + 1) (fun i => (choose n i : ℝ) * g ((n : ℝ) - 2 * (i : ℝ) + 1))
          + sumTo (n + 1) (fun i => (choose n i : ℝ) * g ((n : ℝ) - 2 * (i : ℝ) - 1)) := by
      rw [← sumTo_mul_right, ← sumTo_add]; exact sumTo_congr (fun _ _ => by grind)
    have b : sumTo (n + 1) (fun i => (choose n i : ℝ) * g ((n : ℝ) - 2 * (i : ℝ) + 1))
        = g ((n : ℝ) + 1) + sumTo (n + 1) (fun i => (choose n (i + 1) : ℝ) * g ((n : ℝ) - 2 * (i : ℝ) - 1)) := by
      rw [sumTo_succ' n, sumTo_succ n (fun i => (choose n (i + 1) : ℝ) * g ((n : ℝ) - 2 * (i : ℝ) - 1)),
        ch_big n (n + 1) (by omega), ch_zero, Noise.cast_zero, Noise.cast_one,
        show (n : ℝ) - 2 * 0 + 1 = (n : ℝ) + 1 by grind,
        sumTo_congr (g := fun i => (choose n (i + 1) : ℝ) * g ((n : ℝ) - 2 * (i : ℝ) - 1)) (fun i _ => by
          rw [Noise.cast_add i 1, Noise.cast_one, show (n : ℝ) - 2 * ((i : ℝ) + 1) + 1 = (n : ℝ) - 2 * (i : ℝ) - 1 by grind])]
      grind
    have c : sumTo (n + 1) (fun i => (choose (n + 1) (i + 1) : ℝ) * g (((n + 1 : Nat) : ℝ) - 2 * ((i + 1 : Nat) : ℝ)))
        = sumTo (n + 1) (fun i => (choose n i : ℝ) * g ((n : ℝ) - 2 * (i : ℝ) - 1))
          + sumTo (n + 1) (fun i => (choose n (i + 1) : ℝ) * g ((n : ℝ) - 2 * (i : ℝ) - 1)) := by
      rw [← sumTo_add]
      apply sumTo_congr; intro i _
      rw [choose, Noise.cast_add, Noise.cast_add n 1, Noise.cast_add i 1, Noise.cast_one,
        show (n : ℝ) + 1 - 2 * ((i : ℝ) + 1) = (n : ℝ) - 2 * (i : ℝ) - 1 by grind]
      grind
    rw [a, b, c, Noise.cast_one, Noise.cast_zero, Noise.cast_add n 1, Noise.cast_one,
      show (n : ℝ) + 1 - 2 * 0 = (n : ℝ) + 1 by grind]
    grind

end UrnAux
open UrnAux

def urnGo (ν j : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | t + 1, i, c => c * (ν - 2 * i + (2 * i - ν)) ^ (2 * j) + urnGo ν j t (i + 1) (c * (ν - i) / (i + 1))
def urnN (ν j : Nat) : Nat := urnGo ν j (ν + 1) 0 1

theorem urnGo_eq (ν j : Nat) : ∀ t i, ((urnGo ν j t i (choose ν i) : Nat) : ℝ)
    = sumTo t (fun l => (choose ν (i + l) : ℝ) * ((ν : ℝ) - 2 * ((i + l : Nat) : ℝ)) ^ (2 * j))
  | 0, _ => by rw [urnGo, sumTo_zero, Noise.cast_zero]
  | t + 1, i => by
    have e : choose ν i * (ν - i) / (i + 1) = choose ν (i + 1) := by
      rw [← ch_step, Nat.mul_div_cancel _ (by omega)]
    have d : ((ν - 2 * i + (2 * i - ν) : Nat) : ℝ) ^ (2 * j) = ((ν : ℝ) - 2 * (i : ℝ)) ^ (2 * j) := by
      rw [Noise.pow_mul', Noise.pow_mul']
      congr 1
      by_cases c : 2 * i ≤ ν
      · rw [show ν - 2 * i + (2 * i - ν) = ν - 2 * i by omega, Noise.cast_sub c, Noise.cast_mul, Noise.cast_lit 2]
      · rw [show ν - 2 * i + (2 * i - ν) = 2 * i - ν by omega, Noise.cast_sub (by omega), Noise.cast_mul, Noise.cast_lit 2]
        grind
    rw [urnGo, e, Noise.cast_add, urnGo_eq ν j t (i + 1), sumTo_succ', Noise.cast_mul, Semiring.natCast_pow, d, Nat.add_zero]
    congr 1
    exact sumTo_congr (fun l _ => by rw [show i + 1 + l = i + (l + 1) by omega])

theorem ehr_urn {ν : Nat} (hν : 0 < ν) (j : Nat) :
    ehr ν (2 * j) 0 * ((2 ^ ν * ν ^ (2 * j) : Nat) : ℝ) = ((urnN ν j : Nat) : ℝ) := by
  have a := urnGo_eq ν j (ν + 1) 0
  rw [ch_zero] at a
  simp only [Nat.zero_add] at a
  have b := sgnE_sum ν (fun S => S ^ (2 * j))
  simp only [pow_words] at b
  rw [lin_sumVec (mean_sgnE ν).toLinExp, sumVec_congr (G := evenI ν) (fun w _ _ => sgnE_count ν w), count_even hν] at b
  rw [urnN, a, ← b, Noise.cast_mul, Semiring.natCast_pow, Semiring.natCast_pow, Noise.cast_lit 2]
  grind

theorem ehr_gauss {ν : Nat} (hν : 0 < ν) (j : Nat) : ehr ν (2 * j) 0 ≤ ((dfact j : Nat) : ℝ) / ((ν ^ j : Nat) : ℝ) := by
  have a := even_le ν j
  rw [count_even hν, show 2 * j = j + j by omega, Semiring.pow_add] at a
  have p := Noise.pow_pos' (Noise.cast_pos (K := ℝ) hν) j
  rw [Semiring.natCast_pow, show 2 * j = j + j by omega]
  generalize (ν : ℝ) ^ j = z at *
  have q : (dfact j : ℝ) / z * z = (dfact j : ℝ) := Field.div_mul_cancel (by grind)
  apply Noise.le_of_mul_le (mul_pos' p p)
  generalize (dfact j : ℝ) / z = u at *
  rw [← q] at a; grind

variable {n k : Nat} {A : Nat → Nat → ℝ} {x : ℝ}

theorem KapAt.from (hA : Orth n k A) {B : ℝ} {m m' : Nat} (h : KapAt n k A m (fun _ => B)) (hm : m ≤ m') :
    KapAt n k A m' (fun _ => B) := by
  have := h.const hA (m' - m)
  rwa [show m + (m' - m) = m' by omega] at this

theorem kap_urn (hA : Orth n k A) (hx : Rows n k A x) {ν : Nat} (hν : 0 < ν) (hxν : x * (ν : ℝ) ≤ 1) (m : Nat) :
    KapAt n k A m (fun _ => ((urnN ν ((m + 1) / 2) : Nat) : ℝ) / ((2 ^ ν * ν ^ (2 * ((m + 1) / 2)) : Nat) : ℝ)) := by
  refine (kap_ehr hA hx hν hxν m).mono (fun r => Std.le_trans (ehr_le hν m r) (Std.le_of_eq ?_))
  have p : ((2 ^ ν * ν ^ (2 * ((m + 1) / 2)) : Nat) : ℝ) ≠ 0 :=
    Noise.cast_ne (Nat.mul_pos (Nat.two_pow_pos ν) (Nat.pow_pos hν))
  rw [← ehr_urn hν]; grind

theorem kap_gauss (hA : Orth n k A) (hx : Rows n k A x) {ν : Nat} (hν : 0 < ν) (hxν : x * (ν : ℝ) ≤ 1) (m : Nat) :
    KapAt n k A m (fun _ => ((dfact ((m + 1) / 2) : Nat) : ℝ) / ((ν ^ ((m + 1) / 2) : Nat) : ℝ)) := by
  exact (kap_ehr hA hx hν hxν m).mono (fun r => Std.le_trans (ehr_le hν m r) (ehr_gauss hν _))

theorem count_par_le (hn : 0 < n) (m : Nat) (π : Nat → Nat) (hπ : ∀ i, π i ≤ 1) :
    sumVec n m (parI n π) ≤ ((dfact ((m + 1) / 2) : Nat) : ℝ) / ((n ^ ((m + 1) / 2) : Nat) : ℝ) * (n : ℝ) ^ m := by
  rw [count_par hn m π hπ, CommSemiring.mul_comm]
  exact mul_le_right (pow_nonneg' (Noise.cast_nonneg n) m) (Std.le_trans (ehr_le hn m _) (ehr_gauss hn _))

end Rej
