import MoulinTracked.Proof.Lines35.LibNamesHpA

open MeasureTheory Matrix Finset
open scoped BigOperators Classical Nat

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names.Tab

lemma sum_le_supp {α : Type} [DecidableEq α] {s t : Finset α} {f g : α → ℝ} (h0 : ∀ x ∈ s, x ∉ t → f x ≤ 0)
    (hg : ∀ x ∈ t, 0 ≤ g x) (h : ∀ x ∈ s, x ∈ t → f x ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ t, g x := by
  rw [← sum_filter_add_sum_filter_not s (· ∈ t)]
  have h1 : ∑ x ∈ s.filter (· ∈ t), f x ≤ ∑ x ∈ t, g x :=
    (sum_le_sum fun x hx => h x (mem_filter.1 hx).1 (mem_filter.1 hx).2).trans
      (sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.1 hx).2) fun x hx _ => hg x hx)
  have h2 : ∑ x ∈ s.filter (¬ · ∈ t), f x ≤ 0 := sum_nonpos fun x hx => h0 x (mem_filter.1 hx).1 (mem_filter.1 hx).2
  linarith

lemma chq_eq (r : ℕ) (hr : r ≤ 13) : ((Fintype.card (Fin PRO.H)).choose r : ℝ) = chq r := by
  rw [Fintype.card_fin, show PRO.H = 675840 from rfl]
  induction r with
  | zero => simp [chq]
  | succ r ih =>
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq 675840 r)
    push_cast [Nat.cast_sub (show r ≤ 675840 by omega)] at h
    rw [ih (by omega)] at h
    have : (r ! : ℝ) ≠ 0 := by positivity
    rw [eq_div_of_mul_eq (by positivity) h]
    simp only [chq, prod_range_succ, Nat.factorial_succ]
    push_cast; field_simp

lemma muS_sum (n : ℕ) : ∑ r ∈ range (n + 1), (muS r : ℝ) = 1 - 1 / (10 * 2 ^ n) := by
  induction n with
  | zero => norm_num [muS]
  | succ n ih => rw [sum_range_succ, ih]; simp only [muS, Nat.succ_ne_zero, if_false]; push_cast; field_simp; ring

lemma muS_pos (r : ℕ) : (0 : ℝ) < muS r := by unfold muS; split_ifs <;> positivity

lemma bq_mono (K : ℕ) : Monotone fun r => (bq K r : ℝ) := fun r r' h => by
  have : (r : ℝ) ≤ r' := by exact_mod_cast h
  simp only [bq]; push_cast; gcongr

lemma bq0 (K r : ℕ) : (0 : ℝ) ≤ bq K r := by simp only [bq]; push_cast; positivity

lemma betaLe {U : Matrix (Fin PRO.H) (Fin PRO.H) ℝ} (hU : Flat U) (p : ℕ) (hp : 1 ≤ p) :
    BetaLe U (2 * p) fun r => (bq (2 * p) r : ℝ) where
  le R _ := by
    have h := Khin.khintchine U hU R p hp
    rw [show (Fintype.card (Fin PRO.H) : ℝ) = 675840 by
      rw [Fintype.card_fin]; exact_mod_cast (rfl : PRO.H = 675840)] at h
    simp only [bq, Nat.mul_div_cancel_left p (show 0 < 2 by norm_num)]
    push_cast at h ⊢
    exact h
  nonneg := bq0 _
  mono := bq_mono _

lemma dm_sq {k : ℕ} (hk : k ≤ 52) : dm k ^ 2 = dq k := Real.sq_sqrt (by exact_mod_cast c_d.2.2.2.2.1 k (by omega))

lemma aRK_tab {r n : ℕ} (hr : r ≤ 13) (hn : n ≤ 52) : aRK dm r n ≤ Aq r n :=
  aRK_le (A := fun r n => (Aq r n : ℝ)) (R := 13) (N := 52)
    (fun n hn => by have := (Rat.cast_le (K := ℝ)).2 (c_A.1 n (by omega)); split_ifs at this ⊢ <;> simpa using this)
    (fun r hr n hn => by
      rw [sum_congr rfl fun k hk => by rw [dm_sq (by have := mem_range.1 hk; omega)]]
      exact_mod_cast c_A.2 r hr n (by omega)) r hr n hn

lemma aRK_big {r n : ℕ} (hr : 14 ≤ r) (hn : n ≤ 52) : aRK dm r n = 0 :=
  aRK_zero (fun k hk => by interval_cases k <;> simp [dm, c_d.1, c_d.2.1, c_d.2.2.1, c_d.2.2.2.1]) (by omega)

lemma Zd_nonneg (ρ : ℝ) (d K : ℕ) : 0 ≤ Zd PRO.lines ρ d K := sum_nonneg fun S _ => wS_nonneg _ ρ S K

end MoulinTracked.Proof.Signs35.Names
