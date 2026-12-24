import MoulinTracked.Proof.Lines35.SignAnchor
import MoulinTracked.Proof.Lines35.SignTrail
open MoulinTracked.Proof.Signs35.Names

open Finset Polynomial
open scoped Classical

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Sign

open MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}
variable {G : PLines ι Pt XS} {D ν K m : ℕ} {W : ι × Fin XS → ℝ} {μ : Bool → ℕ → ℕ} {O : Finset (ι × Fin XS)}

noncomputable def Kn (G : PLines ι Pt XS) (ws : List (ι × Fin XS → ℝ)) (b : Bool) (e r : ι × Fin XS) : ℝ :=
  Cl G (fun _ => 0) ws b e r fun _ => 1

noncomputable def Z0 (G : PLines ι Pt XS) (W : ι × Fin XS → ℝ) (n : ℕ) : ℝ := ZH G (fun _ => 0) W n fun _ => 1

lemma Cl_const (c ws b) (e r : ι × Fin XS) (a : ℝ) : Cl G c ws b e r (fun _ => a) = a * Cl G c ws b e r fun _ => 1 := by
  have := Wm_sum (G := G) (c := c) (univ : Finset Unit) (fun _ => a) ws b e fun _ e' _ => St G (fl b ws.length) e' r * 1
  simpa [Cl, mul_comm] using this

lemma sum_root (F : Finset (Names.Sub ι XS)) (O : Finset (ι × Fin XS)) (f : Names.Sub ι XS → ℝ) :
    ∑ e ∈ O, ∑ S ∈ F.filter (fun S => e ∈ inc S), f S = ∑ S ∈ F, ((O.filter (· ∈ inc S)).card : ℝ) * f S := by
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun S _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]

lemma Z0_zero : Z0 G W 0 ≤ 1 := by
  have : Ev G 0 ⊆ {fun _ => ∅} := fun S hS => mem_singleton.2 (funext fun a => eq_empty_of_forall_notMem fun x hx => by
    have := card_pos.2 ⟨_, mem_inc.2 hx⟩
    have := (mem_filter.1 hS).2.2
    omega)
  rcases subset_singleton_iff.1 this with h | h <;> simp [Z0, ZH, h, pw, lw, haf]

theorem Z0_le (hG : Geo8 G D) (hW : ∀ e, 0 ≤ W e) {T z : ℕ → ℕ} {Lm : ℕ}
    (hT : ∀ l, 4 ≤ l → l ≤ Lm → ∑ e, W e * Kn G (List.replicate (2 * l - 1) W) true e e ≤ T l) (h0 : 1 ≤ z 0)
    (hz : ∀ n, 1 ≤ n → n ≤ Lm → Z0 G W n ≤ z n ∨ ∑ l ∈ Icc 4 n, T l * z (n - l) ≤ 2 * n * z n) :
    ∀ n, n ≤ Lm → Z0 G W n ≤ z n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases n with _ | n
  · exact Z0_zero.trans (by exact_mod_cast h0)
  refine (hz _ (by omega) hn).elim id fun h => le_of_mul_le_mul_left (a := ((2 * (n + 1) : ℕ) : ℝ)) ?_ (by positivity)
  have e : ((2 * (n + 1) : ℕ) : ℝ) * Z0 G W (n + 1) =
      ∑ e, ∑ S ∈ (Ev G (n + 1)).filter (fun S => e ∈ inc S), pw (lw W) S * 1 := by
    rw [sum_root, Z0, ZH, Finset.mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [filter_mem_eq_inter, univ_inter, (mem_filter.1 hS).2.2]
  rw [e]
  refine (sum_le_sum fun e _ => root (c := fun _ => 0) hG hW n e (h := fun _ => 1) fun _ => zero_le_one).trans ?_
  rw [sum_comm]
  refine le_trans (sum_le_sum fun l hl => ?_) (by exact_mod_cast h : ∑ l ∈ Icc 4 (n + 1), (T l : ℝ) * z (n + 1 - l) ≤ _)
  obtain ⟨l1, l2⟩ := mem_Icc.1 hl
  simp only [show ∀ e, Cl G (fun _ => 0) (List.replicate (2 * l - 1) W) true e e (fun _ => ZH G (fun _ => 0) W (n + 1 - l)
    fun _ => 1) = _ from fun e => Cl_const _ _ _ e e _, mul_left_comm (W _), ← Finset.mul_sum]
  rw [mul_comm]
  exact mul_le_mul (hT l l1 (by omega)) (ih _ (by omega) (by omega)) (ZH_nn hW _ fun _ => zero_le_one) (Nat.cast_nonneg _)

structure ZEq (m Lm : ℕ) (τ : ℕ → ℕ → Bool → ℕ[X]) (z : ℕ → ℕ) (Z : ℕ → ℕ[X]) : Prop where
  base : ∀ n, n ≤ Lm → z n ≤ (Z n).coeff 0
  step : ∀ n t, n ≤ Lm → 1 ≤ t → t ≤ 2 * n → t ≤ m →
    (∑ l ∈ Icc 4 n, C m * X * τ (2 * l - 1) 0 true * Z (n - l)).coeff t ≤ t * (Z n).coeff t

lemma cnt_mk (S : Names.Sub ι XS) : cnt (mk O) S = (O.filter (· ∈ inc S)).card := by
  rw [cnt, filter_mem_eq_inter, inter_comm, ← filter_mem_eq_inter, card_filter]; rfl

theorem ZH_le (hG : Geo8 G D) (hP : Par G W ν K μ) (hm : O.card ≤ m) {τ} (hτ : TauEq ν m K μ τ) {Lm : ℕ}
    (hK : 2 * Lm ≤ K + 1) {z Z} (hz : ∀ n, n ≤ Lm → Z0 G W n ≤ z n) (hZ : ZEq m Lm τ z Z) :
    ∀ n, n ≤ Lm → ∀ {h : ℕ → ℝ}, (∀ t, 0 ≤ h t) → ZH G (mk O) (Fw O W) n h ≤ pr (Z n) h := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn h hh
  have hF := Fw_nn (O := O) hP.nn
  let δ : ℕ → ℕ → ℝ := fun t u => if u = t then 1 else 0
  have δ0 : ∀ t u, 0 ≤ δ t u := fun t u => by simp only [δ]; split_ifs <;> norm_num
  have e : ZH G (mk O) (Fw O W) n h = ∑ t ∈ range (min (2 * n) m + 1), ZH G (mk O) (Fw O W) n (δ t) * h t := by
    simp only [ZH, Finset.sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun S hS => ?_
    have h1 : cnt (mk O) S ≤ 2 * n := by
      rw [cnt_mk, ← (mem_filter.1 hS).2.2]; exact card_le_card fun e he => (mem_filter.1 he).2
    have h2 : cnt (mk O) S ≤ m := by rw [cnt_mk]; exact (card_filter_le _ _).trans hm
    rw [sum_eq_single (cnt (mk O) S) (fun t _ ht => by simp [δ, ht.symm]) fun h => absurd (mem_range.2 (by omega)) h]
    simp [δ]
  rw [e]
  refine le_trans (sum_le_sum fun t ht => mul_le_mul_of_nonneg_right ?_ (hh t)) (sum_le_pr (Z n) hh _)
  have ht' := mem_range.1 ht
  rcases t with _ | t
  · refine le_trans (sum_le_sum fun S _ => ?_) ((hz n hn).trans (by exact_mod_cast hZ.base n hn))
    by_cases h0 : cnt (mk O) S = 0
    · simp only [δ, if_pos h0]
      refine le_of_eq (congrArg (· * 1) (prod_congr rfl fun a _ => congrArg _ (prod_congr rfl fun x hx => ?_)))
      have : (a, x) ∉ O := fun h => by
        rw [cnt_mk, card_eq_zero] at h0
        exact notMem_empty _ (h0 ▸ mem_filter.2 ⟨h, mem_inc.2 hx⟩)
      simp [Fw, Nw, Cw, this]
    · simp only [δ, if_neg h0, mul_zero, mul_one]; exact pw_nn hP.nn S
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine le_of_mul_le_mul_left (a := ((t + 1 : ℕ) : ℝ)) ?_ (by positivity)
  have e2 : ((t + 1 : ℕ) : ℝ) * ZH G (mk O) (Fw O W) (n + 1) (δ (t + 1)) = ∑ e ∈ O,
      ∑ S ∈ (Ev G (n + 1)).filter (fun S => e ∈ inc S), pw (lw (Fw O W)) S * δ (t + 1) (cnt (mk O) S) := by
    rw [sum_root, ZH, Finset.mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [← cnt_mk]
    by_cases h : cnt (mk O) S = t + 1 <;> simp [δ, h]
  rw [e2]
  have hs := (Nat.cast_le (α := ℝ)).2 (hZ.step (n + 1) (t + 1) hn (by omega) (by omega) (by omega))
  rw [Nat.cast_mul] at hs
  refine (sum_le_sum fun e _ => root hG hF n e (δ0 _)).trans (le_trans ?_ hs)
  rw [← pr_delta, pr_sum, sum_comm]
  refine sum_le_sum fun l hl => ?_
  obtain ⟨l1, l2⟩ := mem_Icc.1 hl
  have h0 : ∀ u, 0 ≤ pr (Z (n + 1 - l)) fun v => δ (t + 1) (v + u + 1) := fun u => pr_nonneg _ fun _ => δ0 _ _
  rw [mul_assoc, mul_assoc, pr_C_mul, pr_X_mul, pr_mul]
  refine (sum_le_card_nsmul O _ (pr (τ (2 * l - 1) 0 true) fun u => pr (Z (n + 1 - l)) fun v => δ (t + 1) (v + u + 1))
    fun e he => ?_).trans ?_
  · rw [show Fw O W e = 1 by simp [Fw, Nw, Cw, he], one_mul, mk, if_pos he]
    refine le_trans (Wm_mono (pos_rep hF _) true e fun e' u => mul_le_mul_of_nonneg_left
      (ih (n + 1 - l) (by omega) (by omega) fun _ => δ0 _ _) (St_nn _ _ _)) ?_
    exact anchor_le hG hP hm hτ e (2 * l - 1) (by omega) 0 (by omega) (by omega) true e h0
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (pr_nonneg _ h0)

end MoulinTracked.Proof.Lines35.Sign
