import Rime.Mldsa87.Masked.Proof.NumCertHigh
import Rime.Mldsa87.Masked.Proof.NumCertLow
import Rime.Mldsa87.Masked.Proof.NumPlain
import Rime.Mldsa87.Proof.FewerAttempts.Entries
open Rime.Mldsa87.MaskedForm.Constants Rime.Mldsa87.MaskedForm.Numbers
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Num
open Real Finset Shared.Games Rime.Mldsa87.MaskedForm.Core
open Rime.Mldsa87.MaskedForm.Constants (ofRow)
open Rime.Lemmas.Hybrids.TN (expUp1 exp_le_expUp1)
open Rime.Lemmas.RenyiNumbers (expNeg exp_neg_le)
theorem le_foldr {α : Type} [LinearOrder α] [Zero α] {l : List α} {x : α} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons a l ih => rcases List.mem_cons.1 h with rfl | h
                   exacts [le_max_left .., le_max_of_le_right (ih h)]
theorem log_ec {a : ℝ} (h : 0 ≤ a) : a * log ec ≤ a / 2 ^ 108 := by
  have := log_le_sub_one_of_pos (show 0 < ec by linarith [one_le_ec])
  exact (mul_le_mul_of_nonneg_left (show log ec ≤ 1 / 2 ^ 108 by linarith [ec_near]) h).trans (le_of_eq (by ring))
theorem order_le (ρ : Row) (high : Bool) : 2 ≤ order ρ high ∧ order ρ high ≤ 4096 := by unfold order; split_ifs <;> omega

theorem vector_mul {q k : ℕ} (hq : q ≤ 2 ^ 64) : (q : ℝ) * k * vector + vector ≤ (k + 1 : ℕ) / 94000 := by
  have v := vector_le; have q1 : (q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hq
  have a := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right q1 v.1).trans v.2) (show (0 : ℝ) ≤ k by positivity)
  push_cast; nlinarith [v.1, v.2]
theorem gamma_le {ρ : Row} (W : World ρ.n) : 0 ≤ Many.gamma ρ W ∧
    Many.gamma ρ W ≤ gammaUp (ρ.lnMZ / ρ.Z) (ρ.t - #W.C) (Many.most ρ W) := by
  have z : (0 : ℚ) ≤ gammaUp (ρ.lnMZ / ρ.Z) (ρ.t - #W.C) (Many.most ρ W) := by
    unfold gammaUp; generalize List.map _ _ = l; induction l with
    | nil => rfl
    | cons a l ih => exact le_max_of_le_right ih
  refine ⟨Real.iSup_nonneg fun h => by unfold rowM; positivity, Real.iSup_le (fun h => ?_) (by exact_mod_cast z)⟩
  have m := mem_Icc.1 h.2
  have a : (h : ℕ) * expNeg ((h : ℕ) * (ρ.lnMZ / ρ.Z)) ≤ gammaUp (ρ.lnMZ / ρ.Z) (ρ.t - #W.C) (Many.most ρ W) :=
    le_foldr (List.mem_map.2 ⟨h, List.mem_range.2 (by omega), if_pos m.1⟩)
  have b := exp_neg_le (y := (h : ℕ) * (ρ.lnMZ / ρ.Z)) (by positivity)
  have a' := (Rat.cast_le (K := ℝ)).2 a
  push_cast at a' b
  refine le_trans ?_ a'
  rw [rowM, ← exp_nat_mul, div_eq_mul_inv, ← exp_neg]
  exact mul_le_mul_of_nonneg_left b (by positivity)
theorem lam_le {ρ : Row} (hρ : ρ ∈ allowed) (W : World ρ.n) (hq : W.qS ≤ 2 ^ 64) {lam high c} (h : Meets ρ lam high c) (hl : #W.C < ρ.t)
    (ht : ρ.t ≤ 8) : Many.lam ρ W (figMasked ρ (order ρ high)) (ec - 1)
      (fR (ofRow ρ) (order ρ high) (ofRow ρ).bmax) ≤ (pick high (lam.getD #W.C (0, 0)) : ℕ) / 100 := by
  have f := (anyK (P := Row.Fine) rows_fine (fun _ _ h => h) ρ hρ).2.1; have ha := (order_le ρ high).2; have γ := gamma_le W
  obtain ⟨s, g, k⟩ := h
  have k' := (Rat.cast_le (K := ℝ)).2 (k _ hl); push_cast at k'
  rw [← Nat.cast_min] at k'
  have m5 : ((Many.most ρ W : ℕ) : ℝ) ≤ 8 := by exact_mod_cast (min_le_left _ _).trans ht
  have a1 : ((order ρ high : ℕ) : ℝ) ≤ 4096 := by exact_mod_cast ha
  have Z0 : (0 : ℝ) < ρ.Z := f.Z_pos
  have M1 := f.one_lt_M
  have M2 : (ofRow ρ).M ≤ expUp1 (ρ.lnMZ / ρ.Z) := by
    have := exp_le_expUp1 (x := ρ.lnMZ / ρ.Z) (by positivity) (by
      have : (((ρ.lnMZ / ρ.Z : ℚ)) : ℝ) ≤ 1 := by push_cast; exact (div_le_one Z0).2 (by exact_mod_cast f.2.2.2.1)
      exact_mod_cast this)
    push_cast at this; exact this
  have G := gUp_nonneg g
  have r := rpow_small (y := ec - 1) (p := (order ρ high : ℕ) * (Many.most ρ W : ℕ)) (z := 1 / 2 ^ 90) (by linarith [one_le_ec])
    (by positivity) ((mul_le_mul (show ec - 1 ≤ 1 / 2 ^ 108 by linarith [ec_near]) (mul_le_mul a1 m5 (by positivity) (by norm_num))
      (by positivity) (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have e : exp ((Many.most ρ W : ℕ) * fR (ofRow ρ) (order ρ high) (ofRow ρ).bmax) ≤ 1 + 2 * (1 / 2 ^ 22) :=
    exp_small ((mul_le_mul_of_nonneg_left (top_small f s ha) (by positivity)).trans
      ((mul_le_mul_of_nonneg_right m5 (by norm_num)).trans (by norm_num))) (by norm_num) (by norm_num)
  have mean : (ofRow ρ).M * gb (ofRow ρ) (order ρ high) ≤
      (1 + 1 / 2 ^ 28) * (expUp1 (ρ.lnMZ / ρ.Z) * (gUp (ofRow ρ) c + (order ρ high : ℕ) ^ 2 / 2 ^ 115)) :=
    (mul_le_mul_of_nonneg_left (gb_le f s ha g) (by linarith)).trans
      ((mul_le_mul_of_nonneg_right M2 (by positivity)).trans (le_of_eq (by ring)))
  have w0 : (0 : ℝ) ≤ expUp1 (ρ.lnMZ / ρ.Z) * (gUp (ofRow ρ) c + (order ρ high : ℕ) ^ 2 / 2 ^ 115) :=
    mul_nonneg (by linarith) (by positivity)
  have small := add_le_add (fF_le f s ha) (log_ec (show (0 : ℝ) ≤ (order ρ high : ℕ) by positivity))
  have q : (W.qS : ℝ) * ρ.K ≤ 2 ^ 64 * ρ.K := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by positivity)
  refine le_trans ?_ k'
  simp only [Many.lam, figMasked]
  change _ ≤ _ * (_ + ((Many.most ρ W : ℕ) : ℝ) * _)
  generalize (expUp1 (ρ.lnMZ / ρ.Z) * (gUp (ofRow ρ) c + (order ρ high : ℕ) ^ 2 / 2 ^ 115) : ℝ) = w at *
  have p0 := rpow_nonneg (show 0 ≤ 1 + (ec - 1) by linarith [one_le_ec]) ((order ρ high : ℕ) * (Many.most ρ W : ℕ) : ℝ)
  have x : (1 + (ec - 1)) ^ ((order ρ high : ℕ) * (Many.most ρ W : ℕ) : ℝ) *
      exp ((Many.most ρ W : ℕ) * fR (ofRow ρ) (order ρ high) (ofRow ρ).bmax) * ((ofRow ρ).M * gb (ofRow ρ) (order ρ high)) ≤
      (1 + 1 / 2 ^ 14) * w :=
    (mul_le_mul_of_nonneg_left mean (mul_nonneg p0 (exp_pos _).le)).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul r e (exp_pos _).le (by norm_num)) (by positivity)).trans (by norm_num; nlinarith))
  have y := (mul_le_mul_of_nonneg_left x γ.1).trans (mul_le_mul_of_nonneg_right γ.2 (by positivity))
  have y0 := mul_nonneg (γ.1.trans γ.2) (show 0 ≤ (1 + 1 / 2 ^ 14) * w by positivity)
  rw [← mul_assoc (Many.gamma ρ W), ← mul_assoc (Many.gamma ρ W)] at y
  exact (mul_le_mul_of_nonneg_left (add_le_add y (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (Many.most ρ W)))) (by positivity)).trans
    (mul_le_mul_of_nonneg_right q (add_nonneg y0 (by positivity)))
theorem least_le {ρ : Row} {f : ℕ} (hf : 1000 < f) (h : expNeg (ρ.lnMZ / ρ.Z) ≤ 1 - 1000 / f) :
    0 ≤ rowM ρ / (rowM ρ - 1) ∧ rowM ρ / (rowM ρ - 1) ≤ f / 1000 := by
  have a := exp_neg_le (y := ρ.lnMZ / ρ.Z) (by positivity); have b := (Rat.cast_le (K := ℝ)).2 h
  push_cast at a b; rw [exp_neg] at a
  have := flip_le (inv_pos.2 (exp_pos _)) hf (a.trans b)
  rwa [inv_inv] at this
theorem certified {x : Row × Entry} (hx : x ∈ rows.zip table) (high : Bool) : ∃ c, Meets x.1 x.2.lam high c := by
  have all {cs : List Cert} (n : cs.length = 48) : ∃ c, (x, c) ∈ (rows.zip table).zip cs := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have e : (rows.zip table).length = 48 := by decide
    exact ⟨cs[i]'(by omega), List.mem_iff_getElem.2 ⟨i, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩⟩
  cases high
  · obtain ⟨c, h⟩ := all lows_meet.1; have m := lows_meet.2 (x, c) h; exact ⟨c, m⟩
  · obtain ⟨c, h⟩ := all highs_meet.1; have m := highs_meet.2 (x, c) h; exact ⟨c, m⟩
theorem Meets.fewer {ρ : Row} {lam high c K} (h : Meets ρ lam high c) (hK : K ≤ ρ.K) : Meets { ρ with K := K } lam high c := by
  refine ⟨h.1, h.2.1, fun l hl => ?_⟩
  have u := h.2.2 l hl
  have v : (0 : ℚ) ≤ (pick high (lam.getD l (0, 0)) : ℕ) / 100 := by positivity
  have w : (2 : ℚ) ^ 64 * K ≤ 2 ^ 64 * ρ.K := mul_le_mul_of_nonneg_left (Nat.cast_le.2 hK) (by positivity)
  exact (le_total 0 _).elim (fun p => (mul_le_mul_of_nonneg_right w p).trans u)
    fun p => (mul_nonpos_of_nonneg_of_nonpos (by positivity) p).trans v
theorem certified_entries (high : Bool) : ∀ x ∈ entries, ∃ c, Meets x.1 x.2.lam high c :=
  entries_of fun _ hx _ _ b => (certified hx high).imp fun _ h => h.fewer b
theorem rest_entries : ∀ x ∈ entries, x.2.lam.length = x.1.t ∧ x.1.t ≤ x.1.n ∧ x.1.t ≤ 8 ∧ x.1.K ≤ 240 ∧ 1000 < x.2.flip ∧
    expNeg (x.1.lnMZ / x.1.Z) ≤ 1 - 1000 / x.2.flip := entries_of fun x hx _ _ b =>
  have r := rest x hx; ⟨r.1, r.2.1, r.2.2.1, b.trans r.2.2.2.1, r.2.2.2.2⟩
theorem numbers : Numbers := ⟨by decide, fun x hx => ⟨(rest_entries x hx).1, fun W high hq y hy => by
  have r := rest_entries x hx; have hρ := entry_allowed x hx
  obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.1 hy
  have e : x.2.lam.getD #W.C (0, 0) = y := by rw [List.getD_eq_getElem?_getD, Option.mem_def.1 hy]; rfl
  have na : W.qS * x.1.K ≤ 240 * 2 ^ 64 := by rw [mul_comm]; exact Nat.mul_le_mul r.2.2.2.1 hq
  have m8 : Many.most x.1 W ≤ 8 := (min_le_left _ _).trans r.2.2.1
  refine ⟨?_, ?_, (least_le r.2.2.2.2.1 r.2.2.2.2.2).2, near1 rfl rfl rfl na ((Nat.mul_le_mul m8 na).trans (by norm_num))⟩
  · obtain ⟨c, hc⟩ := certified_entries high x hx
    exact e ▸ lam_le hρ W hq hc (r.1 ▸ hl) r.2.2.1
  · refine le_trans (le_of_eq ?_) (vector_mul (k := Many.most x.1 W * x.1.K) hq)
    simp only [Many.lamS, figMasked]; push_cast; ring⟩⟩
theorem plainMasked : Plain := ⟨by decide, fun x hx => ⟨(rest_entries x hx).1, fun W high hq y hy C' v B weak hv => by
  have r := rest_entries x hx; have n := (numbers.2 x hx).2 W high hq y hy
  have na : W.qS * x.1.K ≤ 240 * 2 ^ 64 := by rw [mul_comm]; exact Nat.mul_le_mul r.2.2.2.1 hq
  have e := end_le (f := x.2.flip) n.2.2.2 (loop_le rfl rfl rfl).1 rfl rfl rfl rfl na (least_le r.2.2.2.2.1 r.2.2.2.2.2) v
    ((Many.toIdeal C').run B) weak
  have e0 : 0 ≤ ec ^ (Many.most x.1 W * (W.qS * x.1.K)) := pow_nonneg (by linarith [one_le_ec]) _
  exact plain_le (rate_nonneg _) n.2.1 n.1 (one_le_two.trans (order_le x.1 high).1) (mul_nonneg e0 e.1) (mul_le_mul n.2.2.2.2.2 e.2 e.1 (by norm_num)) hv⟩⟩
theorem claims : Claims := ⟨numbers, plainMasked⟩
end Rime.Mldsa87.MaskedForm.Num
