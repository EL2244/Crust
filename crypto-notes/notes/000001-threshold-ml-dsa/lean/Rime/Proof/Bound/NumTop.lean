import Rime.Proof.Bound.NumPlain
import Rime.Proof.Bound.NumThree
import Rime.Proof.FewerAttempts.Num
open Rime.Constants
noncomputable section
namespace Rime.Num
open Real Finset Shared.Games Rime.Core
open Rime.Constants (ofPlace ofRow most)
open Rime.Lemmas.Hybrids.TN (expUp1 exp_le_expUp1)
open Rime.Lemmas.RenyiNumbers (expNeg exp_neg_le)
theorem foldr_le {l : List ℝ} {B : ℝ} (h0 : 0 ≤ B) (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => exact h0
  | cons a l ih => exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
theorem le_foldr {α : Type} [LinearOrder α] [Zero α] {l : List α} {x : α} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons a l ih => rcases List.mem_cons.1 h with rfl | h
                   exacts [le_max_left .., le_max_of_le_right (ih h)]
theorem most_le {ℓ : Line} {f : Place → ℝ} {B : ℝ} (h0 : 0 ≤ B) (h : ∀ P ∈ ℓ.places, f P ≤ B) : most ℓ f ≤ B :=
  foldr_le h0 fun _ hx => let ⟨P, hP, e⟩ := List.mem_map.1 hx; e ▸ h P hP
theorem log_ec {a : ℝ} (h : 0 ≤ a) : a * log ec ≤ a / 2 ^ 108 := by
  have := log_le_sub_one_of_pos (show 0 < ec by linarith [one_le_ec])
  exact (mul_le_mul_of_nonneg_left (show log ec ≤ 1 / 2 ^ 108 by linarith [ec_near]) h).trans (le_of_eq (by ring))
theorem order_le (high : Bool) : 1 ≤ order high ∧ order high ≤ 4096 := by cases high <;> simp [order]

theorem lamOpen {ℓ : Line} (hℓ : ℓ ∈ lines) (W : World ℓ.n) (hq : W.qS ≤ 2 ^ 64) {a Λ : ℕ} (ha : a ≤ 4096) (hK : 0 < ℓ.K)
    (hne : ℓ.places ≠ []) (h : ∀ P ∈ ℓ.places, ∃ c, FitsOpen ℓ P a Λ c) : Single.lam ℓ W (figOpen ℓ a) ≤ Λ := by
  have K0 : (0 : ℝ) < 2 ^ 64 * ℓ.K := by positivity
  set β : ℝ := Λ / (2 ^ 64 * ℓ.K) - a ^ 2 / 2 ^ 94 - a / 2 ^ 108 with hβ
  have u : ∀ P ∈ ℓ.places, ∃ c, FitsOpen ℓ P a Λ c ∧ (1 + 1 / 2 ^ 32) * (gUp (ofPlace ℓ P) c : ℝ) + a ^ 2 / 2 ^ 98 ≤ β := fun P hP => by
    obtain ⟨c, hc⟩ := h P hP
    have := (Rat.cast_le (K := ℝ)).2 hc.2.2; push_cast at this
    rw [← le_div_iff₀' K0] at this
    exact ⟨c, hc, by rw [hβ]; linarith⟩
  have β0 : 0 ≤ β := by
    obtain ⟨P, hP⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨c, hc, e⟩ := u P hP
    have := gUp_nonneg hc.2.1
    exact le_trans (by positivity) e
  have m : (figOpen ℓ a).mean ≤ β := most_le β0 fun P hP => by
    obtain ⟨c, hc, e⟩ := u P hP; obtain ⟨y, -, k⟩ := put_open ℓ hℓ P hP; have f := places_fine ℓ hℓ P hP
    exact (mean_le f.1 f.2 hc.1 k ha hc.2.1).trans e
  have g : (figOpen ℓ a).fF ≤ a ^ 2 / 2 ^ 94 := most_le (by positivity) fun P hP => by
    obtain ⟨c, hc, -⟩ := u P hP; obtain ⟨y, -, k⟩ := put_open ℓ hℓ P hP; have f := places_fine ℓ hℓ P hP
    exact fF3_le f.1 f.2 hc.1 k ha
  have l := log_ec (show (0 : ℝ) ≤ a by positivity)
  have q : (W.qS : ℝ) * ℓ.K ≤ 2 ^ 64 * ℓ.K := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by positivity)
  have s : (figOpen ℓ a).mean + (figOpen ℓ a).fF + a * log ec ≤ Λ / (2 ^ 64 * ℓ.K) := by rw [hβ] at m; linarith
  exact (mul_le_mul_of_nonneg_left s (by positivity)).trans ((mul_le_mul_of_nonneg_right q (by positivity)).trans
    (le_of_eq (mul_div_cancel₀ _ K0.ne')))
theorem leastOpen {ℓ : Line} {f : ℕ} (hne : ℓ.places ≠ []) (hf : 1000 < f) (h : ∀ P ∈ ℓ.places, expNeg (P.lnMZ / P.Z) ≤ 1 - 1000 / f) :
    0 ≤ leastM ℓ / (leastM ℓ - 1) ∧ leastM ℓ / (leastM ℓ - 1) ≤ f / 1000 := by
  have f0 : (1000 : ℝ) < f := by exact_mod_cast hf
  obtain ⟨P, hP⟩ := List.exists_mem_of_ne_nil _ hne
  refine flip_le (lt_of_lt_of_le (inv_pos.2 (exp_pos _)) (le_foldr (List.mem_map.2 ⟨P, hP, rfl⟩))) hf
    (most_le (by rw [sub_nonneg, div_le_one (by linarith)]; linarith) fun P hP => ?_)
  have a := exp_neg_le (y := P.lnMZ / P.Z) (by positivity); have b := (Rat.cast_le (K := ℝ)).2 (h P hP)
  push_cast at a b; rw [exp_neg] at a; exact a.trans b
theorem vector_mul {q k : ℕ} (hq : q ≤ 2 ^ 64) : (q : ℝ) * k * vector + vector ≤ (k + 1 : ℕ) / 128000 := by
  have v := vector_le; have q1 : (q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hq
  have a := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right q1 v.1).trans v.2) (show (0 : ℝ) ≤ k by positivity)
  push_cast; nlinarith [v.1, v.2]
theorem numbersOpen : NumbersOpen := ⟨by decide, fun x hx W high hq => by
  have r := rest_open x hx; have hℓ := (List.of_mem_zip hx).1
  have na : W.qS * x.1.K ≤ 125 * 2 ^ 64 := by rw [mul_comm]; exact Nat.mul_le_mul r.2.2.1 hq
  refine ⟨lamOpen hℓ W hq (order_le high).2 r.2.1 r.1 fun P hP => ?_, ?_, (leastOpen r.1 r.2.2.2.1 r.2.2.2.2).2,
    near1 rfl rfl rfl (na.trans (by norm_num)) (by change 1 * (W.qS * x.1.K) ≤ _; omega)⟩
  · cases high
    exacts [(low_open x hx P hP).imp fun _ h => h.2, (high_open x hx P hP).imp fun _ h => h.2]
  · refine le_trans (le_of_eq ?_) (vector_mul (k := x.1.K + 1) hq)
    simp only [Single.lamS, figOpen]; push_cast; ring⟩
theorem plainOpen : PlainOpen := ⟨by decide, fun x hx W high hq v B weak hv => by
  have r := rest_open x hx; have n := numbersOpen.2 x hx W high hq
  have na : W.qS * x.1.K ≤ 125 * 2 ^ 64 := by rw [mul_comm]; exact Nat.mul_le_mul r.2.2.1 hq
  have e := end_le (f := x.2.flip) n.2.2.2 (loop_le rfl rfl rfl).1 rfl rfl rfl rfl (na.trans (by norm_num)) (leastOpen r.1 r.2.2.2.1 r.2.2.2.2) v
    ((Single.toIdeal x.1 W Bound.mark).run B) weak
  exact plain_le (rate_nonneg _) n.2.1 n.1 (order_le high).1 e.1 e.2 hv⟩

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
theorem lamMasked {ρ : Row} (hρ : ρ ∈ allowed) (W : World ρ.n) (hq : W.qS ≤ 2 ^ 64) {lam high κ c} (h : FitsMasked ρ lam high κ c) (hl : #W.C < ρ.t)
    (ht : ρ.t ≤ 5) (hL : ρ.Z ≤ 4 * ρ.lnMZ) : Many.lam ρ W (figMasked ρ (order high)) (ec - 1)
      (fR (ofRow ρ) (order high) (ofRow ρ).bmax) ≤ pick high (lam.getD #W.C (0, 0)) := by
  have f : (ofRow ρ).Fine ρ.L := anyK rows_fine (fun _ _ h => h) ρ hρ; have ha := (order_le high).2; have γ := gamma_le W
  obtain ⟨s, g, k⟩ := h
  have k' := (Rat.cast_le (K := ℝ)).2 (k _ hl); push_cast at k'
  rw [← Nat.cast_min] at k'
  have m5 : ((Many.most ρ W : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (min_le_left _ _).trans ht
  have a1 : ((order high : ℕ) : ℝ) ≤ 4096 := by exact_mod_cast ha
  have Z0 : (0 : ℝ) < ρ.Z := f.Z_pos
  have L1 : (1 / 4 : ℝ) ≤ ρ.lnMZ / ρ.Z := by
    rw [le_div_iff₀ Z0]; have : (ρ.Z : ℝ) ≤ 4 * ρ.lnMZ := by exact_mod_cast hL
    linarith
  have M1 : 5 / 4 ≤ (ofRow ρ).M := by change _ ≤ exp (ρ.lnMZ / ρ.Z); linarith [add_one_le_exp ((ρ.lnMZ : ℝ) / ρ.Z)]
  have M2 : (ofRow ρ).M ≤ expUp1 (ρ.lnMZ / ρ.Z) := by
    have := exp_le_expUp1 (x := ρ.lnMZ / ρ.Z) (by positivity) (by
      have : (((ρ.lnMZ / ρ.Z : ℚ)) : ℝ) ≤ 1 := by push_cast; exact (div_le_one Z0).2 (by exact_mod_cast f.2.2.2.2.1)
      exact_mod_cast this)
    push_cast at this; exact this
  have G := gUp_nonneg g
  have r := rpow_small (y := ec - 1) (p := (order high : ℕ) * (Many.most ρ W : ℕ)) (z := 1 / 2 ^ 90) (by linarith [one_le_ec])
    (by positivity) ((mul_le_mul (show ec - 1 ≤ 1 / 2 ^ 108 by linarith [ec_near]) (mul_le_mul a1 m5 (by positivity) (by norm_num))
      (by positivity) (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have e : exp ((Many.most ρ W : ℕ) * fR (ofRow ρ) (order high) (ofRow ρ).bmax) ≤ 1 + 2 * (1 / 2 ^ 23) :=
    exp_small ((mul_le_mul_of_nonneg_left (top_small f s ha) (by positivity)).trans
      ((mul_le_mul_of_nonneg_right m5 (by norm_num)).trans (by norm_num))) (by norm_num) (by norm_num)
  have mean : (ofRow ρ).M * gb (ofRow ρ) (order high) ≤
      (1 + 1 / 2 ^ 33) * (expUp1 (ρ.lnMZ / ρ.Z) * (gUp (ofRow ρ) c + (order high : ℕ) ^ 2 / 2 ^ 115)) :=
    (mul_le_mul_of_nonneg_left (gb_le f s ha g) (by linarith)).trans
      ((mul_le_mul_of_nonneg_right M2 (by positivity)).trans (le_of_eq (by ring)))
  have w0 : (0 : ℝ) ≤ expUp1 (ρ.lnMZ / ρ.Z) * (gUp (ofRow ρ) c + (order high : ℕ) ^ 2 / 2 ^ 115) :=
    mul_nonneg (by linarith) (by positivity)
  have small := add_le_add (fF_le f s ha M1) (log_ec (show (0 : ℝ) ≤ (order high : ℕ) by positivity))
  have q : (W.qS : ℝ) * ρ.K ≤ 2 ^ 64 * ρ.K := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by positivity)
  refine le_trans ?_ k'
  simp only [Many.lam, figMasked]
  change _ ≤ _ * (_ + ((Many.most ρ W : ℕ) : ℝ) * _)
  generalize (expUp1 (ρ.lnMZ / ρ.Z) * (gUp (ofRow ρ) c + (order high : ℕ) ^ 2 / 2 ^ 115) : ℝ) = w at *
  have p0 := rpow_nonneg (show 0 ≤ 1 + (ec - 1) by linarith [one_le_ec]) ((order high : ℕ) * (Many.most ρ W : ℕ) : ℝ)
  have x : (1 + (ec - 1)) ^ ((order high : ℕ) * (Many.most ρ W : ℕ) : ℝ) *
      exp ((Many.most ρ W : ℕ) * fR (ofRow ρ) (order high) (ofRow ρ).bmax) * ((ofRow ρ).M * gb (ofRow ρ) (order high)) ≤
      (1 + 1 / 2 ^ 20) * w :=
    (mul_le_mul_of_nonneg_left mean (mul_nonneg p0 (exp_pos _).le)).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul r e (exp_pos _).le (by norm_num)) (by positivity)).trans (by norm_num; nlinarith))
  have y := (mul_le_mul_of_nonneg_left x γ.1).trans (mul_le_mul_of_nonneg_right γ.2 (by positivity))
  have y0 := mul_nonneg (γ.1.trans γ.2) (show 0 ≤ (1 + 1 / 2 ^ 20) * w by positivity)
  rw [← mul_assoc (Many.gamma ρ W), ← mul_assoc (Many.gamma ρ W)] at y
  exact (mul_le_mul_of_nonneg_left (add_le_add y (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (Many.most ρ W)))) (by positivity)).trans
    (mul_le_mul_of_nonneg_right q (add_nonneg y0 (by positivity)))
theorem leastMasked {ρ : Row} {f : ℕ} (hf : 1000 < f) (h : expNeg (ρ.lnMZ / ρ.Z) ≤ 1 - 1000 / f) :
    0 ≤ rowM ρ / (rowM ρ - 1) ∧ rowM ρ / (rowM ρ - 1) ≤ f / 1000 := by
  have a := exp_neg_le (y := ρ.lnMZ / ρ.Z) (by positivity); have b := (Rat.cast_le (K := ℝ)).2 h
  push_cast at a b; rw [exp_neg] at a
  have := flip_le (inv_pos.2 (exp_pos _)) hf (a.trans b)
  rwa [inv_inv] at this
theorem numbersMasked : NumbersMasked := ⟨by decide, fun x hx => ⟨(rest_entries x hx).1, fun W high hq y hy => by
  have r := rest_entries x hx; have hρ := entry_allowed x hx
  obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.1 hy
  have e : x.2.lam.getD #W.C (0, 0) = y := by rw [List.getD_eq_getElem?_getD, Option.mem_def.1 hy]; rfl
  have na : W.qS * x.1.K ≤ 250 * 2 ^ 64 := by rw [mul_comm]; exact Nat.mul_le_mul r.2.2.2.1 hq
  have m5 : Many.most x.1 W ≤ 5 := (min_le_left _ _).trans r.2.2.1
  refine ⟨?_, ?_, (leastMasked r.2.2.2.2.1 r.2.2.2.2.2.2).2, near1 rfl rfl rfl na
    ((Nat.mul_le_mul m5 na).trans (by norm_num))⟩
  · obtain ⟨c, hc⟩ : ∃ c : ℕ × Cert, FitsMasked x.1 x.2.lam high c.1 c.2 := by
      cases high
      exacts [low_entries x hx, high_entries x hx]
    exact e ▸ lamMasked hρ W hq hc (r.1 ▸ hl) r.2.2.1 r.2.2.2.2.2.1
  · refine le_trans (le_of_eq ?_) (vector_mul (k := Many.most x.1 W * x.1.K) hq)
    simp only [Many.lamS, figMasked]; push_cast; ring⟩⟩
theorem plainMasked : PlainMasked := ⟨by decide, fun x hx => ⟨(rest_entries x hx).1, fun W high hq y hy C' v B weak hv => by
  have r := rest_entries x hx; have n := (numbersMasked.2 x hx).2 W high hq y hy
  have na : W.qS * x.1.K ≤ 250 * 2 ^ 64 := by rw [mul_comm]; exact Nat.mul_le_mul r.2.2.2.1 hq
  have e := end_le (f := x.2.flip) n.2.2.2 (loop_le rfl rfl rfl).1 rfl rfl rfl rfl na (leastMasked r.2.2.2.2.1 r.2.2.2.2.2.2) v
    ((Many.toIdeal C').run B) weak
  have e0 : 0 ≤ ec ^ (Many.most x.1 W * (W.qS * x.1.K)) := pow_nonneg (by linarith [one_le_ec]) _
  exact plain_le (rate_nonneg _) n.2.1 n.1 (order_le high).1 (mul_nonneg e0 e.1) (mul_le_mul n.2.2.2.2.2 e.2 e.1 (by norm_num)) hv⟩⟩
theorem claims : Claims := ⟨numbersOpen, plainOpen, numbersMasked, plainMasked⟩
end Rime.Num
