import Rime.Estimates.Proof.Bound.NumTop
import Rime.Proof.Bound.SmallGain
open Rime.Constants Rime.Estimates.Figs
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Estimates.Num
open Real Shared.Games Shared.GamesRime Common Rime.Estimates.Rest.Core
structure Mild (v : Gains) (B : ℕ) : Prop where
  hideX : ∀ k ≤ 8, ∀ n μ, 0 ≤ μ → 0 ≤ v.hideX k n μ ∧ v.hideX k n μ ≤ 2 ^ 78 * √μ
  hideE : ∀ k ≤ 8, ∀ n ≤ B, ∀ μ, 0 ≤ μ → 0 ≤ v.hideE k n μ ∧ v.hideE k n μ ≤ 2 ^ 141 * μ
  fresh : ∀ k ≤ 8, ∀ n ≤ B, ∀ m μ, 0 ≤ μ → 0 ≤ v.freshX k n m μ ∧ v.freshX k n m μ ≤ √(2 ^ 141 * m * μ) ∧
    v.freshE k n m μ ≤ 2 ^ 141 * m * μ
variable {v : Gains} {B : ℕ} {κ : ℝ}
export Rime.Bound (root_at exists_scale)
theorem sqrt_le {a A : ℝ} (hA : 0 ≤ A) (h : a ≤ A ^ 2) : √a ≤ A := sqrt_le_iff.2 ⟨hA, h⟩
theorem root_le {a x A X : ℝ} (hA : 0 ≤ A) (h : a ≤ A ^ 2) (h0 : 0 ≤ x) (hx : x ≤ X) : (√a + x) ^ 2 ≤ (A + X) ^ 2 :=
  pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) h0) (add_le_add (sqrt_le hA h) hx) 2
theorem exp_le {x y : ℝ} (h : x ≤ y) (h0 : 0 ≤ y) (h1 : y < 1) : exp x ≤ 1 / (1 - y) :=
  (exp_le_exp.2 h).trans (exp_bound_div_one_sub_of_interval h0 h1)
theorem rpow_near {x c η : ℝ} (h0 : 0 ≤ x) (h : x ≤ c) (hc : 1 / 2 ^ 76 ≤ c) (η0 : 0 ≤ η) (η1 : 76 * η < 1) :
    x ^ (1 - η) ≤ c * (1 / (1 - 76 * η)) := by
  have p : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have l : -76 ≤ log c := by
    have := log_le_log (by norm_num) hc
    rw [one_div, log_inv, log_pow] at this
    push_cast at this; linarith [log_two_lt_d9]
  refine (rpow_le_rpow h0 h (by linarith)).trans ?_
  rw [rpow_sub p, rpow_one, div_eq_mul_inv, ← rpow_neg p.le, rpow_def_of_pos p]
  exact mul_le_mul_of_nonneg_left (exp_le (by nlinarith) (by positivity) η1) p.le
theorem tiny : 0 ≤ ec * cell ∧ ec * cell ≤ 1 / 2 ^ 499 := by
  have e : ec ≤ 2 := by unfold ec eps; norm_num
  have c : cell ≤ 1 / 2 ^ 500 := (zpow_le_zpow_right₀ one_le_two (show (-2000 : ℤ) ≤ -500 by norm_num)).trans (by norm_num)
  have c0 : 0 ≤ cell := zpow_nonneg zero_le_two _
  have e0 : 0 ≤ ec := zero_le_one.trans one_le_ec
  exact ⟨mul_nonneg e0 c0, (mul_le_mul e c c0 zero_le_two).trans (by norm_num)⟩
theorem fresh_le (L : Mild v B) (hB : 2 ^ 88 ≤ B) {m : ℕ} (hm : m ≤ 2 ^ 83) : let ε := ec * cell
    0 ≤ v.freshX 1 (8 * m + 8) m ε ∧ v.freshX 1 (8 * m + 8) m ε ≤ 1 / 2 ^ 137 ∧ v.freshE 1 (8 * m + 8) m ε ≤ 1 / 2 ^ 274 := by
  obtain ⟨a, b, c⟩ := L.fresh 1 (by norm_num) (8 * m + 8) (by omega) m _ tiny.1
  have m' : (m : ℝ) ≤ 2 ^ 83 := by exact_mod_cast hm
  have s : 2 ^ 141 * (m : ℝ) * (ec * cell) ≤ 1 / 2 ^ 274 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left m' (by norm_num)) tiny.2 tiny.1 (by norm_num)).trans (by norm_num)
  exact ⟨a, b.trans (sqrt_le (by norm_num) (s.trans (by norm_num))), c.trans s⟩
theorem unset_le (hκ : 1 ≤ κ) (L : Mild v B) (hB : 2 ^ 88 ≤ B) {F : Rest.Core.Frame} {φ : Figures} (hn : F.na ≤ 1000 * 2 ^ 64) (ht : F.tries = 512)
    (he : φ.e = ec) (hc : φ.cell = cell) {E} (st : endAdv F v E ≤ κ * (1 / 2 ^ 73) + 1 / 2 ^ 86) :
    unsetBound F φ v E ≤ κ * (801 / 100 / 2 ^ 76) := by
  have hm : F.na * (F.tries + 1) ≤ 2 ^ 83 := by rw [ht]; omega
  obtain ⟨a, b, c⟩ := fresh_le L hB hm
  simp only [unsetBound, he, hc]
  generalize F.na * (F.tries + 1) = m at *
  have m' : (m : ℝ) ≤ 2 ^ 83 := by exact_mod_cast hm
  have μ0 : 0 ≤ 2 * (m : ℝ) * ec * cell := by rw [mul_assoc]; exact mul_nonneg (by positivity) tiny.1
  have μ : 2 * (m : ℝ) * ec * cell ≤ 1 / 2 ^ 414 := by
    rw [mul_assoc]; exact (mul_le_mul (mul_le_mul_of_nonneg_left m' zero_le_two) tiny.2 tiny.1 (by norm_num)).trans (by norm_num)
  obtain ⟨x0, x1⟩ := L.hideX 1 (by norm_num) 8 _ μ0
  obtain ⟨e0, e1⟩ := L.hideE 1 (by norm_num) 8 (by omega) _ μ0
  have x2 := x1.trans (mul_le_mul_of_nonneg_left (sqrt_le (A := 1 / 2 ^ 207) (by norm_num) (μ.trans (by norm_num))) (by norm_num))
  have e2 := e1.trans (mul_le_mul_of_nonneg_left μ (by norm_num))
  rw [abs_of_nonneg x0, abs_of_nonneg e0]
  generalize v.hideX 1 8 _ = x at *
  generalize v.hideE 1 8 _ = e at *
  have r := root_at hκ (A := 283 / 100 / 2 ^ 38) (by norm_num) ((add_le_add st c).trans (by linarith only [hκ])) a b
  have s : √(1 + e) ≤ 2 := sqrt_le zero_le_two (by linarith [show (2 : ℝ) ^ 141 * (1 / 2 ^ 414) ≤ 1 by norm_num])
  have t : x * √(1 + e) ≤ 2 ^ 78 * (1 / 2 ^ 207) * 2 := mul_le_mul x2 s (sqrt_nonneg _) (by norm_num)
  have u : x ^ 2 ≤ (2 ^ 78 * (1 / 2 ^ 207)) ^ 2 := pow_le_pow_left₀ x0 x2 2
  refine (add_le_add r (add_le_add (add_le_add e2 (show 2 * x * √(1 + e) ≤ 2 * (2 ^ 78 * (1 / 2 ^ 207) * 2) by linarith)) u)).trans ?_
  linarith only [hκ]
theorem ending_le (hκ : 1 ≤ κ) {flip : ℕ} (hf : flip ≤ 3500) {x U : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ κ * (1 / 2 ^ 73)) (u0 : 0 ≤ U)
    (u1 : U ≤ κ * (801 / 100 / 2 ^ 76)) (weak) :
    0 ≤ ending flip x U weak ∧ ending flip x U weak ≤ κ * (3605 / 100 / 2 ^ 76) := by
  have f : (flip : ℝ) ≤ 3500 := by exact_mod_cast hf
  cases weak
  · simp only [ending, Bool.false_eq_true, if_false]
    exact ⟨by positivity, (show _ ≤ (1 + 1 / 2 ^ 20 : ℝ) * ((1 + 1 / 2 ^ 14) * (κ * (1 / 2 ^ 73) + 1 / 2 ^ 218 + (1 + 1 / 2 ^ 31) *
      (3500 / 1000 * ((1 + 1 / 2 ^ 20) * (κ * (801 / 100 / 2 ^ 76))) + 1 / 2 ^ 307))) by gcongr).trans (by linarith only [hκ])⟩
  · simp only [ending, if_true]
    exact ⟨by positivity, (show _ ≤ (1 + 1 / 2 ^ 20 : ℝ) * ((1 + 1 / 2 ^ 14) * (κ * (1 / 2 ^ 73) + 1 / 2 ^ 218 +
      κ * (801 / 100 / 2 ^ 76))) by gcongr).trans (by linarith only [hκ])⟩
theorem plain_small (hκ : 1 ≤ κ) (L : Mild v B) (hB : 2 ^ 88 ≤ B) {X : ℝ} {k Λ m : ℕ} (hk : k ≤ 10001) (hΛ : Λ ≤ 400) (hm : m ≤ 2 ^ 83)
    (x0 : 0 ≤ X) (x1 : X ≤ κ * (3606 / 100 / 2 ^ 76)) : plain k Λ 1024 X v m ≤ κ * (698 / 10 / 2 ^ 76) := by
  obtain ⟨a, b, c⟩ := fresh_le L hB hm
  have k' : (k : ℝ) ≤ 10001 := by exact_mod_cast hk
  have Λ' : (Λ : ℝ) ≤ 400 := by exact_mod_cast hΛ
  have e₁ : exp (k / 128000) ≤ 1 / (1 - 10001 / 128000) := exp_le (by linarith) (by norm_num) (by norm_num)
  have e₂ : exp (Λ / (1024 : ℕ)) ≤ 1 / (1 - 400 / 1024) := exp_le (by push_cast; linarith) (by norm_num) (by norm_num)
  have r₁ := rpow_near (η := 1 / (1024 : ℕ)) x0 x1 (by linarith only [hκ]) (by norm_num) (by norm_num)
  have r₂ := root_at hκ (A := 8 / 2 ^ 38) (by norm_num)
    ((add_le_add (mul_le_mul e₂ r₁ (rpow_nonneg x0 _) (by norm_num)) c).trans (by linarith only [hκ])) a b
  have r₃ := rpow_near (c := κ * (6401 / 100 / 2 ^ 76)) (η := 1 / 16384) (sq_nonneg _) (r₂.trans (by linarith only [hκ]))
    (by linarith only [hκ]) (by norm_num) (by norm_num)
  exact (add_le_add le_rfl (mul_le_mul e₁ r₃ (rpow_nonneg (sq_nonneg _) _) (by norm_num))).trans (by linarith only [hκ])
theorem entryFlags : rows.length ≤ tableFlags.length ∧ ∀ x ∈ rows.zip tableFlags, (∀ y ∈ x.2.lam, y.1 ≤ 400) ∧ x.2.flip ≤ 3500 := by
  decide +kernel
theorem many_end (hκ : 1 ≤ κ) (L : Mild v B) (hB : 2 ^ 88 ≤ B) {ρ : Row} (hl : ρ ∈ rows) {W : World ρ.n} (hq : W.qS ≤ 2 ^ 64) (hC : W.C.card < ρ.t)
    {C' : PieceSet (Masked.setting ρ W)} {D weak}
    (hG : Piece.problem ρ.dist ρ.family ((toGrid (Many.frame ρ W 512) (.claim weak)).run ((Many.toIdeal C').run D)) ≤ κ * (1 / 2 ^ 73))
    (hS : endAdv (Many.frame ρ W 512) v ((Many.toIdeal C').run D) ≤ κ * (1 / 2 ^ 73) + 1 / 2 ^ 86) :
    let y := Many.bound C' (figFlags ρ 1024) (ec - 1) (fR (ofRow ρ) 1024 (ofRow ρ).bmax) 512 v D weak
    0 ≤ y ∧ y ≤ κ * (698 / 10 / 2 ^ 76) := by
  obtain ⟨x, hx⟩ : ∃ x, (ρ, x) ∈ rows.zip tableFlags := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    exact ⟨tableFlags[i]'(hi.trans_le entryFlags.1), List.mem_iff_getElem.2 ⟨i, by
      rw [List.length_zip]; exact lt_min hi (hi.trans_le entryFlags.1), List.getElem_zip⟩⟩
  obtain ⟨l, f⟩ := entryFlags.2 _ hx
  obtain ⟨-, t, k, -⟩ := rest_flags _ hx
  have n : W.qS * ρ.K ≤ 1000 * 2 ^ 64 := by rw [mul_comm]; exact Nat.mul_le_mul k hq
  have u1 := unset_le (F := Many.frame ρ W 512) (φ := figFlags ρ (order false)) hκ L hB n rfl rfl rfl hS
  obtain ⟨e0, e1⟩ := ending_le hκ f (by cases ρ.dist <;> exact abs_nonneg _) hG (unset_nonneg _ _) u1 weak
  obtain ⟨len, pl⟩ := plainFlags.2 (ρ, x) hx
  have c : W.C.card < x.lam.length := len ▸ hC
  have := pl W false hq _ (List.getElem?_eq_getElem c) C' v D weak (fresh_le L hB (n.trans (by norm_num))).1
  have most : Many.most ρ W * ρ.K ≤ 10 * 1000 := Nat.mul_le_mul ((min_le_left _ _).trans t) k
  refine ⟨add_nonneg (add_nonneg (zpow_nonneg zero_le_two _) (zpow_nonneg zero_le_two _))
    (mul_nonneg (exp_pos _).le (rpow_nonneg (sq_nonneg _) _)), ?_⟩
  rw [show (1024 : ℝ) = (order false : ℕ) by norm_num [order]]
  exact this.trans (plain_small hκ L hB (show Many.most ρ W * ρ.K + 1 ≤ 10001 by omega) (l _ (List.getElem_mem c)) (n.trans (by norm_num))
    (mul_nonneg (by norm_num) e0) ((mul_le_mul_of_nonneg_left e1 (by norm_num)).trans (by linarith only [hκ])))
theorem many_le (hκ : 1 ≤ κ) (L : Mild v B) (hB : 2 ^ 88 ≤ B) {ρ : Row} (hl : ρ ∈ rows) {W : World ρ.n} (hq : W.qS ≤ 2 ^ 64) (hC : W.C.card < ρ.t)
    {C' : PieceSet (Masked.setting ρ W)} {D weak}
    (hG : Piece.problem ρ.dist ρ.family ((toGrid (Many.frame ρ W 512) (.claim weak)).run ((Many.toIdeal C').run D)) ≤ κ * (1 / 2 ^ 73))
    (hS : selfTarget ((toSis (Many.frame ρ W 512)).run ((Many.toIdeal C').run D)) ≤ κ * (1 / 2 ^ 73)) :
    let y := Many.bound C' (figFlags ρ 1024) (ec - 1) (fR (ofRow ρ) 1024 (ofRow ρ).bmax) 512 v D weak
    0 ≤ y ∧ y ≤ κ * (698 / 10 / 2 ^ 76) :=
  many_end hκ L hB hl hq hC hG ((min_le_left _ _).trans (hS.trans (by norm_num)))
end Rime.Estimates.Num
