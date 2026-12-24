import Rime.Mldsa87.Masked.Proof.Bound.SmallGain
import Rime.Mldsa87.Proof.FewerAttempts.Entries
open Rime.Mldsa87.MaskedForm.Constants Rime.Mldsa87.MaskedForm.Numbers
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Mldsa87.MaskedForm.Bound
open Real Shared.Games Common Rime.Mldsa87.MaskedForm.Core
variable {v : Gains} {B : ℕ}
theorem tiny : 0 ≤ ec * cell ∧ ec * cell ≤ 1 / 2 ^ 499 := by
  have e : ec ≤ 2 := by unfold ec eps; norm_num
  have c : cell ≤ 1 / 2 ^ 500 := (zpow_le_zpow_right₀ one_le_two (show (-2600 : ℤ) ≤ -500 by norm_num)).trans (by norm_num)
  have c0 : 0 ≤ cell := zpow_nonneg zero_le_two _
  have e0 : 0 ≤ ec := by unfold ec eps; norm_num
  exact ⟨mul_nonneg e0 c0, (mul_le_mul e c c0 zero_le_two).trans (by norm_num)⟩
theorem fresh_le (L : Low v B) (hB : 2 ^ 85 ≤ B) {m : ℕ} (hm : m ≤ 2 ^ 81) : let ε := ec * cell
    0 ≤ v.freshX 1 (8 * m + 8) m ε ∧ v.freshX 1 (8 * m + 8) m ε ≤ 1 / 2 ^ 138 ∧ v.freshE 1 (8 * m + 8) m ε ≤ 1 / 2 ^ 276 := by
  obtain ⟨a, b, c⟩ := L.fresh 1 (by norm_num) (8 * m + 8) (by omega) m _ tiny.1
  have m' : (m : ℝ) ≤ 2 ^ 81 := by exact_mod_cast hm
  have s : 2 ^ 142 * (m : ℝ) * (ec * cell) ≤ 1 / 2 ^ 276 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left m' (by norm_num)) tiny.2 tiny.1 (by norm_num)).trans (by norm_num)
  exact ⟨a, b.trans (sqrt_le (by norm_num) (s.trans (by norm_num))), c.trans s⟩
theorem unset_le (L : Low v B) (hB : 2 ^ 85 ≤ B) {F : Core.Frame} {φ : Figures} (hn : F.na ≤ 2 ^ 72) (ht : F.tries = 480)
    (he : φ.e = ec) (hc : φ.cell = cell) {E} (st : selfTarget ((toSis F).run E) ≤ 1 / 2 ^ 75) :
    0 ≤ unsetBound F φ v E ∧ unsetBound F φ v E ≤ 203 / 100 / 2 ^ 76 := by
  refine ⟨by unfold unsetBound; exact add_nonneg (sq_nonneg _) (add_nonneg (add_nonneg (abs_nonneg _)
    (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (sqrt_nonneg _))) (sq_nonneg _)), ?_⟩
  have hm : F.na * (F.tries + 1) ≤ 2 ^ 81 := by rw [ht]; omega
  obtain ⟨a, b, c⟩ := fresh_le L hB hm
  replace st : endAdv F v E ≤ 1 / 2 ^ 75 := (min_le_left _ _).trans st
  simp only [unsetBound, he, hc]
  generalize F.na * (F.tries + 1) = m at *
  have m' : (m : ℝ) ≤ 2 ^ 81 := by exact_mod_cast hm
  have μ0 : 0 ≤ 2 * (m : ℝ) * ec * cell := by rw [mul_assoc]; exact mul_nonneg (by positivity) tiny.1
  have μ : 2 * (m : ℝ) * ec * cell ≤ 1 / 2 ^ 417 := by
    rw [mul_assoc]; exact (mul_le_mul (mul_le_mul_of_nonneg_left m' zero_le_two) tiny.2 tiny.1 (by norm_num)).trans (by norm_num)
  obtain ⟨x0, x1⟩ := L.hideX 1 (by norm_num) 8 _ μ0
  obtain ⟨e0, e1⟩ := L.hideE 1 (by norm_num) 8 (by omega) _ μ0
  have x2 := x1.trans (mul_le_mul_of_nonneg_left (sqrt_le (A := 1 / 2 ^ 198) (by norm_num) (μ.trans (by norm_num))) (by norm_num))
  have e2 := e1.trans (mul_le_mul_of_nonneg_left μ (by norm_num))
  rw [abs_of_nonneg x0, abs_of_nonneg e0]
  generalize v.hideX 1 8 _ = x at *
  generalize v.hideE 1 8 _ = e at *
  have r := root_le (A := 142 / 100 / 2 ^ 38) (by norm_num) ((add_le_add st c).trans (by norm_num)) a b
  have s : √(1 + e) ≤ 2 := sqrt_le zero_le_two (by linarith [show (2 : ℝ) ^ 141 * (1 / 2 ^ 417) ≤ 1 by norm_num])
  have t : x * √(1 + e) ≤ 2 ^ 78 * (1 / 2 ^ 198) * 2 := mul_le_mul x2 s (sqrt_nonneg _) (by norm_num)
  have u : x ^ 2 ≤ (2 ^ 78 * (1 / 2 ^ 198)) ^ 2 := pow_le_pow_left₀ x0 x2 2
  refine (add_le_add r (add_le_add (add_le_add e2 (show 2 * x * √(1 + e) ≤ 2 * (2 ^ 78 * (1 / 2 ^ 198) * 2) by linarith)) u)).trans ?_
  norm_num
theorem ending_le {flip : ℕ} (hf : flip ≤ 6687) {x U : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2 ^ 75) (u0 : 0 ≤ U) (u1 : U ≤ 203 / 100 / 2 ^ 76) (weak) :
    0 ≤ Num.ending flip x U weak ∧ Num.ending flip x U weak ≤ 1558 / 100 / 2 ^ 76 := by
  have f : (flip : ℝ) ≤ 6687 := by exact_mod_cast hf
  cases weak
  · simp only [Num.ending, Bool.false_eq_true, if_false]
    exact ⟨by positivity, (show _ ≤ (1 + 1 / 2 ^ 19 : ℝ) * (1 / 2 ^ 75 + 1 / 2 ^ 249 + (1 + 1 / 2 ^ 35) *
      (6687 / 1000 * ((1 + 1 / 2 ^ 19) * (203 / 100 / 2 ^ 76)) + 1 / 2 ^ 437)) by gcongr).trans (by norm_num)⟩
  · simp only [Num.ending, if_true]
    exact ⟨by positivity, (show _ ≤ (1 + 1 / 2 ^ 19 : ℝ) * (1 / 2 ^ 75 + 1 / 2 ^ 249 + 203 / 100 / 2 ^ 76) by gcongr).trans (by norm_num)⟩
theorem plain_le (L : Low v B) (hB : 2 ^ 85 ≤ B) {P X : ℝ} {k Λ o m : ℕ} (hP : 1 / 2 ≤ P) (hk : k ≤ 1921) (ho : 64 ≤ o) (hΛ : 64 * Λ ≤ 4776 * o)
    (hm : m ≤ 2 ^ 72) (x0 : 0 ≤ X) (x1 : X ≤ 1559 / 100 / 2 ^ 76) : Num.plain P k Λ o X v m ≤ 1547 / 10 / 2 ^ 76 := by
  obtain ⟨a, b, c⟩ := fresh_le L hB (hm.trans (by norm_num))
  have k' : (k : ℝ) ≤ 1921 := by exact_mod_cast hk
  have Λ' : (64 : ℝ) * Λ ≤ 4776 * o := by exact_mod_cast hΛ
  have o' : (64 : ℝ) ≤ o := by exact_mod_cast ho
  have η : 1 / (o : ℝ) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) o'
  have e₁ : exp (k / 94000) ≤ 1 / (1 - 1921 / 94000) := exp_le (by linarith) (by norm_num) (by norm_num)
  have e₂ : exp (Λ / 100 / o) ≤ 215 / 100 :=
    (exp_parts (y := 4665 / 100000) 16 (by rw [div_le_iff₀ (by linarith)]; push_cast; linarith) (by norm_num) (by norm_num)).trans (by norm_num)
  have r₁ := rpow_by (η := 1 / o) (E := 2251 / 1000) 73 x0 x1 (by norm_num) (by positivity) (η.trans (by norm_num))
    ((exp_parts (y := 4942 / 100000) 16 (by push_cast; linarith) (by norm_num) (by norm_num)).trans (by norm_num))
  have r₂ := root_le (A := 869 / 100 / 2 ^ 38) (by norm_num)
    ((add_le_add (mul_le_mul e₂ r₁ (rpow_nonneg x0 _) (by norm_num)) c).trans (by norm_num)) a b
  have r₃ := rpow_by (c := 7552 / 100 / 2 ^ 76) (η := 1 / 16384) 70 (sq_nonneg _) (r₂.trans (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num) (exp_le (y := 3 / 1000) (by norm_num) (by norm_num) (by norm_num))
  have p : 1 / P ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  exact (mul_le_mul p (add_le_add le_rfl (mul_le_mul e₁ r₃ (rpow_nonneg (sq_nonneg _) _) (by norm_num)))
    (add_nonneg (by norm_num) (mul_nonneg (exp_pos _).le (rpow_nonneg (sq_nonneg _) _))) zero_le_two).trans (by norm_num)
theorem sizesMasked : ∀ ρ ∈ allowed, ρ.K ≤ 240 ∧ ρ.n ≤ 8 ∧ 1 ≤ ρ.t ∧ ρ.t ≤ 8 := by decide +kernel
theorem entriesMasked : ∀ x ∈ Num.entries, (∀ y ∈ x.2.lam, 64 * y.1 ≤ 4776 * Num.order x.1 false) ∧ 64 ≤ Num.order x.1 false ∧
    x.2.flip ≤ 6687 := Num.entries_of fun x h _ _ _ => (by decide +kernel : ∀ x ∈ rows.zip Num.table,
      (∀ y ∈ x.2.lam, 64 * y.1 ≤ 4776 * Num.order x.1 false) ∧ 64 ≤ Num.order x.1 false ∧ x.2.flip ≤ 6687) x h
theorem chosen_order (ρ : Row) : (chosen ρ).a = Num.order ρ false := by
  simp only [chosen, Num.order]; split_ifs <;> simp_all
theorem many_le (pl : Num.Plain) (L : Low v B) (hB : 2 ^ 85 ≤ B) {ρ : Row} (hl : ρ ∈ allowed) {W : World ρ.n} (hq : W.qS ≤ 2 ^ 64)
    (hC : W.C.card < ρ.t) (hP : 1 / 2 ≤ passRate (Masked.setting ρ W)) {C' : PieceSet (Masked.setting ρ W)} {D weak}
    (H : HardBox (Many.frame ρ W 480) weak ((Many.toIdeal C').run D) (1 / 2 ^ 75)) :
    let y := Many.bound C' (figMasked ρ (chosen ρ).a) (ec - 1) (fR (ofRow ρ) (chosen ρ).a (ofRow ρ).bmax) 480 v D weak
    0 ≤ y ∧ y ≤ 1547 / 10 / 2 ^ 76 := by
  obtain ⟨k, -, -, t⟩ := sizesMasked ρ hl
  obtain ⟨x, hx⟩ := Num.entry_of ρ hl
  obtain ⟨l, o, f⟩ := entriesMasked _ hx
  have n := (Nat.mul_le_mul hq k).trans (show 2 ^ 64 * 240 ≤ 2 ^ 72 by norm_num)
  obtain ⟨u0, u1⟩ := unset_le (F := Many.frame _ W 480) (φ := figMasked _ (Num.order _ false)) L hB n rfl rfl rfl H.2
  obtain ⟨e0, e1⟩ := ending_le f (abs_nonneg _) H.1 u0 u1 weak
  obtain ⟨len, pl⟩ := pl.2 _ hx
  have c : W.C.card < x.lam.length := len ▸ hC
  have := pl W false hq _ (List.getElem?_eq_getElem c) C' v D weak (fresh_le L hB (n.trans (by norm_num))).1
  have most := Nat.mul_le_mul ((min_le_left _ _).trans t : Many.most _ W ≤ 8) k
  refine ⟨mul_nonneg (by positivity) (add_nonneg (add_nonneg (zpow_nonneg zero_le_two _) (zpow_nonneg zero_le_two _))
    (mul_nonneg (exp_pos _).le (rpow_nonneg (sq_nonneg _) _))), ?_⟩
  rw [chosen_order]
  exact this.trans (plain_le L hB hP (Nat.succ_le_succ most) o (l _ (List.getElem_mem c)) n (mul_nonneg (by norm_num) e0)
    ((mul_le_mul_of_nonneg_left e1 (by norm_num)).trans (by norm_num)))
end Rime.Mldsa87.MaskedForm.Bound
