import Rime.Proof.Bound.NumTop
import Rime.Proof.Bound.SmallGain
open Rime.Constants Rime.Num
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Bound
open Real Shared.Games Common Rime.Core
variable {v : Gains} {B : ℕ} {κ : ℝ}
theorem tiny : 0 ≤ ec * cell ∧ ec * cell ≤ 1 / 2 ^ 500 := by
  have e : ec ≤ 2 := by unfold ec eps; norm_num
  have c : cell ≤ 1 / 2 ^ 501 := (zpow_le_zpow_right₀ one_le_two (show (-2000 : ℤ) ≤ -501 by norm_num)).trans (by norm_num)
  have c0 : 0 ≤ cell := zpow_nonneg zero_le_two _
  have e0 : 0 ≤ ec := zero_le_one.trans one_le_ec
  exact ⟨mul_nonneg e0 c0, (mul_le_mul e c c0 zero_le_two).trans (by norm_num)⟩
theorem fresh_le (L : Low v B) (hB : 2 ^ 85 ≤ B) {m : ℕ} (hm : m ≤ 2 ^ 81) : let ε := ec * cell
    0 ≤ v.freshX 1 (8 * m + 8) m ε ∧ v.freshX 1 (8 * m + 8) m ε ≤ 1 / 2 ^ 139 ∧ v.freshE 1 (8 * m + 8) m ε ≤ 1 / 2 ^ 278 := by
  obtain ⟨a, b, c⟩ := L.fresh 1 (by norm_num) (8 * m + 8) (by omega) m _ tiny.1
  have m' : (m : ℝ) ≤ 2 ^ 81 := by exact_mod_cast hm
  have s : 2 ^ 141 * (m : ℝ) * (ec * cell) ≤ 1 / 2 ^ 278 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left m' (by norm_num)) tiny.2 tiny.1 (by norm_num)).trans (by norm_num)
  exact ⟨a, b.trans (sqrt_le (by norm_num) (s.trans (by norm_num))), c.trans s⟩
theorem unset_le (hκ : 1 ≤ κ) (L : Low v B) (hB : 2 ^ 85 ≤ B) {F : Core.Frame} {φ : Figures} (hn : F.na ≤ 2 ^ 72) (ht : F.tries = 480)
    (he : φ.e = ec) (hc : φ.cell = cell) {E} (st : selfTarget ((toSis F).run E) ≤ κ * (1 / 2 ^ 73)) :
    0 ≤ unsetBound F φ v E ∧ unsetBound F φ v E ≤ κ * (801 / 100 / 2 ^ 76) := by
  refine ⟨by unfold unsetBound; exact add_nonneg (sq_nonneg _) (add_nonneg (add_nonneg (abs_nonneg _)
    (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (sqrt_nonneg _))) (sq_nonneg _)), ?_⟩
  have hm : F.na * (F.tries + 1) ≤ 2 ^ 81 := by rw [ht]; omega
  obtain ⟨a, b, c⟩ := fresh_le L hB hm
  replace st : endAdv F v E ≤ κ * (1 / 2 ^ 73) := (min_le_left _ _).trans st
  simp only [unsetBound, he, hc]
  generalize F.na * (F.tries + 1) = m at *
  have m' : (m : ℝ) ≤ 2 ^ 81 := by exact_mod_cast hm
  have μ0 : 0 ≤ 2 * (m : ℝ) * ec * cell := by rw [mul_assoc]; exact mul_nonneg (by positivity) tiny.1
  have μ : 2 * (m : ℝ) * ec * cell ≤ 1 / 2 ^ 418 := by
    rw [mul_assoc]; exact (mul_le_mul (mul_le_mul_of_nonneg_left m' zero_le_two) tiny.2 tiny.1 (by norm_num)).trans (by norm_num)
  obtain ⟨x0, x1⟩ := L.hideX 1 (by norm_num) 8 _ μ0
  obtain ⟨e0, e1⟩ := L.hideE 1 (by norm_num) 8 (by omega) _ μ0
  have x2 := x1.trans (mul_le_mul_of_nonneg_left (sqrt_le (A := 1 / 2 ^ 209) (by norm_num) (μ.trans (by norm_num))) (by norm_num))
  have e2 := e1.trans (mul_le_mul_of_nonneg_left μ (by norm_num))
  rw [abs_of_nonneg x0, abs_of_nonneg e0]
  generalize v.hideX 1 8 _ = x at *
  generalize v.hideE 1 8 _ = e at *
  have r := root_at hκ (A := 283 / 100 / 2 ^ 38) (by norm_num) ((add_le_add st c).trans (by linarith only [hκ])) a b
  have s : √(1 + e) ≤ 2 := sqrt_le zero_le_two (by linarith [show (2 : ℝ) ^ 141 * (1 / 2 ^ 418) ≤ 1 by norm_num])
  have t : x * √(1 + e) ≤ 2 ^ 78 * (1 / 2 ^ 209) * 2 := mul_le_mul x2 s (sqrt_nonneg _) (by norm_num)
  have u : x ^ 2 ≤ (2 ^ 78 * (1 / 2 ^ 209)) ^ 2 := pow_le_pow_left₀ x0 x2 2
  refine (add_le_add r (add_le_add (add_le_add e2 (show 2 * x * √(1 + e) ≤ 2 * (2 ^ 78 * (1 / 2 ^ 209) * 2) by linarith)) u)).trans ?_
  linarith only [hκ]
theorem ending_le (hκ : 1 ≤ κ) {flip : ℕ} (hf : flip ≤ 3500) {x U : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ κ * (1 / 2 ^ 73)) (u0 : 0 ≤ U)
    (u1 : U ≤ κ * (801 / 100 / 2 ^ 76)) (weak) :
    0 ≤ Num.ending flip x U weak ∧ Num.ending flip x U weak ≤ κ * (3605 / 100 / 2 ^ 76) := by
  have f : (flip : ℝ) ≤ 3500 := by exact_mod_cast hf
  cases weak
  · simp only [Num.ending, Bool.false_eq_true, if_false]
    exact ⟨by positivity, (show _ ≤ (1 + 1 / 2 ^ 19 : ℝ) * (κ * (1 / 2 ^ 73) + 1 / 2 ^ 218 + (1 + 1 / 2 ^ 35) *
      (3500 / 1000 * ((1 + 1 / 2 ^ 19) * (κ * (801 / 100 / 2 ^ 76))) + 1 / 2 ^ 309)) by gcongr).trans (by linarith only [hκ])⟩
  · simp only [Num.ending, if_true]
    exact ⟨by positivity, (show _ ≤ (1 + 1 / 2 ^ 19 : ℝ) * (κ * (1 / 2 ^ 73) + 1 / 2 ^ 218 + κ * (801 / 100 / 2 ^ 76)) by
      gcongr).trans (by linarith only [hκ])⟩
theorem plain_le (hκ : 1 ≤ κ) (L : Low v B) (hB : 2 ^ 85 ≤ B) {P X : ℝ} {k Λ m : ℕ} (hP : 1 / 2 ≤ P) (hk : k ≤ 1251) (hΛ : Λ ≤ 400) (hm : m ≤ 2 ^ 72)
    (x0 : 0 ≤ X) (x1 : X ≤ κ * (361 / 10 / 2 ^ 76)) : Num.plain P k Λ 1024 X v m ≤ κ * (1303 / 10 / 2 ^ 76) := by
  obtain ⟨a, b, c⟩ := fresh_le L hB (hm.trans (by norm_num))
  have k' : (k : ℝ) ≤ 1251 := by exact_mod_cast hk
  have Λ' : (Λ : ℝ) ≤ 400 := by exact_mod_cast hΛ
  have e₁ : exp (k / 128000) ≤ 1 / (1 - 1251 / 128000) := exp_le (by linarith) (by norm_num) (by norm_num)
  have e₂ : exp (Λ / (1024 : ℕ)) ≤ 1 / (1 - 400 / 1024) := exp_le (by push_cast; linarith) (by norm_num) (by norm_num)
  have r₁ := rpow_near (η := 1 / (1024 : ℕ)) x0 x1 (by linarith only [hκ]) (by norm_num) (by norm_num)
  have r₂ := root_at hκ (A := 801 / 100 / 2 ^ 38) (by norm_num)
    ((add_le_add (mul_le_mul e₂ r₁ (rpow_nonneg x0 _) (by norm_num)) c).trans (by linarith only [hκ])) a b
  have r₃ := rpow_near (c := κ * (6417 / 100 / 2 ^ 76)) (η := 1 / 16384) (sq_nonneg _) (r₂.trans (by linarith only [hκ]))
    (by linarith only [hκ]) (by norm_num) (by norm_num)
  have p : 1 / P ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  exact (mul_le_mul p (add_le_add le_rfl (mul_le_mul e₁ r₃ (rpow_nonneg (sq_nonneg _) _) (by norm_num)))
    (add_nonneg (by norm_num) (mul_nonneg (exp_pos _).le (rpow_nonneg (sq_nonneg _) _))) zero_le_two).trans (by linarith only [hκ])
theorem entryOpen : ∀ ℓ ∈ lines, ℓ.K ≤ 125 ∧ ℓ.n ≤ 5 ∧ ∃ x, (ℓ, x) ∈ lines.zip tableOpen ∧ x.low ≤ 400 ∧ x.flip ≤ 3500 := by
  simp [lines, tableOpen]
theorem entryMasked : ∀ ρ ∈ allowed, ρ.K ≤ 250 ∧ ρ.n ≤ 5 ∧ ρ.t ≤ 5 ∧ ∃ x, (ρ, x) ∈ entriesMasked ∧ (∀ y ∈ x.lam, y.1 ≤ 400) ∧ x.flip ≤ 3500 := by
  have d : ∀ p ∈ rows.zip tableMasked, (∀ y ∈ p.2.lam, y.1 ≤ 400) ∧ p.2.flip ≤ 3500 := by decide +kernel
  intro ρ hρ
  obtain ⟨x, m⟩ := Num.entry_of ρ hρ
  have z := allowed_sizes ρ hρ
  exact ⟨by omega, by omega, by omega, x, m,
    Num.entries_of (P := fun p => (∀ y ∈ p.2.lam, y.1 ≤ 400) ∧ p.2.flip ≤ 3500) (fun p hp _ _ _ => d p hp) _ m⟩
theorem single_le (hκ : 1 ≤ κ) (L : Low v B) (hB : 2 ^ 85 ≤ B) {ℓ : Line} (hl : ℓ ∈ lines) {W : World ℓ.n} (hq : W.qS ≤ 2 ^ 64)
    (hP : 1 / 2 ≤ passRate (Open.setting ℓ W)) {D weak}
    (H : HardBox (Single.frame ℓ W (leastM ℓ) 480) weak ((Single.toIdeal ℓ W mark).run D) (κ * (1 / 2 ^ 73))) :
    Single.bound ℓ W mark (figOpen ℓ 1024) vector (leastM ℓ) 480 v D weak ≤ κ * (1303 / 10 / 2 ^ 76) := by
  obtain ⟨k, -, x, hx, l, f⟩ := entryOpen ℓ hl
  have n : W.qS * ℓ.K ≤ 2 ^ 72 := (Nat.mul_le_mul hq k).trans (by norm_num)
  obtain ⟨u0, u1⟩ := unset_le (F := Single.frame ℓ W (leastM ℓ) 480) (φ := figOpen ℓ (Num.order false)) hκ L hB n rfl rfl rfl H.2
  obtain ⟨e0, e1⟩ := ending_le hκ f (abs_nonneg _) H.1 u0 u1 weak
  have := plainOpen.2 (ℓ, x) hx W false hq v D weak (fresh_le L hB (n.trans (by norm_num))).1
  rw [show (1024 : ℝ) = (Num.order false : ℕ) by norm_num [Num.order]]
  exact this.trans (plain_le hκ L hB hP (show ℓ.K + 2 ≤ 1251 by omega) l n e0 (e1.trans (by linarith only [hκ])))
theorem many_le (hκ : 1 ≤ κ) (L : Low v B) (hB : 2 ^ 85 ≤ B) {ρ : Row} (hl : ρ ∈ allowed) {W : World ρ.n} (hq : W.qS ≤ 2 ^ 64) (hC : W.C.card < ρ.t)
    (hP : 1 / 2 ≤ passRate (Masked.setting ρ W)) {C' : PieceSet (Masked.setting ρ W)} {D weak}
    (H : HardBox (Many.frame ρ W 480) weak ((Many.toIdeal C').run D) (κ * (1 / 2 ^ 73))) :
    let y := Many.bound C' (figMasked ρ 1024) (ec - 1) (fR (ofRow ρ) 1024 (ofRow ρ).bmax) 480 v D weak
    0 ≤ y ∧ y ≤ κ * (1303 / 10 / 2 ^ 76) := by
  obtain ⟨k, -, t, x, hx, l, f⟩ := entryMasked ρ hl
  have n : W.qS * ρ.K ≤ 2 ^ 72 := (Nat.mul_le_mul hq k).trans (by norm_num)
  obtain ⟨u0, u1⟩ := unset_le (F := Many.frame ρ W 480) (φ := figMasked ρ (Num.order false)) hκ L hB n rfl rfl rfl H.2
  obtain ⟨e0, e1⟩ := ending_le hκ f (abs_nonneg _) H.1 u0 u1 weak
  obtain ⟨len, pl⟩ := plainMasked.2 (ρ, x) hx
  have c : W.C.card < x.lam.length := len ▸ hC
  have := pl W false hq _ (List.getElem?_eq_getElem c) C' v D weak (fresh_le L hB (n.trans (by norm_num))).1
  have most : Many.most ρ W * ρ.K ≤ 5 * 250 := Nat.mul_le_mul ((min_le_left _ _).trans t) k
  refine ⟨mul_nonneg (by positivity) (add_nonneg (add_nonneg (zpow_nonneg zero_le_two _) (zpow_nonneg zero_le_two _))
    (mul_nonneg (exp_pos _).le (rpow_nonneg (sq_nonneg _) _))), ?_⟩
  rw [show (1024 : ℝ) = (Num.order false : ℕ) by norm_num [Num.order]]
  exact this.trans (plain_le hκ L hB hP (show Many.most ρ W * ρ.K + 1 ≤ 1251 by omega) (l _ (List.getElem_mem c)) n (mul_nonneg (by norm_num) e0)
    ((mul_le_mul_of_nonneg_left e1 (by norm_num)).trans (by linarith only [hκ])))
end Rime.Bound
