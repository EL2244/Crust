import RecursiveVerifier.WideFront
import RecursiveVerifier.BuiltFieldVerifier
import RecursiveVerifier.ClosedTables
/-! The wide front at the field and coins of the instance. -/
open Finset Classical
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP TowerProofs.HiddenFolds TowerField
def rvK (i : ℕ) : K := [0xa181e7d66f5ff795, 0xb973d466f5c9d0ca, 0x5eed70a1716ac784, 0x461f4311ebfce0da].getD i 0
def thK (i : ℕ) : K := [0xb78381df676d4d1b, 0xfd6b7ae67ee16d1b, 0xb91a0f2e9713ec10, 0xb91a0f2e9713ec11].getD i 0
noncomputable def lcW : LC FF := ⟨ptE, fun i => ek (rvK i), fun i => ek (thK i)⟩
theorem lag1 {n d} (l : n ≤ 31) (h : d < 2 ^ n) : lcW.lag n (ptE d) d = 1 := by
  have := om_der cantor n l d (h.trans_le (Nat.pow_le_pow_right two_pos (by omega))); rw [if_pos h, ← mul_prod_erase _ _ (mem_range.2 h), if_pos rfl, one_mul] at this
  exact (prod_congr rfl fun e m => by rw [if_neg (mem_erase.1 m).1, CharTwo.sub_eq_add]; rfl).trans this
theorem lcW_ok : lcW.OK := ⟨fun _ => lag1 (n := 7) (by omega), fun _ => lag1 (n := 8) (by omega), by simp only [lcW, sum_range_succ, sum_range_zero, zero_add, ← ek_xor]; exact (congrArg ek (by decide)).trans ek_1, fun i a k b l c => by
  simp only [lcW, sum_range_succ, sum_range_zero, zero_add, ← ek_mul, ← ek_sq, ← ek_xor]
  rw [(by decide +kernel : ∀ i < 4, ∀ k < 4, ∀ l < 4, let y := kmul (thK i) (kmul (rvK k) (rvK l)); ksq 0 y ^^^ ksq 1 y ^^^ ksq 2 y ^^^ ksq 3 y ^^^ ksq 4 y ^^^ ksq 5 y ^^^ ksq 6 y ^^^ ksq 7 y = if k = i ∧ l = i then 1#64 else 0#64) i a k b l c]
  split; exacts [ek_1, ek_0]⟩
theorem xw0 (i) : xw (0 : FF) i = if i = 0 then 1 else 0 := by
  induction i using Nat.strong_induction_on with | _ i ih =>
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · by_cases z : j = 0; simp [z, xw_zero]
    rw [(xw_two _ j).1, show σ (0 : FF) = 0 by simp [σ], ih j (by omega), if_neg z, if_neg (by omega)]
  · simp [(xw_two _ j).2]
theorem xw_om : ∀ n ≤ 31, ∀ i, ∑ d ∈ range (2 ^ n), xw (ptE d) i = if i = 2 ^ n - 1 then 1 else 0
  | 0, _, i => by simpa [ptE, TowerProofs.om] using xw0 i
  | n + 1, l, i => by
    have p : 2 ^ n ≤ 2 ^ 30 := Nat.pow_le_pow_right two_pos (by omega)
    have q := Nat.two_pow_pos n
    have s : ∀ d ∈ range (2 ^ n), σ (ptE (2 * d)) = ptE d ∧ σ (ptE (2 * d + 1)) = ptE d := fun d m => have := mem_range.1 m
      ⟨(om_shift cantor (by omega)).trans (congrArg _ (by omega)), (om_shift cantor (by omega)).trans (congrArg _ (by omega))⟩
    rw [TowerProofs.sum_pow, pow_succ]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [if_neg (by omega)]; exact sum_eq_zero fun d m => by rw [(xw_two _ j).1, (xw_two _ j).1, (s d m).1, (s d m).2, CharTwo.add_self_eq_zero]
    · rw [if_congr (show _ ↔ j = 2 ^ n - 1 by omega) rfl rfl, ← xw_om n (by omega)]; refine sum_congr rfl fun d m => ?_
      rw [(xw_two _ j).2, (xw_two _ j).2, (s d m).1, (s d m).2, show ptE (2 * d + 1) = ptE (2 * d) + 1 from om_odd cantor d, ← add_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, one_mul]
theorem rev14 (R) (h : R < 16384) : TowerProofs.IndexMaps.brev 14 R < 16384 ∧ TowerProofs.IndexMaps.brev 14 (TowerProofs.IndexMaps.brev 14 R) = R := by
  have := (by decide +kernel : ∀ a < 128, ∀ b < 128, TowerProofs.IndexMaps.brev 14 (a + 128 * b) < 16384 ∧ TowerProofs.IndexMaps.brev 14 (TowerProofs.IndexMaps.brev 14 (a + 128 * b)) = a + 128 * b) (R % 128) (by omega) (R / 128) (by omega)
  rwa [Nat.mod_add_div] at this
/-- kappa: the low halves of output blocks 2, 3; theta: the state; rho': block 1 -/
noncomputable def c0 (c : Cl) : Option ((Fin 8 → KK) × FF × FF) := some (fun a => iK (cw c (12 + a + 4 * (a / 4))), el c 0, el c 4)
variable [Fintype Cl] {δ : ℝ}
theorem c0_le {ε} (d : δ ≤ ε) : Draw ε δ c0 := tot (Sum.elim (fun a : Fin 8 => 12 + a.1 + 4 * (a.1 / 4)) (Sum.elim (fun i : Fin 3 => i.1) fun i : Fin 3 => 4 + i))
  ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.piCongrRight fun _ => eK).prodCongr ((Equiv.sumArrowEquivProdArrow _ _ _).trans (e3.prodCongr e3))))
  (by rintro (i | i | i) (j | j | j) <;> simp [Fin.ext_iff] <;> omega) (by rintro (i | i | i) <;> simp <;> omega) d
@[reducible] noncomputable def wf (N : Fr FF Cl) (lt : ℕ) : Wf KK FF Cl := ⟨N, lcW, lt, TowerProofs.IndexMaps.brev 14, c0⟩
/-- round error (2^(3 (nb - 5)) + 2^31) / 2^192 for each member of the list -/
theorem wf_ok {N : Fr FF Cl} {lt} (h : N.OK δ) (z : N.zb = 0 ∧ N.nb = lt + 11) (mb : ∀ q r y, 6 ≤ r / 128 % 8 → N.Mb q r y = 0) (d : (2 ^ (3 * (lt + 6)) + 2 ^ 31) / 2 ^ 192 ≤ δ) : (wf N lt).OK δ :=
  ⟨h, lcW_ok, z, fun i _ => xw_om 8 (by omega) i, rev14, mb, c0_le (le_trans (le_of_eq (by rw [card_KK, card_FF, div_pow, ← pow_mul', add_div]; norm_num)) d)⟩
/-- the gate point of the code is the reversed list of coins -/
theorem mle_rev {s : List FF} (l : s.length = 14) (f : ℕ → FF) : mle s (fun R => f (TowerProofs.IndexMaps.brev 14 R)) = mle s.reverse f := by
  have b := rev14
  rw [mle_eq, mle_eq, ip, ip, List.length_reverse, l]
  exact sum_nbij' (TowerProofs.IndexMaps.brev 14) (TowerProofs.IndexMaps.brev 14) (fun i m => mem_range.2 (b i (mem_range.1 m)).1) (fun i m => mem_range.2 (b i (mem_range.1 m)).1) (fun i m => (b i (mem_range.1 m)).2) (fun i m => (b i (mem_range.1 m)).2)
    fun i m => by rw [← eqT_rev s i (l ▸ mem_range.1 m), l]
#print axioms wf_ok
end RecursiveVerifier
