import Rime.Mldsa87.Proof.Bound.Small
import Rime.Mldsa87.Proof.HashBytes.SmallGain
import Rime.Mldsa87.Proof.HashBytes.SmallKey
import Rime.Mldsa87.Proof.HashBytes.WitSpec
noncomputable section
set_option exponentiation.threshold 4000
namespace Rime.Mldsa87.Joined
open Classical Real Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Stamped Rime.Mldsa87.Wide
open Rime.Mldsa87.Bound (Low LowM chosen chosen_ok row_facts sessions_small width_le work_le keyed keyCalls)
theorem weight_le (whole : Bool) (k : ℕ) : Wide.weight whole k ≤ k + 1 := by unfold Wide.weight; split_ifs <;> omega
theorem small_of (Q : Quantum) (lines : Lines) : Small := by
  intro e he W w whole C' ld Cn _ _ O y A q d h N wired f cap keeps cl hP H
  obtain ⟨w', caps, sends⟩ := keeps
  have hN : N ≤ 2 ^ 93 := w'.2.2.2.2
  obtain ⟨fine, km, -, h2, -⟩ := Num.holds e he
  obtain ⟨hK, -, hn5, -, -, -, -, -, hw, hws, -⟩ := row_facts e he
  have u := (Q e.row W Cn C' ld (chosen e.high O y) fine km f (chosen_ok h2 cl.1 y) (Num.Listed.of (P := fun e => Streamed.Bases e.row) (fun e h => (lines e h).1) (fun _ _ h => h) e he) w whole wired A q d h N caps sends).1
  have L := low_looks w'
  have LM := lowM_looks w'
  have wd : width (setting e.row W) ≤ 8 := width_le hn5
  have kc : keyCalls e.row N ≤ 2 ^ 107 :=
    le_trans (Nat.mul_le_mul (show signerWork e.row + 1 ≤ 2 ^ 13 by omega) (show N + 2 ≤ 2 ^ 94 by omega)) (by norm_num : 2 ^ 13 * 2 ^ 94 ≤ 2 ^ 107)
  have wl := weight_le whole
  have L₀ := L.under (κ' := 31) (B' := 2 ^ 140) (c := Wide.weight whole) (n₀ := 0) (fun k hk => (wl k).trans (by omega)) (by omega)
  have M₀ := LM.under (κ' := 31) (B' := 2 ^ 140) (c := Wide.weight whole) (n₀ := 0) (fun k hk => (wl k).trans (by omega)) (by omega)
  have Lt : Bound.Low (typedGains whole (looks q d h)) 16 (2 ^ 140) :=
    L₀.under (c := (· + 1)) (n₀ := 0) (fun k hk => by omega) (by omega)
  have L₁ : Bound.Low (dealtGains whole (setting e.row W) (signerWork e.row) (looks q d h) N) 16 (2 ^ 139) :=
    L₀.under (c := keyed W) (n₀ := keyCalls e.row N) (fun k hk => max_le (by omega) (by omega)) (by omega)
  have M₁ : LowM (dealtMore W whole (.looks q d h) N) 16 (2 ^ 139) :=
    M₀.under (c := keyed W) (n₀ := keyCalls e.row N) (fun k hk => max_le (by omega) (by omega)) (by omega)
  have L₂ := L₁.under (κ' := 15) (B' := 2 ^ 139) (c := (· + 1)) (n₀ := 0) (fun k hk => by omega) (by omega)
  have M₂ := M₁.under (κ' := 15) (B' := 2 ^ 139) (c := (· + 1)) (n₀ := 0) (fun k hk => by omega) (by omega)
  have gr : growth W whole (.looks q d h) N ≤ 8 * (chosen e.high O y).s ^ 2 := by
    have nS : Share.mine e.row (N + 2) ≤ 2 ^ 110 :=
      le_trans (Nat.mul_le_mul hws (show N + 2 + 2 ≤ 2 ^ 98 by omega)) (by norm_num : 2 ^ 12 * 2 ^ 98 ≤ 2 ^ 110)
    have M₃ := M₂.under (κ' := 14) (B' := 2 ^ 138) (c := Share.profile) (n₀ := Share.mine e.row (N + 2))
      (fun k hk => by unfold Share.profile; omega) (by omega)
    have M₄ : LowM (Box.moreT (ρ := e.row) (((dealtMore W whole (.looks q d h) N).under (· + 1) 0).under Share.profile
        (Share.mine e.row (N + 2))) (N + 4)) 14 (2 ^ 137) :=
      have nK : (e.row.K + 1) * (N + 4 + 2) ≤ 2 ^ 102 :=
        (Nat.mul_le_mul (show e.row.K + 1 ≤ 2 ^ 8 by omega) (show N + 4 + 2 ≤ 2 ^ 94 by omega)).trans (by norm_num)
      M₃.under (κ' := 14) (B' := 2 ^ 137) (c := (max · 1)) (n₀ := (e.row.K + 1) * (N + 4 + 2)) (fun k hk => max_le hk (by norm_num))
        (by omega)
    exact (M₄.mark 1 (by norm_num) (N + 8) (by omega)).trans (le_of_eq (by simp [chosen]))
  have c1 : #C'.1 < e.row.t := by
    have e' : #C'.1 = e.row.t - 1 := C'.2
    have := fine.1.1
    omega
  have hC : #W.C < e.row.t := (card_le_card f.sub).trans_lt c1
  have z : 0 < W.qG := by rw [cap.1]; norm_num
  obtain ⟨hk, hs, hA, hS, hn, hu⟩ := H.2.2 0 z
  have S := sessions_small (C' := C') he cap rfl (w := y) (N := N + 2) L₂ M₂ (by omega) cl hP hC hk hs hA hS hn hu
  have sn : signerWork e.row * (N + 2 + 2) ≤ 2 ^ 139 :=
    (Nat.mul_le_mul hw (show N + 2 + 2 ≤ 2 ^ 94 by omega)).trans (by norm_num)
  have R := max_le (show (0 : ℝ) ≤ 2 ^ 157 * (1 / 2 ^ 600) by positivity) (L₁.search 1 (by norm_num) _ sn (1 / 2 ^ 600) (by norm_num))
  have M : calls (setting e.row W) (signerWork e.row) N ≤ 2 ^ 113 :=
    (Nat.mul_le_mul (work_le (G := setting e.row W) hn5 hw) (show N + 2 ≤ 2 ^ 94 by omega)).trans (by norm_num)
  have T : terms w whole C' ld (chosen e.high O y) A.shadow (looks q d h) (.looks q d h) N ≤ 1 / 2 ^ 63 := by
    refine hidden_small (L.under (c := id) (n₀ := 0) (fun k hk => hk.trans (by norm_num)) (by omega)) (by omega) ?_
    rw [add_zero]
    exact add_le_add (whole_small Lt hn5 cap hw hN H.1 ((add_le_add S R).trans (by norm_num)))
      (heading_small Lt hn5 (by omega) H.2.1)
  exact ⟨((u gr).1).trans T, ((u gr).2).trans T⟩
end Rime.Mldsa87.Joined
