import Rime.Mldsa87.Proof.Bound.SmallBox
import Rime.Mldsa87.Proof.Bound.SmallKey
noncomputable section
set_option exponentiation.threshold 4000
namespace Rime.Mldsa87.Bound
open Classical Real Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Stamped
theorem chosen_ok {ρ : Row} {Cn : Type} [Fintype Cn] [Nonempty Cn] {a : ℕ} (ha : 2 ≤ a) {O : Opener ρ Cn} (ok : O.Ok) (w) :
    (chosen a O w).Ok := by
  have l := level_le
  refine ⟨by simp only [chosen]; exact_mod_cast ha, by simp [chosen], by simp [chosen], ok, by simp [chosen], by simp [chosen],
    by simp only [chosen]; norm_num, ?_, ?_⟩
  · simp only [chosen]; linarith [show (16737 / 100 : ℝ) + 3 ≤ 24 * (2 ^ 76) ^ 2 by norm_num]
  · simp only [chosen]; push_cast; norm_num
theorem sized_of (Q : Quantum) : Sized := by
  intro e he W C' ld Cn _ _ O w A q d h N f cap keeps cl hP H
  obtain ⟨w', caps, sends⟩ := keeps
  have hN : N ≤ 2 ^ 93 := w'.2.2.2.2
  obtain ⟨fine, km, -, h2, -⟩ := Num.holds e he
  obtain ⟨hK, -, hn5, -, -, -, -, -, hw, hws, -⟩ := row_facts e he
  have u := Q e.row W Cn C' ld (chosen e.high O w) fine km f (chosen_ok h2 cl.1 w) A q d h N caps sends
  have L := low_looks w'
  have LM := lowM_looks w'
  have wd : width (setting e.row W) ≤ 8 := width_le hn5
  have kc : keyCalls e.row N ≤ 2 ^ 107 :=
    le_trans (Nat.mul_le_mul (show signerWork e.row + 1 ≤ 2 ^ 13 by omega) (show N + 2 ≤ 2 ^ 94 by omega)) (by norm_num : 2 ^ 13 * 2 ^ 94 ≤ 2 ^ 107)
  have L₁ := L.under (κ' := 15) (B' := 2 ^ 139) (c := keyed W) (n₀ := keyCalls e.row N) (fun k hk => max_le (by omega) (by omega))
    (by omega)
  have M₁ := LM.under (κ' := 15) (B' := 2 ^ 139) (c := keyed W) (n₀ := keyCalls e.row N) (fun k hk => max_le (by omega) (by omega))
    (by omega)
  have gr : growth W (.looks q d h) N ≤ 8 * (chosen e.high O w).s ^ 2 := by
    have nS : Share.mine e.row (N + 2) ≤ 2 ^ 110 :=
      le_trans (Nat.mul_le_mul hws (show N + 2 + 2 ≤ 2 ^ 98 by omega)) (by norm_num : 2 ^ 12 * 2 ^ 98 ≤ 2 ^ 110)
    have M₂ := M₁.under (κ' := 14) (B' := 2 ^ 138) (c := Share.profile) (n₀ := Share.mine e.row (N + 2))
      (fun k hk => by unfold Share.profile; omega) (by omega)
    have M₃ : LowM (Box.moreT (ρ := e.row) ((((More.looks q d h).under (keyed W) (keyCalls e.row N)).under Share.profile
        (Share.mine e.row (N + 2)))) (N + 4)) 14 (2 ^ 137) :=
      have nK : (e.row.K + 1) * (N + 4 + 2) ≤ 2 ^ 102 :=
        (Nat.mul_le_mul (show e.row.K + 1 ≤ 2 ^ 8 by omega) (show N + 4 + 2 ≤ 2 ^ 94 by omega)).trans (by norm_num)
      M₂.under (κ' := 14) (B' := 2 ^ 137) (c := (max · 1)) (n₀ := (e.row.K + 1) * (N + 4 + 2)) (fun k hk => max_le hk (by norm_num))
        (by omega)
    exact (M₃.mark 1 (by norm_num) (N + 8) (by omega)).trans (le_of_eq (by simp [chosen]))
  have c1 : #C'.1 < e.row.t := by
    have e' : #C'.1 = e.row.t - 1 := C'.2
    have := fine.1.1
    omega
  have hC : #W.C < e.row.t := (card_le_card f.sub).trans_lt c1
  have z : 0 < W.qG := by rw [cap.1]; norm_num
  obtain ⟨hk, hs, hA, hS, hn, hu⟩ := H.2 0 z
  have S := sessions_small (C' := C') he cap rfl (w := w) (B := (toDealt (signer e.row W) C' ld 0).run A.shadow) (N := N + 2) L₁ M₁
    (by omega) cl hP hC
    hk hs hA hS hn hu
  have T : terms solvers C' (chosen e.high O w) ld A.shadow (looks q d h) (.looks q d h) N ≤ 1 / 2 ^ 64 :=
    whole_small L hn5 cap ((show signerWork e.row ≤ 2 ^ 12 from hw)) hN H.1 S
  exact ⟨((u gr).1).trans T, ((u gr).2).trans T⟩
end Rime.Mldsa87.Bound
