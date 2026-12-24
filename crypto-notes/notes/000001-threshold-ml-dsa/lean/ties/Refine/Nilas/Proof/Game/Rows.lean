import Refine.Nilas.Proof.Game.Rules
import Nilas.Proof.AtRows
/-! # The bounds on the code at the rows, with numbers -/
set_option exponentiation.threshold 1100
noncomputable section
namespace Refine.Nilas.Code
open Common ShortLived ShortLived.Rows Nilas.Rows Finset Real
variable {Y : Setting} (ok : Y.Ok) (n U : ℕ) (B : Nilas.Adversary Y.P Y.I)

theorem stockTerms_nonneg : 0 ≤ stockTerms n U B := sum_nonneg fun _ _ => add_nonneg (le_max_left _ _) (stmsis_nonneg _)
include ok
theorem cap_le : (Y.P.cap : ℝ) ≤ 4640 := cap_row (List.mem_of_find?_eq_some ok) Y.T
theorem sum_row {x e : ℝ} (h : x ≤ e) : ∑ u ∈ range U, (x + Nilas.latticeAt Y.P Y.I Y.row.widths (1 / 2 ^ 77) n U u B) ≤
    1.004 * stockTerms n U B + U * e :=
  sum_le _ _ _ fun _ => (add_le_add h (lattice_row (List.mem_of_find?_eq_some ok) Y.T _ (stmsis_nonneg _))).trans_eq (add_comm ..)
theorem handles_le : 0 ≤ Nilas.handles Y.P U ∧ Nilas.handles Y.P U ≤ U * 4641 := by
  have := cap_le ok
  unfold Nilas.handles
  exact ⟨by positivity, by gcongr; linarith⟩

theorem classical_le {q qS m qI : ℕ} (hN : Nilas.calls Y.P n q qS m qI ≤ 2 ^ 128) (hU : U ≤ 2 ^ 40) :
    Nilas.classicalSide Y.P Y.I Y.row.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) n q qS U m qI B ≤
      Nilas.outside Y.P Y.I n m B + 1.004 * stockTerms n U B + 1 / 2 ^ 203 := by
  have hm : m ≤ Nilas.calls Y.P n q qS m qI := by
    unfold Nilas.calls; nlinarith [Nat.zero_le (Y.P.T * qI), Nat.zero_le (m * qI)]
  simp only [Nilas.classicalSide]
  set N := Nilas.calls Y.P n q qS m qI
  obtain ⟨h0, h1⟩ := handles_le ok U
  set H := Nilas.handles Y.P U
  have c1 := cap_le ok
  have c2 : (N : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hN
  have c3 : (m : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hm.trans hN
  have c4 : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have c5 : H ≤ 2 ^ 40 * 4641 := by linarith
  have e1 : (N * (2 * N + H) / 2 ^ 512 : ℝ) ≤ 2 ^ 128 * (2 * 2 ^ 128 + 2 ^ 40 * 4641) / 2 ^ 512 := by gcongr
  have e2 : (H * (N + H) / 2 ^ 384 : ℝ) ≤ 2 ^ 40 * 4641 * (2 ^ 128 + 2 ^ 40 * 4641) / 2 ^ 384 := by gcongr
  have e3 : (Y.P.cap * (N + 4 * Y.P.cap + 8 * m + 4) * (16 / 2 ^ 1000) : ℝ) ≤ 1 / 2 ^ 800 :=
    calc _ ≤ (4640 * (2 ^ 128 + 4 * 4640 + 8 * 2 ^ 128 + 4) * (16 / 2 ^ 1000) : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have s := sum_row ok n U B e3
  linarith

theorem quantum_le {q d h qS m qI N : ℕ} (hN : q + h + Nilas.own Y.P n qS m qI ≤ N) (hd : d ≤ q) (hU : U ≤ N)
    (hN' : N ≤ 2 ^ 256) :
    Nilas.rulesSide Y.P Y.I Y.row.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) n qS U m qI B (Rules.quantum q d h) ≤
      Nilas.outside Y.P Y.I n m B + 1.006 * stockTerms n U B + N ^ 3 / 2 ^ 506 + U * (d + 1) * N / 2 ^ 359 := by
  have hm : m ≤ Nilas.own Y.P n qS m qI ∧ 40 ≤ Nilas.own Y.P n qS m qI := by
    unfold Nilas.own; constructor <;> nlinarith [Nat.zero_le (Y.P.T * qI), Nat.zero_le (m * qI)]
  simp only [Nilas.rulesSide]
  set o := Nilas.own Y.P n qS m qI
  obtain ⟨h0, h1⟩ := handles_le ok U
  set H := Nilas.handles Y.P U
  have c1 := cap_le ok
  have c0 : (0 : ℝ) ≤ Y.P.cap := Nat.cast_nonneg _
  have c2 : (q + h + o : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hN.trans hN'
  have c3 : (m : ℝ) ≤ 2 ^ 256 := by exact_mod_cast (show m ≤ 2 ^ 256 by omega)
  have c4 : (40 : ℝ) ≤ N := by exact_mod_cast (show 40 ≤ N by omega)
  have c5 : (U : ℝ) ≤ N := by exact_mod_cast hU
  have c6 : (o : ℝ) ≤ N := by exact_mod_cast (show o ≤ N by omega)
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have n3 : (0 : ℝ) ≤ N ^ 3 := by positivity
  have dN : (0 : ℝ) ≤ U * d * N := by positivity
  have uN : (U * 40 : ℝ) ≤ U * N := by gcongr
  have g1 := factor_le (d := d) hN
  have g2 := collide_le hN hd
  have g3 : (Rules.quantum q d h).hideX 1 o (H / 2 ^ 384) ^ 2 ≤ 4 * (d * N * (U * 4641 / 2 ^ 384)) :=
    (hideX_sq hN (by positivity)).trans (by gcongr)
  have g3' : 0 ≤ (Rules.quantum q d h).hideX 1 o (H / 2 ^ 384) := by simp only [Rules.quantum, Gains.quantum]; positivity
  have g4 : (Rules.quantum q d h).hideE 1 o (H / 2 ^ 384) ≤ N * (U * 4641 / 2 ^ 384) :=
    (hideE_le hN (by positivity)).trans (by gcongr)
  have g5 : (o * H / 2 ^ 512 : ℝ) ≤ N * (U * 4641) / 2 ^ 512 := by gcongr
  have g6 : ((Rules.quantum q d h).under (fun k => max k 2) o).set 1 (4 * Y.P.cap + 8 * m + 4) Y.P.cap
      (Y.P.cap * (16 / 2 ^ 1000)) ≤ 2 * (1 / 2 ^ 361) := by
    refine set_le (d := d) (k := max 1 2) (s := 2 ^ 260) ?_ (by positivity) (by positivity) ?_ (by norm_num)
    · have : (0 : ℝ) ≤ o := Nat.cast_nonneg _
      rw [show max 1 2 = 2 from rfl]
      push_cast; linarith
    · calc _ ≤ (2 : ℝ) ^ 260 * (4640 * (16 / 2 ^ 1000)) := by gcongr
        _ ≤ _ := by norm_num
  have g7 : H ^ 2 / 2 ^ 385 ≤ U * 4641 * (N * 4641) / 2 ^ 385 := by
    rw [sq]; gcongr; linarith
  have s := sum_row ok n U B g6
  have p := stockTerms_nonneg n U B
  refine (add_le_add le_rfl (root_le (y := 1.004 * stockTerms n U B + U * (2 * (1 / 2 ^ 361)) +
    N * (U * 4641 / 2 ^ 384) + 27 * N ^ 3 / 2 ^ 512 + N * (U * 4641) / 2 ^ 512) (by linarith) (by positivity) g3')).trans ?_
  linarith
omit ok

theorem secureAtRows_of (hc : Secure) (hr : SecureRules) : SecureAtRows := fun Y C n qS U w qI ok hI =>
  ⟨fun A q hA hN hU => (hc Y C n q qS U w qI A ok hI hA).trans
      (add_le_add_left (ENNReal.ofReal_le_ofReal (classical_le ok n U _ hN hU)) _),
    fun A q d h _ caps hA hN hd hU hN' =>
      (hr Y C n qS U w qI A.shadow _ ok hI hA ((Hop.rulesMeet _ _ _ _ _).2 A q d h caps)).trans
        (add_le_add_left (ENNReal.ofReal_le_ofReal (quantum_le ok n U _ hN hd hU hN')) _)⟩
end Refine.Nilas.Code
