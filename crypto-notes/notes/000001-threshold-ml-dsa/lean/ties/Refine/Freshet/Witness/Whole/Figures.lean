import Refine.Freshet.Statement.Prepare.Sound
import Refine.Freshet.Proof.Game.Rows
import Refine.Freshet.Proof.Table.Terms
import Refine.Freshet.Witness.Calls.Bodies
import Freshet.Dealing.Witness.FiguresTerms
import Freshet.Proof.RowsRaw
/-! # The bound from Hello on, in figures -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Refine.Freshet.Whole.Sound
open Common _root_.Freshet Finset Spec Prepare
open _root_.Freshet.Dealing.Witness.Figures
variable [Lock] {Y : Setting}

theorem sizes (ok : Y.Ok) (κ : Fin Y.U) : Y.K ≤ 16 ∧ Y.row.L ≤ Y.s.span ∧ Y.spareNonces < 1024 ∧ Y.spareKeys < 1024 := by
  obtain ⟨⟨⟨k, hk⟩, -, -, h1, h2⟩, e, -⟩ := ok.shapes κ
  obtain ⟨-, -, a, b, -⟩ := keyCount_ok hk
  rw [show (shapeOf (Y.sh κ)).span = Y.row.L from congrArg Shape.span e] at a b
  rw [show (shapeOf (Y.sh κ)).views = Y.K * Y.row.L from congrArg Shape.views e] at b
  exact ⟨Nat.le_of_mul_le_mul_right b ok.keys.2, a, (congrArg Shape.spareNonces e).symm.trans_lt h1, (congrArg Shape.spareKeys e).symm.trans_lt h2⟩
omit [Lock] in
theorem row_span {s : Spec.Setting} {w : Rows.Row} (mem : w ∈ Rows.rows) (h : w.y2 = [1, 7, 49, s.last]) : w.L = s.span := by
  simp only [Rows.rows, List.mem_cons, List.not_mem_nil, or_false] at mem
  unfold Setting.last at h
  unfold Setting.span
  rcases mem with rfl | rfl | rfl | rfl <;> split_ifs at h ⊢ <;> first | rfl | exact absurd h (by decide)
theorem lots_le (ok : Y.Ok) (κ : Fin Y.U) (hL : Y.row.L ≤ 1024) : Y.lots ≤ 25600 := by
  obtain ⟨k, -, a, b⟩ := sizes ok κ
  have n4 := ok.size.1
  have views : Y.K * Y.row.L ≤ 16 * 1024 := Nat.mul_le_mul k hL
  have keys : (Y.K * Y.row.L + Y.row.L - 1) / Y.row.L ≤ 16 := Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul ok.keys.2).2 (by
    have := Nat.mul_le_mul_right Y.row.L k; have := ok.keys.2; omega))
  have keyLots := Nat.mul_le_mul keys (show 1 + Y.spareKeys ≤ 1024 by omega)
  have kept : (Y.K * Y.row.L * (Y.s.f + 1) + Y.s.n - 1) / Y.s.n ≤ 8192 := Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by
    have := Nat.mul_le_mul_right (Y.s.f + 1) views
    have : Y.s.f = (Y.s.n - 1) / 3 := rfl
    omega))
  show (Y.K * Y.row.L + Y.row.L - 1) / Y.row.L * (1 + Y.spareKeys) + (Y.K * Y.row.L * (Y.s.f + 1) + Y.s.n - 1) / Y.s.n + Y.spareNonces ≤ _
  omega

/-- All terms that are paid once. -/
theorem once_le (ok : Y.Ok) {q n u : ℕ} (hq : q + u ≤ 2 ^ 127) (hn : n ≤ 2 ^ 64) (U1 : 1 ≤ Y.U) (hU : Y.U ≤ 2 ^ 40) :
    let qh := hashes Y q n; let qm := moves Y n
    Y.G.coreCalls 0 qh qm ≤ 2 ^ 129 ∧ (((qh + qm * (Y.G.perMove + 4) : ℕ) : ℝ) + 1) ^ 2 / 2 ^ 512 + guessed Y n u +
      Dealing.lossDeal Y.G (qh + qm * Y.G.perMove) + Views.lockLoss Y.G.views (Views.gCalls Y.G.views (qh + (Y.K + 2) * qm) qm) ≤
        1.01 * (q + u + 2 ^ 16 * (n + 1) + 2 ^ 10 * Y.U) / 2 ^ 205 := by
  have κ₀ : Fin Y.U := ⟨0, U1⟩
  obtain ⟨hK, hs, -⟩ := sizes ok κ₀
  have hL : Y.row.L ≤ 1024 := hs.trans (by unfold Setting.span; split_ifs <;> omega)
  have n128 := ok.size.2
  have hΛ := lots_le ok κ₀ hL
  have hD : Y.K * (Y.s.f + 1) ≤ 16 * 43 := Nat.mul_le_mul hK (by unfold Setting.f; omega)
  have hV : Y.K * Y.row.L ≤ 16 * 1024 := Nat.mul_le_mul hK hL
  have hp : Y.G.perMove ≤ 2 ^ 36 := by
    show (Y.s.n + 8) * (Y.lots + 8) * (Y.K * Y.row.L + Y.K * (Y.s.f + 1) + 8) ≤ _
    calc _ ≤ (128 + 8) * (25600 + 8) * (16 * 1024 + 16 * 43 + 8) := by gcongr
      _ ≤ _ := by norm_num
  have hh : hashes Y q n ≤ 2 * q + 822 * n := Nat.add_le_add_left (Nat.mul_le_mul_right n (by omega)) _
  have hm : moves Y n ≤ 162 * n + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right n (by omega)) _
  dsimp only
  generalize hashes Y q n = qh at *
  generalize moves Y n = qm at *
  have m1 : qm * Y.G.perMove ≤ (162 * n + 1) * 2 ^ 36 := Nat.mul_le_mul hm hp
  have m2 : qm * (Y.G.perMove + 4) ≤ (162 * n + 1) * (2 ^ 36 + 4) := Nat.mul_le_mul hm (by omega)
  have m3 : (Y.K + 2 + (2 * Y.s.n + 8)) * qm ≤ 282 * (162 * n + 1) := Nat.mul_le_mul (by omega) hm
  have m4 : Y.s.n * (Y.U * Y.K) ≤ 128 * (Y.U * 16) := Nat.mul_le_mul n128 (Nat.mul_le_mul_left _ hK)
  have eg : Views.gCalls Y.G.views (qh + (Y.K + 2) * qm) qm = qh + (Y.K + 2 + (2 * Y.s.n + 8)) * qm + Y.s.n * (Y.U * Y.K) := by
    show qh + (Y.K + 2) * qm + (2 * Y.s.n + 8) * qm + Y.s.n * (Y.U * Y.K) = _
    ring
  have core : Y.G.coreCalls 0 qh qm ≤ 2 ^ 129 := by unfold Dealing.Setting.coreCalls; omega
  have field : (Fintype.card Y.G.views.F : ℝ) = Common.q ^ 9 := by exact_mod_cast (fieldExists.2 : Fintype.card F = Common.q ^ 9)
  have lock := lock_fig field (Q := qh + (Y.K + 2 + (2 * Y.s.n + 8)) * qm + Y.s.n * (Y.U * Y.K)) (by omega)
  have deal := deal_fig (G := Y.G) (Q := qh + qm * Y.G.perMove) n128 rfl hU (show Y.lots + 1 ≤ _ by omega) (by omega)
  have cast {a : ℕ} {c : ℕ} (h : a ≤ c * (q + u + 2 ^ 16 * (n + 1) + 2 ^ 10 * Y.U)) : (a : ℝ) ≤ c * (q + u + 2 ^ 16 * (n + 1) + 2 ^ 10 * Y.U) := by
    exact_mod_cast h
  have x1 := cast (a := qh + (Y.K + 2 + (2 * Y.s.n + 8)) * qm + Y.s.n * (Y.U * Y.K)) (c := 2) (by omega)
  have x2 := cast (a := qh + qm * Y.G.perMove) (c := 2 ^ 29) (by omega)
  have x3 := cast (a := qh + qm * (Y.G.perMove + 4) + 1) (c := 2 ^ 29) (by omega)
  have x4 : ((qh + qm * (Y.G.perMove + 4) + 1 : ℕ) : ℝ) ≤ 2 ^ 129 := by exact_mod_cast (by omega : qh + qm * (Y.G.perMove + 4) + 1 ≤ 2 ^ 129)
  have g1 : n * Y.s.n * Y.lots ≤ n * 128 * 25600 := by gcongr
  have g2 : Y.U * Y.s.n ≤ 2 ^ 40 * 128 := by gcongr
  have x5 := cast (a := (u + n * Y.s.n * Y.lots) * Y.lots) (c := 2 ^ 21) ((Nat.mul_le_mul (Nat.add_le_add_left g1 u) hΛ).trans (by omega))
  have x6 := cast (a := u * (Y.U * Y.s.n + n)) (c := 2 ^ 65) ((Nat.mul_le_mul_left u (show _ ≤ 2 ^ 65 by omega)).trans (by omega))
  have x0 : (0 : ℝ) ≤ q + u + 2 ^ 16 * (n + 1) + 2 ^ 10 * Y.U := by positivity
  generalize (q : ℝ) + u + 2 ^ 16 * (n + 1) + 2 ^ 10 * Y.U = x at *
  rw [Nat.cast_succ] at x3 x4
  have marks : (((qh + qm * (Y.G.perMove + 4) : ℕ) : ℝ) + 1) ^ 2 / 2 ^ 512 ≤ x * (1 / 2 ^ 354) :=
    calc _ ≤ ((2 ^ 29 : ℕ) * x) * 2 ^ 129 / 2 ^ 512 := by rw [sq]; gcongr
      _ = _ := by push_cast; ring
  have found : guessed Y n u ≤ x * (1 / 2 ^ 234) := by
    push_cast at x5 x6
    calc _ ≤ 2097152 * x / 2 ^ 256 + 36893488147419103232 * x / 2 ^ 512 := by unfold guessed; gcongr
      _ = x * (2097152 / 2 ^ 256 + 36893488147419103232 / 2 ^ 512) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) x0
  have dealt : Dealing.lossDeal Y.G (qh + qm * Y.G.perMove) ≤ x * (1 / 2 ^ 226) :=
    calc _ ≤ ((2 ^ 29 : ℕ) * x) / 2 ^ 255 := deal.trans (by gcongr)
      _ = _ := by push_cast; ring
  have locks : Views.lockLoss Y.G.views (Views.gCalls Y.G.views (qh + (Y.K + 2) * qm) qm) ≤ x * (4.002 / 8380417 ^ 9) := by
    rw [eg]
    refine lock.trans ?_
    rw [q_real]
    calc _ ≤ 2.001 * ((2 : ℕ) * x) / 8380417 ^ 9 := by gcongr
      _ = _ := by push_cast; ring
  have room : x * (1 / 2 ^ 354) + x * (1 / 2 ^ 234) + x * (1 / 2 ^ 226) + x * (4.002 / 8380417 ^ 9) ≤ 1.01 * x / 2 ^ 205 :=
    calc _ = x * (1 / 2 ^ 354 + 1 / 2 ^ 234 + 1 / 2 ^ 226 + 4.002 / 8380417 ^ 9) := by ring
      _ ≤ x * (1.01 / 2 ^ 205) := mul_le_mul_of_nonneg_left (by norm_num) x0
      _ = _ := by ring
  exact ⟨core, by linarith⟩
/-- What the rows give at the signer of a setting. -/
theorem at_row (ok : Y.Ok) (U1 : 1 ≤ Y.U) {w} (mem : w ∈ Rows.rows) (hw : Y.row = { w with L := Y.row.L }) : let S := Y.G.views.S
    S.cap ≤ 1024 ∧ S.Fit w.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) ∧ Core.ImageNear S Rows.imageE (1 / 2 ^ 200) ∧ Core.overBudget S ≤ 1 / 2 ^ 160 ∧
      ShortLived.keyFactor S w.widths (1 / 2 ^ 77) ≤ 1.004 ∧ ShortLived.endFactor S w.widths (1 / 2 ^ 77) ≤ 1.004 := by
  obtain ⟨-, hs, -⟩ := sizes ok ⟨0, U1⟩
  have eL : w.L = Y.s.span := row_span mem ((congrArg Rows.Row.y2 hw).symm.trans ok.row.2.2.2.2)
  have hL : Y.row.L ≤ 1024 := hs.trans (by unfold Setting.span; split_ifs <;> omega)
  have hS : Y.G.views.S = { w with L := Y.row.L }.signer := congrArg Rows.Row.signer hw
  obtain ⟨-, fit, near, hb⟩ := hS ▸ Code.row_at mem (eL ▸ hs)
  obtain ⟨-, q1, q2, -⟩ := Rows.rowsFit_core w mem
  exact ⟨hL, fit, near, hb, ShortLived.Rows.factors Y.G.views.S w.widths (show Y.row.L ≤ _ by omega) (hS ▸ q1) (hS ▸ q2)⟩
omit [Lock] in
theorem secureAtRows_of (secure : Secure) : SecureAtRows := by
  intro _ Y E A q n u ok hc hq hn U1 hU w mem hw o₀ εM εS B hM0 hS0 hB
  obtain ⟨hL, fit, near, hb, f1, f2⟩ := at_row ok U1 mem hw
  obtain ⟨core, once⟩ := once_le ok hq hn U1 hU
  refine (secure Y E A q n u ok hc w.widths _ _ _ _ o₀ fit Witness.Design.imageE_bounds.1 near (by positivity)).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have keys := (sum_le_sum fun j hj => perKey_fig hL f1 f2 hb core o₀ _ hM0 hS0 fun guess => hB j (mem_range.1 hj) guess).trans_eq
    (show _ = Y.U * Y.K * (Y.row.L + 1) * (1.005 * (εM + εS) + 1.001 / 2 ^ 160) by
      rw [sum_const, card_range, nsmul_eq_mul, show Y.G.views.S.cap = Y.row.L from rfl]; push_cast; ring)
  unfold loss
  linarith
omit [Lock] in
theorem secureLateAtRows_of (secure : SecureLate) : SecureLateAtRows := by
  intro _ Y E A q n u ok hc hq hn U1 hU w mem hw εM εS B hM0 hB
  obtain ⟨hL, fit, -, hb, f1, f2⟩ := at_row ok U1 mem hw
  obtain ⟨core, once⟩ := once_le ok hq hn U1 hU
  refine (secure Y E A q n u ok hc w.widths _ _ _ _ fit Rows.rowsRawNear_core.2.1 (Rows.rowsRawNear_core.1 w mem) (by positivity)).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have keys : ∑ j ∈ range (Y.U * Y.K), Dealing.perKeyLate w.widths (1 / 2 ^ 77) Rows.rawE (1 / 2 ^ 200) (Y.G.coreCalls 0 (hashes Y q n) (moves Y n)) (B j) ≤
      Y.U * Y.K * (1.004 * εM + 1.005 * (Y.row.L + 1) * εS + 1.001 / 2 ^ 160) :=
    (sum_le_sum fun j hj => Rows.late_terms hL f1 f2 hb _ core hM0 (hB j (mem_range.1 hj)).1 (hB j (mem_range.1 hj)).2).trans_eq (by
      rw [sum_const, card_range, nsmul_eq_mul, show Y.G.views.S.cap = Y.row.L from rfl]; push_cast; ring)
  unfold loss
  linarith

end Refine.Freshet.Whole.Sound
