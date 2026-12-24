import Glaze.Game.Statement.GeneratedRuns
import Glaze.Game.Proof.Generated.PlantPlan
import Glaze.Game.Proof.Closed
/-! # The parts give the claims on key generation -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Classical
open Finset hiding image

theorem plants_of (h₀ : Plant.Costs) (h₁ : Plant.Agrees) (h₂ : Plant.Commits) (h₃ : Plant.Hides) (h₄ : Plant.Writes) (h₅ : Plant.Masks)
    (h₆ : Plant.Simulated) : Plants := by
  intro Γ test C n Qr R R₀ A row lt un few cnt
  obtain ⟨paid, calls⟩ := h₀ Γ test C n Qr R R₀ A row lt un few cnt
  refine ⟨?_, calls⟩
  have a₁ := h₁ Γ test C n Qr R R₀ A row lt un few cnt paid
  have a₂ := h₂ Γ test C n Qr R R₀ _ _ row lt few paid
  have a₃ := h₃ Γ test C n Qr R R₀ _ _ row lt few paid
  have a₄ := h₄ Γ test C n Qr R R₀ _ _ row lt few paid
  have a₅ := h₅ Γ test C n Qr R R₀ _ _ row lt few paid
  have a₆ := h₆ Γ test C n Qr R R₀ A row lt un few cnt
  have seven : (7 : ℝ) ≤ Γ.ρ.N := by exact_mod_cast (by decide : ∀ ρ ∈ rows, 7 ≤ ρ.N) _ row
  unfold generationLoss
  push_cast at a₁ a₂ a₃ a₄ a₅
  have pos : (0 : ℝ) ≤ n.q + 2 ^ (Γ.ρ.N + 2) * n.qM := by positivity
  generalize (n.q + 2 ^ (Γ.ρ.N + 2) * n.qM : ℝ) = Q at *
  have u : (0 : ℝ) ≤ R₀ * (Q / 2 ^ 256) := by positivity
  have v : (0 : ℝ) ≤ Q ^ 2 / 2 ^ 512 := by positivity
  simp only [mul_div_assoc, mul_assoc] at *
  generalize R₀ * (Q / 2 ^ 256) = x at *
  generalize Q ^ 2 / 2 ^ 512 = y at *
  nlinarith [mul_le_mul_of_nonneg_right seven u]

theorem unforged_of (h₁ : Plants) (h₂ : Picks) (h₃ : Shifted) : Unforged := by
  intro Γ test C n Qr R _ R₀ U j A ready sub cnt B
  have few : #C < Γ.ρ.T := by
    have := card_le_card sub
    have := (by decide : ∀ ρ ∈ rows, 0 < ρ.T) _ ready.row.1
    have := U.2; omega
  obtain ⟨a₁, c₁⟩ := h₁ Γ test C n Qr R R₀ A ready.row.1 ready.row.2 ready.rests.1 few cnt
  obtain ⟨a₂, c₂⟩ := h₂ Γ test C n Qr R _ ready.row.1 ready.rests.1 few c₁
  obtain ⟨a₃, c₃⟩ := h₃ Γ test C (guessed n) Qr U j _ ready sub c₂
  refine ⟨a₁.trans ((add_comm ..).trans_le (add_le_add_right (a₂.trans ?_) _)), c₃⟩
  exact mul_le_mul_of_nonneg_left a₃ (by positivity)

theorem unforgedContinuous_of (h₁ : Plants) (h₂ : Picks) (h₃ : ShiftedContinuous) : UnforgedContinuous := by
  intro Γ test C n Qr R _ R₀ U j A ready sub cnt
  have few : #C < Γ.ρ.T := by
    have := card_le_card sub
    have := (by decide : ∀ ρ ∈ rows, 0 < ρ.T) _ ready.row.1
    have := U.2; omega
  obtain ⟨a₁, c₁⟩ := h₁ Γ test C n Qr R R₀ A ready.row.1 ready.row.2 ready.rests.1 few cnt
  obtain ⟨a₂, c₂⟩ := h₂ Γ test C n Qr R _ ready.row.1 ready.rests.1 few c₁
  exact a₁.trans ((add_comm ..).trans_le (add_le_add_right (a₂.trans (mul_le_mul_of_nonneg_left
    (h₃ Γ test C (guessed n) Qr U j _ ready sub c₂) (by positivity))) _))

set_option exponentiation.threshold 600 in
theorem generationFigure : GenerationFigure := by
  intro n R₀ N hN hR cap
  have p : 2 ^ (N + 2) ≤ 2 ^ 22 := Nat.pow_le_pow_right two_pos (by omega)
  have q : n.q + 2 ^ (N + 2) * n.qM ≤ (guessed n).total := by
    have := Nat.mul_le_mul_right n.qM p
    simp only [guessed, Numbers.total]; omega
  unfold generationLoss
  replace q := (Nat.cast_le (α := ℝ)).2 q
  replace cap := (Nat.cast_le (α := ℝ)).2 cap
  replace hR := (Nat.cast_le (α := ℝ)).2 hR
  replace hN := (Nat.cast_le (α := ℝ)).2 hN
  push_cast at q cap hR hN
  have pos : (0 : ℝ) ≤ n.q + 2 ^ (N + 2) * n.qM := by positivity
  generalize (n.q + 2 ^ (N + 2) * n.qM : ℝ) = Q at *
  generalize ((guessed n).total : ℝ) = t at *
  have a : 8 * (N : ℝ) * R₀ * Q ≤ 8 * 20 * 2 ^ 50 * t := by gcongr; exact hR.trans_eq (by norm_num)
  have b : Q ^ 2 ≤ 2 ^ 180 * t := by rw [sq]; exact mul_le_mul (q.trans (cap.trans_eq (by norm_num))) q pos (by positivity)
  dsimp only
  norm_num at *
  linarith

theorem viewsFigure : ViewsFigure := by
  intro n R R₀ Qr N hN one hR cap qr qa
  have g := generationFigure n R₀ N hN hR (cap.trans (by norm_num))
  replace cap := (Nat.cast_le (α := ℝ)).2 cap
  replace qr := (Nat.cast_le (α := ℝ)).2 qr
  replace qa := (Nat.cast_le (α := ℝ)).2 qa
  replace one := (Nat.cast_le (α := ℝ)).2 one
  push_cast at cap qr qa one
  have root {a b : ℝ} {k : ℕ} (x : ℝ) (h : x * 10 = k) (ha : 0 ≤ a) (l : a ^ 10 ≤ 2 ^ k) (u : 2 ^ k ≤ b ^ 10) (hb : 0 ≤ b) :
      a ≤ (2 : ℝ) ^ x ∧ (2 : ℝ) ^ x ≤ b := by
    have e : ((2 : ℝ) ^ x) ^ 10 = 2 ^ k := by rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast]; norm_num [h]
    exact ⟨le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (e ▸ l), le_of_pow_le_pow_left₀ (by norm_num) hb (e ▸ u)⟩
  have e₁ : (2 : ℝ) ^ (191.8 : ℝ) = 2 ^ 191 * 2 ^ (0.8 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; norm_num
  have e₂ : (2 : ℝ) ^ (130.7 : ℝ) = 2 ^ 130 * 2 ^ (0.7 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; norm_num
  have e₃ : (2 : ℝ) ^ (63.5 : ℝ) = 2 ^ 63 * 2 ^ (0.5 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; norm_num
  have b₁ := (root (a := 1.74) (b := 2) (k := 8) 0.8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have b₂ := (root (a := 1.62) (b := 2) (k := 7) 0.7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have b₃ := (root (a := 1) (b := 1.415) (k := 5) 0.5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have t₁ : ((guessed n).total : ℝ) / 2 ^ (191.8 : ℝ) ≤ 2 ^ 128 / (2 ^ 191 * 1.74) := by rw [e₁]; gcongr; exact cap.trans_eq (by norm_num)
  have t₂ : (Qr : ℝ) / 2 ^ (130.7 : ℝ) ≤ 2 ^ 64 / (2 ^ 130 * 1.62) := by rw [e₂]; gcongr; exact qr.trans_eq (by norm_num)
  have t₃ : (n.Qa : ℝ) / 2 ^ 162 ≤ 2 ^ 72 / 2 ^ 162 := by gcongr; exact qa.trans_eq (by norm_num)
  have t₄ : ((guessed n).total : ℝ) / 2 ^ 198 ≤ 2 ^ 128 / 2 ^ 198 := by gcongr; exact cap.trans_eq (by norm_num)
  have t₅ : (R : ℝ) / (2 ^ 63 * 1.415) ≤ R / 2 ^ (63.5 : ℝ) := by rw [e₃]; gcongr
  have t₆ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add t₁ t₂) t₃) (show (0 : ℝ) ≤ (1 + 2⁻¹ ^ 53) * R by positivity)
  refine (add_le_add (g.trans t₄) t₆).trans (le_trans ?_ t₅)
  norm_num
  linarith

theorem checks_tried {ρ : Row} (row : ρ ∈ rows) (L) : Checks (ρ.dealer L) (tried ρ) := by
  rintro x ⟨r, hr, k⟩
  obtain ⟨hv, ω⟩ := (by decide +kernel : ∀ ρ ∈ rows, (0 < ρ.var₁ ∧ 0 < ρ.var₂) ∧ ρ.spare < 1) ρ row
  refine Rate.passes_of_clears ⟨by exact_mod_cast sub_pos.2 ω, fun x κ => ?_⟩ ?_
  · obtain ⟨d1, d2⟩ := Rate.dev_sq hv
    simp only [Row.checked, d1, d2, Row.spare]; push_cast; rfl
  change ρ.Clears _ (((ρ.printed x :: ρ.rules.map (ρ.propose x)).find? (ρ.Clears x ·)).getD 0)
  rcases e : (ρ.printed x :: ρ.rules.map (ρ.propose x)).find? (ρ.Clears x ·) with _ | κ
  · exact absurd (decide_eq_true k) (List.find?_eq_none.1 e _ hr)
  · have := List.find?_some e
    exact of_decide_eq_true this
theorem unweighted_cut (ρ : Row) (L) : Unweighted (ρ.dealer L) := fun S i e u => by
  show ρ.cut S i _ = ρ.cut S i e
  unfold Row.cut
  rw [sum_congr rfl fun G hG => by rw [Function.update_of_ne fun c => by simp [c] at hG]]
theorem closedKeys_of (h : Unforged) : ClosedKeys := by
  intro ρ row lt L Qa Qs q qM Γ n a s cap C Qr R _ R₀ U j A sub cnt
  obtain ⟨r, -, -, sp⟩ := written_specified row L (q := q + 2 ^ 30 * qM) (qM := qM) a s cap
  obtain ⟨f, c₁, c₂, c₃, c₄, c₅, -⟩ := sp.caps
  have := h Γ _ C n Qr R R₀ U j A ⟨⟨row, lt⟩, sp.rotation, ⟨unweighted_cut ρ L, checks_tried row L⟩, sp.covers,
    ⟨f, c₁, c₂, c₃, c₄, c₅, le_rfl⟩, cap, rfl⟩ sub cnt
  refine ⟨this.1, fun o a key => Law.calls_mono (this.2 o a key) ?_⟩
  simp only [n, guessed, Numbers.proved, Numbers.total, Numbers.extracted, Numbers.realized, Numbers.calls]; omega
theorem closedKeysContinuous_of (h : UnforgedContinuous) : ClosedKeysContinuous := by
  intro ρ row lt L Qa Qs q qM Γ n a s cap C Qr R _ R₀ U j A sub cnt
  obtain ⟨r, -, -, sp⟩ := written_specified row L (q := q + 2 ^ 30 * qM) (qM := qM) a s cap
  obtain ⟨f, c₁, c₂, c₃, c₄, c₅, -⟩ := sp.caps
  exact h Γ _ C n Qr R R₀ U j A ⟨⟨row, lt⟩, sp.rotation, ⟨unweighted_cut ρ L, checks_tried row L⟩, sp.covers,
    ⟨f, c₁, c₂, c₃, c₄, c₅, le_rfl⟩, cap, rfl⟩ sub cnt
/-- On each row with `T < N`, the written setting meets the premises at `2¹²⁸` oracle calls, `2⁸⁰` other moves and the caps. -/
theorem ready_met : ∀ ρ ∈ rows, ρ.T < ρ.N → ∀ L,
    Ready (ρ.written L) (tried ρ) (guessed { Numbers.proved (2 ^ 72) (2 ^ 64) (2 ^ 128) (2 ^ 80) with R := 1 }) := by
  intro ρ row lt L
  have cap : (Numbers.proved (2 ^ 72) (2 ^ 64) (2 ^ 128 + 2 ^ 30 * 2 ^ 80) (2 ^ 80)).total ≤ 2 ^ 180 := by
    norm_num [Numbers.proved, Numbers.total]
  obtain ⟨r, -, -, sp⟩ := written_specified row L le_rfl le_rfl cap
  obtain ⟨f, c₁, c₂, c₃, c₄, c₅, -⟩ := sp.caps
  exact ⟨⟨row, lt⟩, sp.rotation, ⟨unweighted_cut ρ L, checks_tried row L⟩, sp.covers, ⟨f, c₁, c₂, c₃, c₄, c₅, le_rfl⟩, cap, rfl⟩

end Glaze.Game.Generated
