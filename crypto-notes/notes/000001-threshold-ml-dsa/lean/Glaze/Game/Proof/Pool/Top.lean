import Glaze.Game.Proof.Pool.Plan
/-! # The hops give the claims -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Classical JointTest
open Finset hiding image

theorem odds_or {β : Type} (p : PMF β) {E A B : β → Prop} (h : ∀ b, E b → A b ∨ B b) : odds p E ≤ odds p A + odds p B := by
  unfold odds
  rw [← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨mean_ind_ne_top _ _, mean_ind_ne_top _ _⟩)
    ((mean_ind_mono _ fun b _ => h b).trans (mean_ind_or_le ..))
theorem rows_seven {ρ : Row} (h : ρ ∈ rows) : 7 ≤ ρ.N := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
theorem realizes_of (h₁ : Layered) (h₂ : Costs) (h₃ : Private) (h₄ : Tossed) (h₅ : Split) (h₆ : Clash) (h₇ : Reused) (h₈ : Total)
    (h₉ : Early) (h₁₀ : Unready) (h₁₁ : Simulated) (h₁₂ : Counts) : Realizes := by
  intro Γ C n Qr A row few cnt
  refine ⟨?_, h₁₂ Γ C n Qr A row few cnt⟩
  have paid := h₂ Γ C n Qr A row few cnt
  have a₁ := h₁ Γ C n Qr A row few cnt
  have a₁₁ := h₁₁ Γ C n Qr A row few cnt
  have a₃ := h₃ Γ C n.Qa Qr _ _ row few paid
  have a₄ := h₄ Γ C n.Qa Qr _ _ row few paid
  have a₅ := h₅ Γ C n.Qa Qr _ _ row few paid fun e => e.1.1 ∨ e.2.2.early ∨ e.2.2.reused
  have a₆ := h₆ Γ C n.Qa Qr _ _ row few paid
  have a₇ := h₇ Γ C n.Qa Qr _ _ row few paid
  have a₈ := h₈ Γ C n.Qa Qr _ _ row few paid
  have a₉ := h₉ Γ C n.Qa Qr _ _ row few paid
  have a₁₀ := h₁₀ Γ C n.Qa Qr _ _ row few paid
  set p := run C n.Qa Qr true true true (caller C n.Qa n.Qs Qr A)
  have b₁ := odds_or p (E := fun e => e.1.1.1 ∨ e.2.2.2.early ∨ e.2.2.2.reused) (A := fun e => e.1.1.1 ∧ ¬ e.Bad) (B := End.Bad)
    fun e h => by unfold End.Bad; tauto
  have b₂ := odds_or p (E := End.Bad) (A := (·.1.1.2.clash)) fun e h => h
  have b₃ := odds_or p (A := (·.2.2.2.early)) (B := fun e => e.2.2.2.reused ∨ e.2.2.2.total ∨ e.2.2.2.unready) fun e h => h
  have b₄ := odds_or p (A := (·.2.2.2.reused)) (B := fun e => e.2.2.2.total ∨ e.2.2.2.unready) fun e h => h
  have b₅ := odds_or p (A := (·.2.2.2.total)) (B := (·.2.2.2.unready)) fun e h => h
  have seven : (7 : ℝ) ≤ Γ.ρ.N := by exact_mod_cast rows_seven row
  have eq : calls Γ.ρ.N n.Qa (n.q + 2 ^ 10 * n.qM) = n.q + 2 ^ 10 * (n.qM + 32) + n.Qa * (Γ.ρ.N : ℝ) ^ 2 := by
    unfold calls; push_cast; ring
  simp only [eq] at a₃ a₆ a₇ a₉ a₁₀
  unfold poolLoss
  have pos : (0 : ℝ) ≤ n.q + 2 ^ 10 * (n.qM + 32) + n.Qa * (Γ.ρ.N : ℝ) ^ 2 := by positivity
  generalize (n.q + 2 ^ 10 * (n.qM + 32) + n.Qa * (Γ.ρ.N : ℝ) ^ 2 : ℝ) = Q at *
  have u : (0 : ℝ) ≤ Q / 2 ^ 256 := by positivity
  simp only [mul_div_assoc] at *
  generalize Q / 2 ^ 256 = x at *
  generalize Q ^ 2 / 2 ^ 513 = y at *
  nlinarith [mul_le_mul_of_nonneg_right seven u]
theorem few_of {Γ : Setting} (row : Γ.ρ ∈ rows) {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ} (sub : C ⊆ U.1) : #C < Γ.ρ.T := by
  have := card_le_card sub
  have t : 0 < Γ.ρ.T := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> norm_num
  rw [U.2] at this; omega
theorem realized_fits {Γ : Setting} {n : Numbers} (fit : Γ.Fits n) : Γ.Fits n.realized := ⟨fit.row, fit.dealer, fit.chances, fit.covers, fit.order⟩
theorem poolToKeyOnly_of (h : Realizes) (h' : ToKeyOnly) : PoolToKeyOnly := fun Γ C n Qr U j A fit sub cnt =>
  let ⟨a, b⟩ := h Γ C n Qr A fit.row (few_of fit.row sub) cnt
  a.trans ((add_comm ..).trans_le (add_le_add_right (h' Γ n.realized C U j _ (realized_fits fit) sub b) _))
theorem poolToLattices_of (h : Realizes) (h' : ToLattices) : PoolToLattices := fun Γ C n Qr U j A fit sub cnt e =>
  let ⟨a, b⟩ := h Γ C n Qr A fit.row (few_of fit.row sub) cnt
  a.trans ((add_comm ..).trans_le (add_le_add_right (h' Γ n.realized C U j _ (realized_fits fit) sub b e) _))
theorem poolToGrid_of (h : Realizes) (h' : ToGrid) : PoolToGrid := fun Γ C n Qr U j A fit sub cnt e =>
  let ⟨a, b⟩ := h Γ C n Qr A fit.row (few_of fit.row sub) cnt
  a.trans ((add_comm ..).trans_le (add_le_add_right (h' Γ n.realized C U j _ (realized_fits fit) sub b e) _))
theorem poolToContinuous_of (h : Realizes) (h' : ToContinuous) : PoolToContinuous := fun Γ C n Qr U j A fit sub cnt e =>
  let ⟨a, b⟩ := h Γ C n Qr A fit.row (few_of fit.row sub) cnt
  a.trans ((add_comm ..).trans_le (add_le_add_right (h' Γ n.realized C U j _ (realized_fits fit) sub b e) _))
theorem poolForgerCounts_of (h : Realizes) (h' : ForgerCounts) : PoolForgerCounts := fun Γ C n Qr U j A fit sub cnt =>
  h' Γ n.realized C U j _ (realized_fits fit) sub (h Γ C n Qr A fit.row (few_of fit.row sub) cnt).2

end Glaze.Game.Hybrid
