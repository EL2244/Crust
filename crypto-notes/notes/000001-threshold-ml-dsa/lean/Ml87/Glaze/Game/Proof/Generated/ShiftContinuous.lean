import Ml87.Glaze.Game.Proof.Generated.ShiftTop
import Ml87.Glaze.Game.Proof.Generated.ShiftEndsLattices
import Ml87.Glaze.Game.Proof.Generated.Top
import Ml87.Glaze.Game.Proof.Continuous
import Ml87.Glaze.Game.Statement.ContinuousEnds
-- A copy of `Glaze.Game.Proof.Generated.ShiftContinuous` at the constants of ML-DSA-87.
/-! # The claims under a shifted key and after key generation, at MLWE with continuous errors -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Real
open Finset hiding image

theorem Ending.endsContinuous {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {N} {A : Mover (Γ.test U Z) (Bytes × Sig)} {B : Forger Γ}
    (row : Γ.ρ ∈ rows) (lt : Γ.ρ.T < Γ.ρ.N) (same : ∀ o a key, (B o a key).Same (forgerLate (Γ.test U Z) shift N A o a key)) :
    keyOnlyLate (shownDeal U) B ≤ latticesContinuous U B :=
  (Ending.ends Γ U Z N A B row lt same).trans (step_link _
    (Ending.ideal_le (T := Γ.test U Z) same (onGrid (Γ.ρ.grid.1, Γ.ρ.grid.2)) fun x => toOpen U x.1))
theorem shiftedContinuous_of (h₃ : ArguesLate) (h₂ : RealizesLate) (hF : FilledLate) (hC : CallingLate) (hS : SessionsLate)
    (forges : ForgesLate) (fails : FailsLate) : ShiftedContinuous := by
  intro Γ test C n Qr U j A rd sub cnt
  obtain ⟨⟨z, t, f, l, α⟩, qa, qs, l₁, l₂, q, r⟩ := rd.caps.1
  have row := rd.row.1
  have fit : Fitting Γ n.extracted.realized := ⟨row, rd.sized, fun _ => by rw [z, t, f, l]; exact Qty.figured _ rd.rotation _ (rd.sized _), rd.covers,
    by rw [α]; norm_num, by rw [α]; norm_num, lt_of_lt_of_le (by norm_num) l₁⟩
  set pass : Deal Γ.ρ → Prop := fun d => ∀ i ∉ C, Clear Γ.Δ test d i
  obtain ⟨a₃, c₃⟩ := h₃ Γ pass C n Qr A row rd.sized (nearHaarTame _ rd.rotation) cnt
  obtain ⟨a₂, c₂⟩ := h₂ Γ pass C n.extracted Qr _ row rd.sized (Hybrid.few_of row sub) c₃
  have a₁ := Join.toKeyOnly hF hC hS forges fails j fit rd.rests rd.caps.2.2 sub c₂
  have up := Ending.endsContinuous (B := solver' C n Qr U j A) row rd.row.2 fun o a key => ((hC Γ pass _ C U j _ fit sub c₂).2 o a key).1
  have m : Γ.ρ.m ≤ 9 := (by decide : ∀ ρ ∈ rows, ρ.m ≤ 9) _ row
  have read := Qty.reading n.extracted.realized Γ.ρ.m (keyOnlyLate (shownDeal U) (solver' C n Qr U j A)) rd.caps.1 m ENNReal.toReal_nonneg (rd.covers 0).1
  rw [show n.extracted.realized.Qa = n.Qa from rfl, show n.extracted.realized.spill = n.spill from rfl] at read
  have R0 : (0 : ℝ) ≤ 2 ^ (0.41 : ℝ) * n.R := mul_nonneg (by positivity) (zero_le_one.trans r)
  have mx := mul_le_mul_of_nonneg_left (max_le_max_left (2⁻¹ ^ 192 : ℝ) (add_le_add_left (add_le_add_left up (n.Qa * n.spill))
    ((n.extracted.realized.calls + 2 ^ 102) ^ 2 / 2 ^ 513))) R0
  refine le_trans ?_ (in_print (Join.specified rd) rd.caps.2.1 Qr _)
  exact a₃.trans ((add_le_add_left (a₂.trans (add_le_add_left (a₁.trans (read.trans (add_le_add_right mx _))) _)) _).trans_eq
    (by simp only [Join.unlisted]; ring))
theorem shiftedLinked_of (h₃ : ArguesLate) (h₂ : RealizesLate) (hC : CallingLate) : ShiftedLinked := by
  intro Γ test C n Qr U j A rd sub cnt
  obtain ⟨⟨z, t, f, l, α⟩, qa, qs, l₁, l₂, q, r⟩ := rd.caps.1
  have row := rd.row.1
  have fit : Fitting Γ n.extracted.realized := ⟨row, rd.sized, fun _ => by rw [z, t, f, l]; exact Qty.figured _ rd.rotation _ (rd.sized _), rd.covers,
    by rw [α]; norm_num, by rw [α]; norm_num, lt_of_lt_of_le (by norm_num) l₁⟩
  set pass : Deal Γ.ρ → Prop := fun d => ∀ i ∉ C, Clear Γ.Δ test d i
  obtain ⟨a₃, c₃⟩ := h₃ Γ pass C n Qr A row rd.sized (nearHaarTame _ rd.rotation) cnt
  obtain ⟨a₂, c₂⟩ := h₂ Γ pass C n.extracted Qr _ row rd.sized (Hybrid.few_of row sub) c₃
  exact step_link _ (Ending.ideal_le (T := Γ.test U n.extracted.realized.Z) (B := solver' C n Qr U j A)
    (fun o a key => ((hC Γ pass _ C U j _ fit sub c₂).2 o a key).1) (onGrid (Γ.ρ.grid.1, Γ.ρ.grid.2)) fun x => toOpen U x.1)
theorem unforgedContinuous_of (h₁ : Plants) (h₂ : Picks) (h₃ : ShiftedContinuous) : UnforgedContinuous := by
  intro Γ test C n Qr R _ R₀ U j A ready sub cnt
  have few : #C < Γ.ρ.T := Hybrid.few_of ready.row.1 sub
  obtain ⟨a₁, c₁⟩ := h₁ Γ test C n Qr R R₀ A ready.row.1 ready.row.2 ready.rests.1 few cnt
  obtain ⟨a₂, c₂⟩ := h₂ Γ test C n Qr R _ ready.row.1 ready.rests.1 few c₁
  exact a₁.trans ((add_comm ..).trans_le (add_le_add_right (a₂.trans (mul_le_mul_of_nonneg_left
    (h₃ Γ test C (guessed n) Qr U j _ ready sub c₂) (by positivity))) _))
theorem closedKeysContinuous_of (h : UnforgedContinuous) : ClosedKeysContinuous := by
  intro ρ row lt L Qa Qs q qM Γ n a s cap C Qr R _ R₀ U j A sub cnt
  obtain ⟨r, -, -, sp⟩ := written_specified row L (q := q + 2 ^ 30 * qM) (qM := qM) a s cap
  obtain ⟨f, c₁, c₂, c₃, c₄, c₅, -⟩ := sp.caps
  exact h Γ _ C n Qr R R₀ U j A ⟨⟨row, lt⟩, sp.sized, sp.rotation, ⟨unweighted_cut ρ L, checks_tried row L⟩, sp.covers,
    ⟨f, c₁, c₂, c₃, c₄, c₅, le_rfl⟩, cap, rfl⟩ sub cnt

end Glaze.Game.Generated
