import Rime.Estimates.Proof.Bound.NumReal
import Rime.Estimates.Proof.Figures.Row
import Rime.Estimates.Proof.GridRows
import Rime.Estimates.Proof.Statement.Num
open Rime.Constants
noncomputable section
namespace Rime.Estimates.Num
open Real Finset Shared.Games Shared.GamesRime Rime.Estimates.Rest.Core
variable {F : Frame} {φ : Figures}
theorem unset_nonneg (v B) : 0 ≤ unsetBound F φ v B := by unfold unsetBound; positivity
theorem end_le {m f : ℕ} (N : Near1 F φ m) (l0 : 0 ≤ loopFactor F φ) (h0 : 0 ≤ φ.Fh) (he : φ.e = ec) (hA : φ.dA = deltaA)
    (hE : φ.dE = deltaE) (hc : φ.cell = cell) (hn : F.na ≤ 1000 * 2 ^ 64)
    (L : 0 ≤ F.least / (F.least - 1) ∧ F.least / (F.least - 1) ≤ f / 1000) (v B weak) :
    0 ≤ endBound F φ v B weak ∧ endBound F φ v B weak ≤
      ending f (Piece.problem F.dist F.hints ((toGrid F (.claim weak)).run B)) (unsetBound F φ v B) weak := by
  have d := deltas; have U := unset_nonneg (F := F) (φ := φ) v B
  have x : 0 ≤ Piece.problem F.dist F.hints ((toGrid F (.claim weak)).run B) := by
    cases F.dist <;> exact abs_nonneg _
  obtain ⟨c0, t⟩ := points_le hn
  have e0 : 0 ≤ φ.e := he ▸ by linarith [one_le_ec]
  have p0 := pow_nonneg l0 F.na
  unfold endBound ending; rw [hA, hE, hc]
  generalize Piece.problem _ _ _ = x' at *
  generalize unsetBound F φ v B = U' at *
  have last : ∀ {z z' : ℝ}, 0 ≤ z → z ≤ z' → 0 ≤ loopFactor F φ ^ F.na * (φ.Fh * (x' + deltaA + deltaE + z)) ∧
      loopFactor F φ ^ F.na * (φ.Fh * (x' + deltaA + deltaE + z)) ≤
        (1 + 1 / 2 ^ 20) * ((1 + 1 / 2 ^ 14) * (x' + 1 / 2 ^ 218 + z')) := fun {z z'} z0 hz => by
    have s : 0 ≤ x' + deltaA + deltaE + z := by linarith [d.1, d.2.1]
    exact ⟨mul_nonneg p0 (mul_nonneg h0 s), mul_le_mul N.1 (mul_le_mul N.2.2.2 (by linarith [d.2.2]) s (by norm_num))
      (mul_nonneg h0 s) (by norm_num)⟩
  cases weak
  · have y0 : 0 ≤ F.least / (F.least - 1) * (loopFactor F φ ^ F.na * U') + 8 * (F.na : ℝ) ^ 2 * cell + 8 * F.na / 2 ^ 384 :=
      add_nonneg (add_nonneg (mul_nonneg L.1 (mul_nonneg p0 U)) (mul_nonneg (by positivity) c0)) (by positivity)
    have y := add_le_add (mul_le_mul L.2 (mul_le_mul_of_nonneg_right N.1 U) (mul_nonneg p0 U) (by positivity)) t
    rw [← add_assoc] at y
    exact last (mul_nonneg (pow_nonneg e0 (2 * F.na)) y0) (mul_le_mul N.2.1 y y0 (by norm_num))
  · exact last U le_rfl
theorem numbersFlags : NumbersFlags := ⟨by decide, fun x hx => ⟨(rest_flags x hx).1, fun W high hq y hy => by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := rest_flags x hx
  have hρ := (List.of_mem_zip hx).1
  obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.1 hy
  have e : x.2.lam.getD #W.C (0, 0) = y := by rw [List.getD_eq_getElem?_getD, Option.mem_def.1 hy]; rfl
  have na : W.qS * x.1.K ≤ 1000 * 2 ^ 64 := by rw [mul_comm]; exact Nat.mul_le_mul r3 hq
  have m : Many.most x.1 W ≤ 10 := (min_le_left _ _).trans r2
  refine ⟨?_, ?_, (least_le r5 r7).2, loop_pow na, ec_pow ((Nat.mul_le_mul_left 2 na).trans (by norm_num)),
    ec_pow ((Nat.mul_le_mul m na).trans (by norm_num)), (Grid.rows_sound _ hρ).2⟩
  · obtain ⟨c, hc⟩ : ∃ c : ℕ × Rime.Num.Cert, FitsFlags x.1 x.2.lam high c.1 c.2 := by
      cases high
      exacts [(low_flags x hx).imp fun _ h => h.2, (high_flags x hx).imp fun _ h => h.2]
    have γ := gamma_le x.1.lnMZ x.1.Z (x.1.t - #W.C) (Many.most x.1 W)
    exact e ▸ lam_le (Figs.rows_fit _ hρ).fine hq hc (r1 ▸ hl) r2 r6 γ.1 γ.2
  · refine le_trans (le_of_eq ?_) (vector_mul (k := Many.most x.1 W * x.1.K) (j := 1 + x.1.family.length) hq (by omega))
    simp only [Many.lamS, Figs.figFlags]; push_cast; ring⟩⟩
theorem plainFlags : PlainFlags := ⟨by decide, fun x hx => ⟨(rest_flags x hx).1, fun W high hq y hy C' v B weak hv => by
  obtain ⟨-, -, r3, -, r5, -, r7⟩ := rest_flags x hx
  have n := (numbersFlags.2 x hx).2 W high hq y hy
  have na : W.qS * x.1.K ≤ 1000 * 2 ^ 64 := by rw [mul_comm]; exact Nat.mul_le_mul r3 hq
  have e := end_le (f := x.2.flip) n.2.2.2 loop_le.1 (Grid.rows_factor _ (List.of_mem_zip hx).1) rfl rfl rfl rfl na
    (least_le r5 r7) v ((Many.toIdeal C').run B) weak
  have e0 : 0 ≤ ec ^ (Many.most x.1 W * (W.qS * x.1.K)) := pow_nonneg (by linarith [one_le_ec]) _
  exact plain_le n.2.1 n.1 (order_le high).1 (mul_nonneg e0 e.1) (mul_le_mul n.2.2.2.2.2.1 e.2 e.1 (by norm_num)) hv⟩⟩
theorem claims : Claims := ⟨numbersFlags, plainFlags⟩
end Rime.Estimates.Num
