import Rime.Estimates.Repair.Proof.Closed.Join
import Rime.Estimates.Repair.Proof.End.All
import Rime.Estimates.Repair.Proof.JoinAll
import Rime.Estimates.Repair.Proof.LateKeys.Top
import Rime.Estimates.Repair.Statement.SolverRows
open Rime.Estimates.Bound Rime.Estimates.Repair.LateKeys Rime.Estimates.Repair.Reductions
noncomputable section
namespace Rime.Estimates.Repair.Closed
open Classical Finset Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Reductions
open Rime.Estimates.Keygen (width)
variable [M : Caps]
omit M in
theorem small {ρ : Row} (hρ : ρ ∈ rows) {W : World ρ.n} (few : #W.C < ρ.t) : let u := Keygen.work (setting ρ W) (Rest.Share.work ρ)
    (4 * u + 1 ≤ 2 ^ (honestCalls ρ + 9) ∧ 4 * (u * (u + 2)) + 3 ≤ 2 ^ (honestCalls ρ + 9)) ∧
    (∀ k ≤ 2, ∀ m ≤ 2 ^ 30, 30 * (u * (u + width (setting ρ W) + 1) + 1) * k + 2 * m ≤ 2 ^ (honestCalls ρ + 9)) ∧
    (∀ x ≤ 2 * Rest.Share.work ρ, ∀ y ≤ 16421, 16 + (ρ.n + 2) * (x + 3 * ((ρ.K + 1) * y)) ≤ 2 ^ 30) ∧
    max (Rest.Share.work ρ) (ρ.n * (ρ.n + 1)) ≤ 2 ^ 30 := by
  intro u
  obtain ⟨z, -⟩ := entry ρ hρ
  obtain ⟨t2, t7, tn⟩ := z.t
  have n10 := z.n
  have K := z.K
  have w : Rest.Share.work ρ ≤ 21164 :=
    (Nat.mul_le_mul (show 2 * ρ.n + 24 ≤ 44 by omega) (show ρ.K + 1 ≤ 481 by omega)).trans (by norm_num)
  have wd : (setting ρ W).width + 1 ≤ ρ.n + ρ.n.choose (ρ.t - 1) + 1 :=
    Nat.succ_le_succ (Nat.add_le_add_left (parts_length (setting ρ W)) _)
  have uu : u ≤ 3 * load ρ := Nat.mul_le_mul_left 3 (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left wd 2)) _)
  have κ : width (setting ρ W) ≤ 7 := max_le (by norm_num) (by show #W.C + 1 ≤ 7; omega)
  have n₁ : u * (u + 2) ≤ 9 * (load ρ * load ρ) + 6 * load ρ := (Nat.mul_le_mul uu (Nat.add_le_add_right uu 2)).trans (le_of_eq (by ring))
  have n₂ : u * (u + width (setting ρ W) + 1) ≤ 9 * (load ρ * load ρ) + 24 * load ρ :=
    (Nat.mul_le_mul uu (show _ ≤ 3 * load ρ + 8 by omega)).trans (le_of_eq (by ring))
  have two := z.two
  have low := z.low
  rw [show 2 ^ (honestCalls ρ + 9) = 512 * 2 ^ honestCalls ρ by ring]
  generalize 2 ^ honestCalls ρ = E at two low
  refine ⟨⟨by omega, by omega⟩, fun k hk m hm => ?_, fun x hx y hy => ?_, max_le (by omega)
    ((Nat.mul_le_mul n10 (show ρ.n + 1 ≤ 11 by omega)).trans (by norm_num))⟩
  · refine (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 30 (Nat.add_le_add_right n₂ 1)) hk) _).trans ?_
    omega
  · have := Nat.mul_le_mul (show ρ.K + 1 ≤ 481 by omega) hy
    have := Nat.mul_le_mul (show ρ.n + 2 ≤ 12 by omega) (show x + 3 * ((ρ.K + 1) * y) ≤ 42328 + 3 * (481 * 16421) by omega)
    omega
section
variable {ρ : Row} {W : World ρ.n} {I Q α D : Type} {R : Q → Type} {L : Layer _ _ _ I R α} {o : Q → Bool}
  {F : Reductions.Inner ρ W → I → Prog Q R α} {data : L.σ → D} {fits : D → Prop} {k w : ℕ} {ok : Clause}
omit M in
theorem counted_of (h : Solver L Wide.mark o F data fits k w False ok) (hk : k ≤ max 2 (#W.C + 1)) (hw : w ≤ 2 ^ (honestCalls ρ + 9)) :
    Counted o F := ⟨L, D, data, fits, k, w, ok, hk, hw, h⟩
omit M in
theorem counted_at (g : End.Weights) {n} (h : End.SolverAt n L Wide.mark o F data fits k w ok) (hk : k ≤ max 2 (#W.C + 1))
    (hw : w ≤ 2 ^ (honestCalls ρ + 9)) : Counted o F := counted_of ((g ..).2 n h) hk hw
omit M in
theorem counted_adds (g : End.Weights) (h : Solver L Wide.mark o F data fits k w True ok) (hk : k ≤ max 2 (#W.C + 1))
    (hw : w ≤ 2 ^ (honestCalls ρ + 9)) : Counted o F := counted_at g ((g ..).1.2 h) hk hw
end
omit M in
theorem half (x : ℕ) : 2 * x + 1 ≤ 4 * x + 1 ∧ 2 * x + 1 ≤ 4 * x + 3 := by omega
variable {ρ : Row} (hρ : ρ ∈ rows) {W : World ρ.n} {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} (fit : Fit C' ld) (g : End.Weights)
include hρ fit g
theorem lattice_rows (a : Wide.Rows Wide.tested) (c r) : Counted (fun _ => false) (Reductions.mlweDistinguisher 512 c C' ld r) ∧
    Counted (fun _ => true) (Reductions.selfTargetSolver 512 C' ld r) ∧ Counted (fun _ => true) (msisSolver C' ld r) := by
  obtain ⟨-, top, box, s₃⟩ := small hρ (Bound.few hρ fit)
  have w := Nat.le_mul_of_pos_left (Rest.Share.work ρ) two_pos
  obtain ⟨x, y, z⟩ := ((a ρ hρ W C' ld orders fit ch_ok).2 r).2
  delta Reductions.mlweDistinguisher Reductions.selfTargetSolver msisSolver Reductions.boxStage signStage
  exact ⟨counted_adds g (x _) le_rfl (top 2 le_rfl _ (box _ w _ (by norm_num [orders]))),
    counted_adds g y le_rfl (top 2 le_rfl _ (box _ w _ (by norm_num [orders]))), counted_adds g z le_rfl (top 1 one_le_two _ s₃)⟩
theorem forger_row (e : End.Rows Wide.tested) (r) : Counted (fun _ => true) (Reductions.keyOnlyForger 512 C' ld r) := by
  obtain ⟨-, top, box, -⟩ := small hρ (Bound.few hρ fit)
  obtain ⟨-, ⟨x, -⟩, -⟩ := e ρ hρ W C' ld orders fit ch_ok r
  delta Reductions.keyOnlyForger Reductions.boxStage signStage
  dsimp only [End.Below] at x
  exact counted_at g x le_rfl (top 2 le_rfl _ (box _ le_rfl _ (by norm_num [orders])))
omit hρ fit g
theorem rows_of (a : Wide.Rows Wide.tested) (b : LateKeys.Rows) (e : End.Rows Wide.tested) (g : End.Weights) : Rows := by
  intro ρ hρ W C' ld fit c
  obtain ⟨⟨s₁, s₂⟩, -⟩ := small hρ (Bound.few hρ fit)
  have two : 2 ≤ max 2 (#W.C + 1) := le_max_left _ _
  obtain ⟨a₁, a₂⟩ := a ρ hρ W C' ld orders fit ch_ok
  have b := b ρ hρ W C' ld orders fit ch_ok
  exact ⟨fun i => ⟨counted_of ((a₂ 0).1.1 i) two ((half _).1.trans s₁), counted_of (a₁ i) two s₁⟩,
    fun i j => counted_of ((a₂ 0).1.2.1 c i j) two ((half _).2.trans s₂), fun r => have l := lattice_rows hρ fit g a c r
      ⟨fun j i => counted_of ((b r).2 c j i) two s₂, fun i => counted_of ((a₂ r).1.2.2.2 c i) two s₂, l.1, l.2.1,
        forger_row hρ fit g e r, l.2.2⟩⟩
/-- Each named reduction but repairLister has counted calls. -/
theorem solverRows : Rows := rows_of Join.proved.2.1.2.2.2.2.2.1 claims.2.1 End.claims.2.2.1 End.claims.1
end Rime.Estimates.Repair.Closed
