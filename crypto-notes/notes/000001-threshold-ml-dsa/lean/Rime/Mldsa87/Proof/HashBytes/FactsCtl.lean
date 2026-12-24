import Rime.Mldsa87.Proof.HashBytes.DigitLaw
import Rime.Mldsa87.Proof.HashBytes.OffsetLaw
import Rime.Mldsa87.Proof.HashBytes.ShortDigits
import Rime.Mldsa87.Proof.HashBytes.WitSpec
noncomputable section
namespace Rime.Mldsa87.Streamed
open Finset Function Shared.Games Common
theorem short_digits (ρ : Row) (m : 0 < ρ.m) (t : top ρ ≤ 255) (b : ∀ x ∈ ρ.bases, 2 ≤ x) : ∃ (d : Digits ρ) (u : B (280 * ρ.m)),
    (kept (plantDigits d u)).length < 256 * ρ.m ∧ digitsOf (plantDigits d u) ≠ d := by
  let d : Digits ρ := fun _ _ => .ofNat _ 1
  let u : B (280 * ρ.m) := fun _ => 255
  have n : ∀ v ∈ u.bytes, ¬ decide (v.val < top ρ) = true := fun v h => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
    exact fun c => absurd (of_decide_eq_true c) (not_lt.2 t)
  have k : kept (plantDigits d u) = [] := by
    rw [kept_taken, plant_bytes, (reset_none (ok := fun _ (v : Fin 256) => v.val < top ρ) (new := newDigit d) 0 n).1]
    exact (reset_none (ok := fun _ (v : Fin 256) => v.val < top ρ) (new := newDigit d) 0 n).2
  refine ⟨d, u, by rw [k]; exact Nat.mul_pos (by norm_num) m, fun e => ?_⟩
  have := congrArg Fin.val (congrFun (congrFun e ⟨0, m⟩) 0)
  have c := b _ (List.getElem_mem (l := ρ.bases) m)
  rw [digitsOf, k] at this
  simp only [d, Fin.val_ofNat, List.getD_nil, Fin.val_zero, Nat.zero_mod, Fin.getElem_fin] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  cases this
theorem state_low {q : ℕ → ℕ × Bool} {n : ℕ} (h : ∀ e < n, (q e).1 = 1712 + e) : state q n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := h n (by omega)
    rw [state, forth_at, if_neg (by omega), if_neg (by omega)]; exact ih fun e he => h e (by omega)
theorem short_offsets : ∃ y z, count fits 0 (words (plantOffset y z)) < 80 ∧ offsetOf (plantOffset y z) ≠ y := by
  obtain ⟨y, hy⟩ : ∃ y : Offsets, y.1 ⟨0, by norm_num⟩ = 1 := ⟨⟨fun p => if p.val < 80 then 1 else 0, by decide +kernel⟩, rfl⟩
  obtain ⟨z, w⟩ : ∃ z : B 816 × Ranks, ∀ v ∈ words z.1, ¬ fits 0 v = true := ⟨(fun _ => 255, fun _ => 0), by decide +kernel⟩
  have a := (state_back (wide_weight y) z.2.le).1
  have t : taken fits 0 (words (plantOffset y z)) = [] := by
    rw [plant_write, write_taken a, (reset_none (new := fun _ v => v) 0 w).2, List.mapIdx_nil]
  refine ⟨y, z, by rw [count_eq, t]; norm_num, fun e => ?_⟩
  generalize plantOffset y z = x at t e
  have o := state_low (q := picked (le (B.take 10 x)) (words x)) (n := 80) fun i l => by
    simp only [picked, t, List.getD_nil]; omega
  rw [← e, offsetOf_val, spread_state] at hy
  exact absurd (o.symm.trans hy) (by decide)
end Rime.Mldsa87.Streamed
namespace Rime.Mldsa87.Joined
open Shared.Games Rime.Mldsa87.Streamed
theorem shorts : Shorts :=
  have r : ∀ e ∈ Num.table, 0 < e.row.m ∧ top e.row ≤ 255 ∧ ∀ x ∈ e.row.bases, 2 ≤ x := by decide +kernel
  ⟨fun e h => short_digits _ (r e h).1 (r e h).2.1 (r e h).2.2, short_offsets⟩
def mixed : Row := ⟨0, 0, .uniform, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, [5, 7], 0, 0, 0, 0⟩
def first (ρ : Row) : Digits ρ := fun a p => .ofNat _ (if a.val = 0 ∧ p.val = 0 then 4 else 0)
theorem mixed_fails : 256 * mixed.m ≤ (kept (plantDigits (first mixed) fun _ => 250)).length ∧
    (digitsOf (plantDigits (first mixed) fun _ => 250) ⟨0, two_pos⟩ 0).val ≠ (first mixed ⟨0, two_pos⟩ 0).val := by decide +kernel
theorem needsShare : NeedsShare := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ rfl
  exact ⟨first _, fun _ => 250, mixed_fails.1, fun e => mixed_fails.2 (congrArg Fin.val (congrFun (congrFun e ⟨0, two_pos⟩) 0))⟩
theorem needsColumns : NeedsColumns := columns_needed
end Rime.Mldsa87.Joined
