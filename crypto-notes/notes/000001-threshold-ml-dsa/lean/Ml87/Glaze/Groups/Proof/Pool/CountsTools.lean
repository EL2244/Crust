import Ml87.Glaze.Centred.Game.Proof.Pool.CountsTools
import Ml87.Glaze.Groups.Proof.Pool.Flat
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.CountsTools` for keys on small groups.
/-! # What `control` pays -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Count
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical JointTest
open Glaze.Game.Hybrid (Paid)
export Glaze.Game.Hybrid.Count (ret draw one seq free rest map loop loop_le loop_free elim serve via two digested accepted)
variable {Γ : Setting}

section Rules
variable {Q α δ : Type} {R : Q → Type} {c : Q → ℕ} {a n : ℕ}
theorem members {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α} (hN : Γ.ρ.N ≤ 25) (a : ℕ) (le : 25 * a ≤ n)
    (hf : ∀ l, Paid c (f l) a) : Paid c (forMembers S d f) n :=
  loop_le 25 a hN le fun l => by split; exacts [hf l, trivial]
theorem climbed {node : δ → δ → Prog Q R δ} (hn : ∀ l r, Paid c (node l r) a) (d p x s) : Paid c (HashTree.climb node d p x s) (d * a) := by
  induction d generalizing p s with
  | zero => trivial
  | succ d ih =>
    obtain _ | ⟨y, s⟩ := s
    · trivial
    · exact seq (d * a) a (Nat.succ_mul ..).ge (ih _ _) fun _ => elim trivial fun _ => map (by split <;> exact hn _ _)
end Rules

/-- Prices of the operations: `m` for a mask, `h` for another oracle, `s` for a score, `v` for a check, nothing for a link and `u` for the rest. -/
def weight (m h s v u : ℕ) : Op Γ → ℕ
  | .ora (.mask ..) => m | .hash _ | .ora _ => h | .score .. => s | .check .. => v | .link .. => 0 | _ => u
variable {m h s v u : ℕ}
theorem steered (t : Rules) (k : Public) (mu : Bytes) (x : Pad 11) : Paid (weight (Γ := Γ) m h s v u) (steer t k mu x) (2048 * h) :=
  seq (1024 * h) (1024 * h) (by omega) (loop fun _ => one _ le_rfl) fun _ => rest (loop fun _ => map (one _ le_rfl)) fun _ => trivial
variable (row : Γ.OnLines)
include row
theorem rebound_paid (id : Sid) (p : Held Γ) (b k sum path seeds) : Paid (weight m h s v u) (rebound id p b k sum path seeds) (37 * h) := by
  have d : p.order.depth ≤ 9 := (Nat.clog_mono_right 2 (K_le row _)).trans (by norm_num)
  exact seq (25 * h) (12 * h) (by omega) (members (N_le row) h le_rfl fun _ => one _ le_rfl) fun _ =>
    seq h (11 * h) (by omega) (one _ le_rfl) fun _ => seq h (10 * h) (by omega) (one _ le_rfl) fun _ =>
    seq (9 * h) h (by omega) (.mono (climbed (fun l r => one (Op.ora (.sumTree l r)) le_rfl) ..) (Nat.mul_le_mul_right h d)) fun _ => elim trivial fun _ => map (one _ le_rfl)
theorem controlled (k : Public) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In Γ) (l : Ledger Γ) :
    Paid (weight m h s v u) (control k i run x l) (2110 * h + 306 * s + 25 * v + u) := by
  have hash (x) : Paid (weight (Γ := Γ) m h s v u) (op (.hash x)) h := one _ le_rfl
  have hN := N_le row
  rcases x with t | x
  · cases t <;> trivial
  cases x with
  | join id S B =>
    rw [control]; split
    · exact seq u 0 (by omega) (one _ le_rfl) fun _ => by split <;> trivial
    · trivial
  | ready id =>
    rw [control]; split
    · exact seq u 0 (by omega) (one _ le_rfl) fun _ => trivial
    · trivial
  | commit id b =>
    rw [control]; split
    · split
      · exact seq u 0 (by omega) (one _ le_rfl) fun _ => trivial
      · trivial
    · trivial
  | reveal id b e =>
    rw [control]; split
    · split
      · exact seq (2 * h) (h + u) (by omega) (digested hash _ _) fun _ => seq h u le_rfl (one _ le_rfl) fun _ =>
          rest (one _ le_rfl) fun _ => trivial
      · trivial
    · trivial
  | score id b picks =>
    rw [control]; split
    · split
      · refine seq (306 * (h + s)) 0 (by omega) (loop_le 306 (h + s) (K_le row _) le_rfl fun _ => seq h s le_rfl (hash _) fun _ => ?_) fun _ => trivial
        dsimp only; split
        exacts [map (one _ le_rfl), trivial]
      · trivial
    · trivial
  | prove id b n sum path seeds os =>
    rw [control]; split
    · split
      · split
        · refine seq (37 * h) (25 * h + (2048 * h + u)) (by omega) (rebound_paid row ..) fun _ =>
            seq _ _ le_rfl (members hN h le_rfl fun _ => one _ le_rfl) fun _ => seq _ _ le_rfl (steered ..) fun _ => elim trivial fun _ => ?_
          split
          exacts [map (one _ le_rfl), trivial]
        · trivial
      · trivial
    · trivial
  | answer id b ls =>
    rw [control]; split
    · split
      · refine free (one _ le_rfl) fun _ => seq (25 * v) (h + u) (by omega) (members hN v le_rfl fun _ => one _ le_rfl) fun _ => ?_
        split
        · exact seq h u le_rfl (one _ le_rfl) fun _ => rest (one _ le_rfl) fun _ => trivial
        · trivial
      · trivial
    · trivial

end Glaze.Game.Joined.Hybrid.Count
