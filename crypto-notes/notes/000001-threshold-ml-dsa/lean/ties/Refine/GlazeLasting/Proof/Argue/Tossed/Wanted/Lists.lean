import Refine.GlazeJoined.Proof.Wanted.Code
import Refine.GlazeLasting.Proof.Argue.Tossed.Defs
import Refine.GlazeProof.Proof.MerkleList
import Refine.GlazeProof.Proof.Poly
/-! # The nodes that an opening sends, on lists -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Tossed
open GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open Glaze.Argument (lone ups Sib lone_cons ups_cons ups_le needed)

theorem wanted_eq (l : List ℕ) (h : l.Pairwise (· < ·)) :
    wanted 13 l = (List.range 13).flatMap fun k => (missing (ups^[k] l)).map (k, ·) := by
  refine List.flatMap_congr fun k _ => ?_
  obtain ⟨h1, h2⟩ := level_eq l h k
  simp only [← h2]
  rw [missing_eq _ h1 (· ^^^ 1 ∉ ups^[k] l) fun _ _ => by simp, List.map_map]; rfl
theorem level_le (l : List ℕ) (h : l.Pairwise (· < ·)) (b : ∀ p ∈ l, p < 2 ^ 13) (k : ℕ) (hk : k ≤ 13) :
    (ups^[k] l).length ≤ min (2 ^ (13 - k)) l.length ∧ ∀ x ∈ ups^[k] l, x < 2 ^ (13 - k) := by
  rw [(level_eq l h k).2]
  have small : ∀ x ∈ (l.map (· / 2 ^ k)).dedup, x < 2 ^ (13 - k) := fun x m => by
    obtain ⟨y, m', rfl⟩ := List.mem_map.1 (List.mem_dedup.1 m)
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hk]; exact b y m'
  refine ⟨le_min ?_ (by simpa using (List.dedup_sublist (l.map (· / 2 ^ k))).length_le), small⟩
  simpa using ((List.nodup_dedup _).subperm fun x m => List.mem_range.2 (small x m)).length_le
/-- A node that is sent lies in its level, beside a node on the path of a position. -/
theorem mem_wanted {l : List ℕ} (h : l.Pairwise (· < ·)) (b : ∀ p ∈ l, p < 2 ^ 13) {x : ℕ × ℕ} (m : x ∈ wanted 13 l) :
    x.1 < 13 ∧ x.2 < 2 ^ (13 - x.1) ∧ ∃ p ∈ l, x.2 / 2 = p / 2 ^ (x.1 + 1) := by
  simp only [wanted, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, List.mem_dedup] at m
  obtain ⟨k, hk, _, ⟨⟨p, mp, rfl⟩, -⟩, rfl⟩ := m
  have lt : p / 2 ^ k < 2 ^ (13 - k) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hk.le]; exact b p mp
  have e : 2 ^ (13 - k) = 2 * 2 ^ (12 - k) := by rw [← pow_succ']; congr 1; omega
  refine ⟨hk, ?_, p, mp, ?_⟩ <;> dsimp only <;> rw [xor_one]
  · generalize p / 2 ^ k = y at *; split <;> omega
  · rw [pow_succ, ← Nat.div_div_eq_div_mul]; generalize p / 2 ^ k = y; split <;> omega

end Refine.GlazeLasting.Argue.Tossed
