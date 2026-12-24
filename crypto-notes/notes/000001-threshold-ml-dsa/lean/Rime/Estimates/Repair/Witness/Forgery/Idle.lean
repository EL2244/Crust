import Rime.Estimates.Repair.Witness.Forgery.IdleStatement
import Rime.Estimates.Repair.Witness.Identity
open Rime.Estimates.Repair.Closed Rime.Estimates.Repair.Identity
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Estimates.Repair.Model.Idle
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Model.Closed (eps)
open Rime.Estimates.Repair.Closed (nothing side size printed world side_nothing hiddenSeeds)
variable {ρ : Row}
theorem at_of (hρ : ρ ∈ rows) {g r m k : ℕ} (cap : r ≤ 2 ^ 64) (cap' : m ≤ 2 ^ 24) (x u : ℝ) (hu : eps (Closed.size ρ (2 ^ 128) (2 ^ 93)) ≤ u)
    (hx : 59 + (r : ℝ) / 2 ^ 15 + 2001 / 1000 * m + 1001 / 1000 * m + g * (1001 / 1000 * r + 16) + 2 * ρ.n * (1 + r / 2 ^ 22) ≤ x)
    (hk : x * u + 1 / 2 ^ 180 ≤ 1 / 2 ^ k) : At ρ g r m k := by
  obtain ⟨t2, -, tn⟩ := (Closed.entry ρ hρ).1.t
  have n10 : ρ.n ≤ 10 := (by decide : ∀ ρ ∈ rows, ρ.n ≤ 10) ρ hρ
  obtain ⟨C, -, c⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.n))) (n := ρ.t - 1) (by simp; omega)
  obtain ⟨h, -, hh⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (by simp; omega)
  obtain ⟨ld, e⟩ := Rime.Live.lead_some (G := setting ρ (world C h g r)) (one_le_two.trans t2) tn.le ⟨C, c⟩
  have inj (k) : Injective fun x : Key => x.bytes ++ List.replicate k (0 : Fin 256) :=
    fun _ _ e => List.ofFn_injective (List.append_cancel_right e)
  have len (k) (x : Key) : (x.bytes ++ List.replicate k (0 : Fin 256)).length = 32 + k := by
    rw [List.length_append, List.length_replicate, B.bytes, List.length_ofFn]
  let w : Encoding.Wire (setting ρ (world C h g r)) :=
    ⟨7, "rime/flags-65/", fun x => x.bytes ++ .replicate 2560 0, fun _ => .replicate 1568 0, fun x => x.bytes ++ .replicate 1536 0, none⟩
  have ct : #C + 1 = ρ.t := by omega
  have e0 : 0 ≤ eps (Closed.size ρ (2 ^ 128) (2 ^ 93)) := by unfold eps; positivity
  have m64 : m ≤ 2 ^ 64 := cap'.trans (by norm_num)
  refine ⟨world C h g r, ⟨C, c⟩, ld, w, Bound.Idle.junk _ (0, [], []), ?_⟩
  intro K
  let _ := K.caps
  refine ⟨⟨ct, rfl, rfl⟩,
    ⟨hh, subset_rfl, e, cap.trans (by norm_num), fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl⟩,
    ⟨⟨cap, le_rfl, le_rfl, le_rfl⟩, m64, m64, m64⟩, ⟨le_rfl, le_rfl, by show 2 * 2 ^ 92 + 1 ≤ 2 ^ 94; norm_num, le_rfl, le_rfl⟩,
    ⟨⟨inj _, fun _ _ _ => rfl, inj _, len 2560, fun _ => List.length_replicate⟩, len 1536, rfl⟩, toy_rarely, Slip.toy,
    fun _ => trivial, fun _ => trivial, fun d c => ⟨fun j => ?_, ?_, ?_⟩⟩
  · exact (idleBoth ρ (counting (world C h g r) j) (wire j w) (moveOut j _) fun _ _ => rfl).2 d _ ld c _
  · exact (idleBoth ρ (world C h g r) w _ fun _ _ => rfl).2 d _ ld c _
  rw [side_nothing, show hiddenSeeds ρ (world C h g r) = 1 from if_pos ct, show 2 * 2 ^ 92 = 2 ^ 93 by norm_num, added]
  refine le_trans (add_le_add ?_ ?_) hk
  · refine le_trans (le_of_eq ?_) (mul_le_mul hx hu e0 (le_trans (by positivity) hx))
    show (59 + (r : ℝ) / 2 ^ 15 + 2001 / 1000 * m + 1001 / 1000 * m + g * (1001 / 1000 * (1 : ℕ) * r + 16)) * _ +
      2 * ρ.n * (_ * 0 + (1 + r / 2 ^ 22) * _) = _
    push_cast; ring
  · show (m : ℝ) * m * (ρ.n * m + m) / 2 ^ 256 ≤ _
    have a : (m : ℝ) ≤ 2 ^ 24 := by exact_mod_cast cap'
    have b : (ρ.n : ℝ) ≤ 10 := by exact_mod_cast n10
    calc (m : ℝ) * m * (ρ.n * m + m) / 2 ^ 256 ≤ 2 ^ 24 * 2 ^ 24 * (10 * 2 ^ 24 + 2 ^ 24) / 2 ^ 256 := by gcongr
      _ ≤ _ := by norm_num
/-- The idle witness for the forgery game. -/
theorem claims : Claims := fun ρ hρ => by
  have k : (ρ.n ≤ 5 ∧ ρ.t ≤ 4) ∨ (ρ.n = 7 ∧ ρ.t ≤ 5) ∨ (ρ.n = 9 ∧ ρ.t ≤ 6) ∨ (ρ.n = 10 ∧ ρ.t ≤ 7) := by revert ρ; decide
  have go (n t e a b : ℕ) (u : ℝ) (hn : ρ.n ≤ n) (n10 : n ≤ 10) (ht : ρ.t ≤ t) (he : honestCalls ρ = e) (hp : printed ρ = (a, b))
      (hu : ((t + 1) * 2 ^ 128 + 2 ^ e * (2 ^ 93 + 4) + 2 ^ 87 : ℝ) / 2 ^ 256 ≤ u)
      (ha : (12304 / 100 + 3002 / 1000 * n) * u + 1 / 2 ^ 180 ≤ 1 / 2 ^ a) (hb : 10011 / 10000 * 2 ^ 48 * u + 1 / 2 ^ 180 ≤ 1 / 2 ^ b) :
      At ρ 1 ρ.n 16 (printed ρ).1 ∧ At ρ (2 ^ 24) (2 ^ 24) (2 ^ 24) (printed ρ).2 := by
    have t' : (ρ.t : ℝ) ≤ t := Nat.cast_le.2 ht
    have n' : (ρ.n : ℝ) ≤ n := Nat.cast_le.2 hn
    have n'' : (n : ℝ) ≤ 10 := by exact_mod_cast n10
    have n0 : (0 : ℝ) ≤ ρ.n := Nat.cast_nonneg _
    have v : eps (Closed.size ρ (2 ^ 128) (2 ^ 93)) ≤ u := by
      refine le_trans ?_ hu
      unfold eps Closed.size; rw [he]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; gcongr
    rw [hp]
    exact ⟨at_of hρ (by omega) (by norm_num) _ u v (by push_cast; nlinarith only [n', n'', n0]) ha,
      at_of hρ (by norm_num) (by norm_num) _ u v (by push_cast; linarith only [n', n'']) hb⟩
  rcases k with ⟨n, t⟩ | ⟨n, t⟩ | ⟨n, t⟩ | ⟨n, t⟩
  · exact go 5 4 37 117 76 (9001 / 1000 / 2 ^ 128) n (by norm_num) t (if_pos n) (if_pos n) (by norm_num) (by norm_num) (by norm_num)
  · exact go 7 5 40 115 74 (38001 / 1000 / 2 ^ 128) n.le (by norm_num) t (by simp [honestCalls, n]) (by simp [printed, n])
      (by norm_num) (by norm_num) (by norm_num)
  · exact go 9 6 46 109 68 (2055001 / 1000 / 2 ^ 128) n.le (by norm_num) t (by simp [honestCalls, n]) (by simp [printed, n])
      (by norm_num) (by norm_num) (by norm_num)
  · exact go 10 7 49 106 65 (16392001 / 1000 / 2 ^ 128) n.le (by norm_num) t (by simp [honestCalls, n]) (by simp [printed, n])
      (by norm_num) (by norm_num) (by norm_num)
end Rime.Estimates.Repair.Model.Idle
