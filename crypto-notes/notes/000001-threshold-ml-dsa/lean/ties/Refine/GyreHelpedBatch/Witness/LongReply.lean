import Refine.GyreHelpedBatch.Main.Relay
import GyreHelped.Engine.Proof.Deal.Points
/-! # An honest last reply of setting B can pass 2^32 bytes, and stays within the cap on replies -/
noncomputable section
namespace Refine.GyreHelpedBatch.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open List (ofFn)

/-- The last reply of a helper in setting B holds `N - T + 1` lists of all handed values. -/
theorem last_long (O : Oracles) (w : Member) (y : Party w.c) (hs : w.c.shared = false) :
    (w.c.N - w.c.T + 1) * ((23 * w.c.handed + 7) / 8) ≤ (y.last O w).length := by
  have v := w.valid
  have card : #(univ \ Deal.maskSeeds w.c.N w.c.T w.me) = w.c.N - w.c.T := by
    rw [Finset.card_univ_diff, Fintype.card_fin, Deal.maskSeeds, Deal.card_within v.1.2.1]
  unfold Party.last
  simp only [hs, Bool.false_eq_true, if_false, List.length_cons, List.length_append, List.length_flatMap, wire_length, List.length_map,
    List.length_range]
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have : (w.c.N - w.c.T) * ((23 * w.c.handed + 7) / 8) ≤ ∑ i : Fin w.c.N,
      (4 + (23 * (Deal.maskSent (Deal.maskSeeds w.c.N w.c.T w.me) (fun i : Fin w.c.N => y.stream O w w.me (w.c.M + i)) w.c.handed i).length + 7) / 8 +
        (y.mac O w w.me (w.c.M + i) 3 (ofFn y.kid) (y.handBody w ((List.range w.c.handed).map (Deal.masked (Deal.maskSeeds w.c.N w.c.T w.me)
          (fun i : Fin w.c.N => y.stream O w w.me (w.c.M + i)) y.kept))
          (Deal.maskSent (Deal.maskSeeds w.c.N w.c.T w.me) (fun i : Fin w.c.N => y.stream O w w.me (w.c.M + i)) w.c.handed i))).length) := by
    rw [← card, ← smul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    rw [Deal.maskSent, if_neg (Finset.mem_sdiff.1 hi).2, List.length_map, List.length_range]
    omega
  rw [Nat.add_mul]
  omega
/-- At the valid committee of 1,024 holders, threshold 342, and 7 helpers, each honest last reply has more than `2^32` bytes. -/
theorem last_not_small (O : Oracles) (w : Member) (y : Party w.c) (hc : w.c = ⟨1024, 342, 7, 2, 1, 1, false⟩) : ¬ GyreHelped.Small (y.last O w) := by
  have := last_long O w y (by rw [hc])
  have e : (w.c.N - w.c.T + 1) * ((23 * w.c.handed + 7) / 8) = 5664791072 := by rw [hc]; decide
  unfold GyreHelped.Small
  omega
/-- At each valid committee the last reply is within the premise of `Relays`, under a digest of 64 bytes. -/
theorem last_within (O : Oracles) (w : Member) (y : Party w.c) (hd : y.dg.length = 64) : (y.last O w).length < 2 ^ 40 := by
  obtain ⟨⟨-, -, v1⟩, -, ⟨-, v2⟩, -⟩ := w.valid
  have hh : w.c.handed ≤ 2 ^ 22 := by unfold Committee.handed; omega
  have hm : (y.macs O w 2 (ofFn y.kid) (keyImage y.rho y.t)).length = 32 * w.c.M := by
    unfold Party.macs
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => 32) fun a _ => by split_ifs; exacts [List.length_replicate, List.length_ofFn]]
    simp [mul_comm]
  unfold Party.last
  rw [List.length_append, List.length_cons, hm]
  split_ifs
  · simp; omega
  · simp only [List.length_append, List.length_flatMap, wire_length, List.length_map, List.length_range, List.length_ofFn, hd, Party.mac]
    refine lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_left (List.sum_le_card_nsmul _ (2 ^ 25) fun x hx => ?_) _) _) ?_
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      unfold Deal.maskSent
      split_ifs <;> simp <;> omega
    · rw [List.length_map, List.length_finRange, smul_eq_mul]
      omega
example : Committee.Valid ⟨1024, 342, 7, 2, 1, 1, false⟩ := by simp [Committee.Valid]
end Refine.GyreHelpedBatch.Witness
