import Refine.MoulinMajorityFull.Proof.Game.Run.Lens
import Refine.MoulinMajorityFull.Proof.JoinShortSize
import Refine.MoulinMajorityFull.Proof.PackedDealRunPrep
open Refine.MoulinMajorityFull.Packed MoulinMajority MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Short
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup}

theorem zeroed_le (t : MoulinMajority.Task G) (n : ℕ) : zeroed t n ≤ roots t := by
  unfold zeroed roots
  rcases n - 3 with _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;> simp <;> omega

theorem packed_le (hG : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) (hk : t.slots ≠ 0) (i : Party G) (n : ℕ) (b : Message G) :
    ((packing t i n b).flatMap fun x => MoulinMajority.pack [x.1] x.2).length ≤ 220000000 := by
  have hP : Ok t := ⟨hG, ht, hk⟩
  obtain ⟨hw0, hw1, -, -, hk0, hk1, hc0, hc1, hck, htr0, htr1, hT⟩ := bounds hP
  have hca := cands_le hP
  have hB : polysPerVector t ≤ 11 * 128 * 32 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hc1) htr1
  have hlen : ((packing t i n b).flatMap fun x => MoulinMajority.pack [x.1] x.2).length =
      (((packing t i n b).map (·.1)).map fun f => Form.size [f]).sum := by
    rw [List.length_flatMap, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    exact pack_length_size _ _
  rw [hlen]
  by_cases h2 : n = 2
  ·
    subst h2
    rw [packing_two_forms]
    have t1 := toldAt_le_count hP i false false (count t false).1
    have t2 := toldAt_le_count hP i true false (count t true).1
    have t3 := toldAt_le_count hP i true true (count t true).2
    have hs := (seat_counts hP).2.2.2.1
    have hkw : t.slots - 1 ≤ Packed.width t := by
      have e : Packed.width t = #t.parties - t.f := rfl
      simp only [deg] at hs
      omega
    have hmix : mixing t ≤ 128 * 352 := mixing_le hP
    have hmixw : Packed.width t * mixing t ≤ 128 * (11 * 32 + 128) := by
      show Packed.width t * (polysPerUnit t * ceilDiv (11 * t.attempts) (Packed.width t)) ≤ _
      rw [Nat.mul_left_comm]
      exact (Nat.mul_le_mul_left _ (width_per_le _ _ hw0)).trans (Nat.mul_le_mul hc1 (by omega))
    have htied : Packed.width t * tied t ≤ 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t + Packed.width t :=
      width_per_le _ _ hw0
    have hcc : 11 * polysPerUnit t * t.candidates ≤ 11 * 128 * 40 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hc1) hca
    have hkt : Packed.width t * (t.slots * tied t) ≤ 63 * (11 * 128 * 40 + 242 * 16 + 128) := by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul hk1 (by omega)
    have hks := k_sum_le (plan t)
    have hpr := products_le hP
    have cp := count_plain (t := t)
    have ck := count_kept (t := t)
    have cq := count_kept_q (t := t)
    have hcov : (t.slots - 1) * coverDealings t ≤
        62 * (128 * 352) + (11 * 128 * 40 + 242 * 16 + 128) + (25 * (11 * 128 * 32) + 2695 * 16 + 128) := by
      unfold coverDealings
      rw [Nat.mul_add, Nat.mul_add]
      have a1 : (t.slots - 1) * mixing t ≤ 62 * (128 * 352) := Nat.mul_le_mul (by omega) hmix
      have a2 : (t.slots - 1) * tied t ≤ Packed.width t * tied t := Nat.mul_le_mul_right _ hkw
      have a3 : (t.slots - 1) * ceilDiv (start t 12) (Packed.width t) ≤ Packed.width t * ceilDiv (start t 12) (Packed.width t) :=
        Nat.mul_le_mul_right _ hkw
      have a4 := width_per_le (Packed.width t) (start t 12) hw0
      have a5 := start_twelve (t := t)
      omega
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Form.size, MoulinMajority.width, Bool.false_eq_true, if_false, if_true, ite_true, ite_false]
    omega
  ·
    have hsh : openedIn t n ≤ polysPerVector t + roots t + 242 * attemptGroups t := by
      have := zeroed_le t n
      unfold openedIn Packed.ahead
      split_ifs <;> omega
    have hr : roots t = 22 * polysPerVector t + 764 * attemptGroups t := rfl
    simp only [packing, if_pos h2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Form.size, MoulinMajority.width, Bool.false_eq_true, if_false, if_true, ite_true, ite_false]
    omega
end Refine.MoulinMajorityFull.Short
