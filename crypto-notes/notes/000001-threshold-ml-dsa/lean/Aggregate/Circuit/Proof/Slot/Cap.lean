import Aggregate.Circuit.Proof.Slot.Main

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Ring

namespace Aggregate.Circuit.Rounds.Circ.Slot

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8

theorem nacc_mono (s : ℕ → ℕ) (a : ℕ) : ∀ k, nacc s a ≤ nacc s (a + k)
  | 0 => le_rfl
  | k + 1 => (nacc_mono s a k).trans (by rw [← Nat.add_assoc, nacc]; omega)

theorem nacc_congr (s s' : ℕ → ℕ) (n : ℕ) (h : ∀ k < n, s k = s' k) : ∀ k ≤ n, nacc s k = nacc s' k
  | 0, _ => rfl
  | k + 1, hk => by
      rw [nacc, nacc, nacc_congr s s' n h k (by omega), h k (by omega)]

theorem sbyte_proj (z : ℕ → W) (k : ℕ) (hk : k < 128) : sbyte sL.proj z k = sbyte8 sL z k := by
  unfold sbyte sbyte8
  have h1 : 1 + k / 8 < 17 := by omega
  have h2 : 1 + k / 8 < 33 := by omega
  simp only [SibLayout.xofW, SibLayout8.xofW, dif_pos h1, dif_pos h2, SibLayout8.proj]

theorem accList_eq (s s' : ℕ → ℕ) (h : ∀ k < 128, s k = s' k) (hn : nacc s' 128 = 49) :
    accList s = accList8 s' := by
  have hn' : ∀ k ≤ 128, nacc s k = nacc s' k := nacc_congr s s' 128 h
  unfold accList accList8
  rw [show (256 : ℕ) = 128 + 128 from rfl, List.range_add, List.filter_append, List.map_append]
  have hnil : ((List.range 128).map (128 + ·)).filter (fun k => decide (nacc s' k < 49 ∧ s' k ≤ 207 + nacc s' k)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro k hk
    simp only [List.mem_map, List.mem_range] at hk
    obtain ⟨j, -, rfl⟩ := hk
    have := nacc_mono s' 128 j
    simp; omega
  rw [hnil, List.map_nil, List.append_nil]
  have hf : (List.range 128).filter (fun k => decide (nacc s k < 49 ∧ s k ≤ 207 + nacc s k)) =
      (List.range 128).filter (fun k => decide (nacc s' k < 49 ∧ s' k ≤ 207 + nacc s' k)) := by
    refine List.filter_congr fun k hk => ?_
    rw [List.mem_range] at hk
    rw [hn' k hk.le, h k hk]
  rw [hf]
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_filter, List.mem_range] at hk
  exact h k hk.1

theorem bval_ones7 : bval (fun i => decide (i < 7) && true) 7 = 127 := by decide

theorem slot_sib_two (m : List Octet) (hm1 : 72 ≤ m.length) (z : ℕ → W) (h : (slotCirc m).check z) :
    ∃ c, sibCap Shake.shake256 136 (ctB z) = some c ∧ outPairs sL.proj z = pairsOf c := by
  obtain ⟨-, -, -, hu3⟩ := check_units m z h
  obtain ⟨hs, -, -, hcap, -⟩ := check_rows m z h
  rw [if_pos (by omega)] at hs
  obtain ⟨h0, -⟩ := ands_split m z (check_ands m z h)
  have hs1 : ∀ x ∈ step1 sL, x.Ok z := fun x hx => h0 x (by simp [sibAnds8, hx])
  obtain ⟨hC, hn⟩ := counter_sound8 sL z hs1
  rw [hs, ones_eq, show (0xffffffffffffffff#64 : W) = BitVec.allOnes 64 from rfl, BitVec.allOnes_and] at hcap
  have hbits : ∀ i < 7, (z (sL.dW 15)).getLsbD (56 + i) = true := by
    intro i hi
    have := congrArg (fun v => BitVec.getLsbD v (56 + i)) hcap
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at this
    have hc : (0x7f#64 <<< 56).getLsbD (56 + i) = true := by
      interval_cases i <;> decide
    rw [hc] at this
    simpa using this
  have h127 : dAfter8 sL z 127 = 127 := by
    unfold dAfter8 db8
    have hf : ¬ ((15 : ℕ) = 31 ∧ (7 : ℕ) = 7) := by omega
    simp only [show 127 / 8 = 15 from rfl, show 127 % 8 = 7 from rfl, hf, if_false]
    rw [← bval_ones7]
    refine bval_congr fun i hi => ?_
    rw [show 8 * 7 + i = 56 + i by omega, hbits i hi]
    simp
  have hn128 : nacc (sbyte8 sL z) 128 = 49 := by
    have := hC 127 (by norm_num)
    rw [h127, show 127 + 1 = 128 from rfl] at this
    have hle := nacc_le (sbyte8 sL z) 128
    split_ifs at this with hlt <;> omega
  have hn7 : nacc (sbyte sL.proj z) 128 = 49 := by
    rw [nacc_congr _ _ 128 (sbyte_proj z) 128 le_rfl, hn128]
  obtain ⟨c, hc, hp⟩ := slot_sib m z h
  rw [sampleInBall_acc8 sL z hn] at hc
  obtain rfl := (Option.some.inj hc).symm
  refine ⟨_, ?_, hp⟩
  have hx : Shake.shake256 (bytesToBits (ctB z)) 136 = lanesBytes (xofLanes sL.proj z) 17 := by
    rw [Shake.shake256_lanes _ le_rfl, ← slot_absorb z hu3, List.take_of_length_le (by rw [lanesBytes_length])]
    refine Shake.lanesBytes_congr fun l hl => ?_
    rw [stLanes_state _ _ _ _ (by omega)]
    simp [xofLanes, hl, SibLayout.xofW, SibLayout8.proj, sL, st]
  rw [sibCap, hx, sampleInBall_acc sL.proj z hn7, accList_eq _ _ (sbyte_proj z) hn128]

theorem slot_sib_cap (m : List Octet) (hm : m.length ≤ 207) (z : ℕ → W) (h : (slotCirc m).check z) :
    ∃ c, sibCap Shake.shake256 (capOf m) (ctB z) = some c ∧ outPairs sL.proj z = pairsOf c := by
  unfold capOf
  split_ifs with hl
  · exact slot_sib_one m hl z h
  · exact slot_sib_two m (by omega) z h

end Aggregate.Circuit.Rounds.Circ.Slot
