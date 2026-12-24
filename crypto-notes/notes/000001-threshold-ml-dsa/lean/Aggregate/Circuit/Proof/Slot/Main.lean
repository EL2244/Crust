import Aggregate.Circuit.Proof.Slot.Sib
import Aggregate.Circuit.Proof.Slot.Sound
import Aggregate.Circuit.Proof.Slot.Sponge
open Aggregate.Circuit.Rounds.Zerocheck

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Ring

namespace Aggregate.Circuit.Rounds.Circ.Slot

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8

theorem check_units (m : List Octet) (z : ℕ → W) (h : (slotCirc m).check z) :
    (∀ u ∈ u0 m, u.Ok tl z) ∧ (u1 m).Ok tl z ∧ (∀ u ∈ u2, u.Ok tl z) ∧ (∀ u ∈ u3, u.Ok tl z) := by
  have hu := h.1
  rw [slotCirc_units, slotCirc_tl] at hu
  exact ⟨fun u hu' => hu u (by simp [hu']), hu _ (by simp), fun u hu' => hu u (by simp [hu']),
    fun u hu' => hu u (by simp [hu'])⟩

theorem check_rows (m : List Octet) (z : ℕ → W) (h : (slotCirc m).check z) :
    z selW = (if 71 < m.length then ones else 0) ∧
    (∀ l < 25, z (tselW l) = z (st l tXof) ^^^ (z selW &&& (z (st l tXof) ^^^ z (st l tMu)))) ∧
    (∀ l < 8, z (xmuW l) = z (st l tMu) ^^^ (z selW &&& (z (st l tMu) ^^^ z (st l tU)))) ∧
    (z selW &&& (z (sL.dW 15) ^^^ (0x7f#64 <<< 56))) &&& (0x7f#64 <<< 56) = 0 ∧ GlueT z := by
  obtain ⟨h0, -⟩ := ands_split m z (check_ands m z h)
  have hs := row0_sel m z (fun x hx => h0 x (by simp [hx]))
  rw [sw26] at hs
  obtain ⟨a, b, c⟩ := sel_rows z (fun x hx => h0 x (by simp [hx]))
  exact ⟨hs, a, b, c, glueAnds_ok z (fun x hx => h0 x (by simp [hx]))⟩

theorem u1_inp (m : List Octet) (z : ℕ → W) : (u1 m).inp z = fun x y (s : Fin 64) =>
    (z (tselW (lane x y).val)).getLsbD s.val ^^
      (if (lane x y).val < 17 then (sw m (9 + (lane x y).val)).getLsbD s.val else false) := by
  funext x y s
  simp only [Call.inp, u1, eval_xor, eval_wd, eval_kc, BitVec.getLsbD_xor]
  split_ifs <;> simp

theorem u1_t0 (m : List Octet) : (u1 m).t0 + 23 = tU := rfl
theorem u1_rc (m : List Octet) : (u1 m).rc = RC := rfl

theorem trm_length (z : ℕ → W) (m : List Octet) : (trB z ++ m).length = 64 + m.length := by
  rw [List.length_append, trB_length]

theorem stBytes (z : ℕ → W) (t n : ℕ) (hn : n ≤ 17) :
    lanesBytes (Shake.stLanes (state tl z t)) n = wbytes z (fun l => st l t) n := by
  rw [wbytes]
  refine Shake.lanesBytes_congr fun l hl => ?_
  rw [stLanes_state _ _ _ _ (by omega)]
  rfl

theorem state_apply (z : ℕ → W) (t : ℕ) (x y : Fin 5) (s : Fin 64) :
    state tl z t x y s = (z (st (lane x y).val t)).getLsbD s.val := rfl

theorem slot_mu (m : List Octet) (hm : m.length ≤ 207) (z : ℕ → W) (h : (slotCirc m).check z) :
    muB z = Shake.shake256 (bytesToBits (trB z ++ m)) 64 := by
  obtain ⟨hu0, hu1, -, -⟩ := check_units m z h
  obtain ⟨hs, hsel, hmu, -, -⟩ := check_rows m z h
  have h23 := state_tMu m hm z hu0
  rw [Shake.shake256_lanes _ (show 64 ≤ 136 by norm_num)]
  rw [show (64 : ℕ) = 8 * 8 from rfl, Shake.lanesBytes_take _ (by norm_num)]
  by_cases hl : m.length ≤ 71
  · rw [if_neg (by omega)] at hs
    rw [padLanes_one _ (by rw [trm_length]; omega), absorbLanes_one, ← h23, stBytes z _ 8 (by norm_num), muB, wbytes,
      wbytes]
    refine Shake.lanesBytes_congr fun l hl8 => ?_
    rw [hmu l hl8, hs, pick0]
  · rw [if_pos (by omega)] at hs
    rw [padLanes_two _ (by rw [trm_length]; omega) (by rw [trm_length]; omega), absorbLanes_two, ← h23]
    have h47 := unit_out (u1 m) tl z (u1_rc m) hu1
    rw [u1_t0] at h47
    have hinp : (u1 m).inp z = fun x y s => state tl z tMu x y s ^^
        (if h : (lane x y).val < 17 then
          (Shake.laneOf (Shake.padBytes (trB z ++ m)) (17 + (lane x y).val)).getLsbD s.val else false) := by
      rw [u1_inp]
      funext x y s
      have hl25 : (lane x y).val < 25 := (lane x y).isLt
      rw [hsel _ hl25, hs, pick1, state_apply]
      by_cases h17 : (lane x y).val < 17
      · rw [if_pos h17, dif_pos h17, sw_pad (trB z) m (trB_length z) hm (9 + (lane x y).val)
          (by unfold Shake.nBlocks; rw [trm_length]; omega) (by omega),
          show 8 + (9 + (lane x y).val) = 17 + (lane x y).val by omega]
      · rw [if_neg h17, dif_neg h17]
    rw [hinp] at h47
    have hab : Shake.absorbBlock (state tl z tMu) (fun l => Shake.laneOf (Shake.padBytes (trB z ++ m)) (17 + l.val)) =
        state tl z tU := by
      rw [h47, Shake.absorbBlock]
      refine congrArg keccakF ?_
      funext x y s
      rfl
    rw [hab, stBytes z _ 8 (by norm_num), muB, wbytes, wbytes]
    refine Shake.lanesBytes_congr fun l hl8 => ?_
    rw [hmu l hl8, hs, pick1]

theorem xofLanes8_sL (z : ℕ → W) (i : ℕ) (hi : i < 33) :
    xofLanes8 sL z i = if i < 17 then z (st i tXof) else z (st (i - 17) tU) := by
  simp only [xofLanes8, hi, if_true, SibLayout8.xofW, dif_pos hi, sL]
  split_ifs <;> rfl

theorem slot_sib_one (m : List Octet) (hm : m.length ≤ 71) (z : ℕ → W) (h : (slotCirc m).check z) :
    ∃ c, sibCap Shake.shake256 264 (ctB z) = some c ∧ outPairs sL.proj z = pairsOf c := by
  obtain ⟨-, hu1, -, hu3⟩ := check_units m z h
  obtain ⟨hs, hsel, -, -, -⟩ := check_rows m z h
  rw [if_neg (by omega)] at hs
  obtain ⟨c, hc, hp⟩ := slot_sib m z h
  refine ⟨c, ?_, hp⟩
  have hA := slot_absorb z hu3
  have h47 := unit_out (u1 m) tl z (u1_rc m) hu1
  rw [u1_t0] at h47
  have hinp : (u1 m).inp z = state tl z tXof := by
    rw [u1_inp]
    funext x y s
    have hl25 : (lane x y).val < 25 := (lane x y).isLt
    rw [hsel _ hl25, hs, pick0, state_apply]
    split_ifs with h17
    · rw [sw_hi m hm _ (by omega) (by omega)]; simp
    · simp
  rw [hinp] at h47
  rw [sibCap, shake256_264, ← hA, ← h47, ← hc]
  refine congrArg Ball.sampleInBall ?_
  rw [show (33 : ℕ) = 17 + 16 from rfl, lanesBytes_add]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine Shake.lanesBytes_congr fun l hl => ?_
    rw [stLanes_state _ _ _ _ (by omega), xofLanes8_sL z l (by omega), if_pos hl]
    rfl
  · refine Shake.lanesBytes_congr fun l hl => ?_
    rw [stLanes_state _ _ _ _ (by omega), xofLanes8_sL z (17 + l) (by omega), if_neg (by omega),
      Nat.add_sub_cancel_left]
    rfl

end Aggregate.Circuit.Rounds.Circ.Slot
