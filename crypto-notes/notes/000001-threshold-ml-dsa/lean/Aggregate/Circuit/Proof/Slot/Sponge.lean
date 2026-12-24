import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Statement.SlotMeaning

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Ring

namespace Aggregate.Circuit.Rounds.Circ.Slot

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8

theorem chunks8_length : ∀ bs : List Octet, (chunks8 bs).length = (bs.length + 7) / 8
  | [] => by simp [chunks8]
  | b :: rest => by
      rw [chunks8, List.length_cons, chunks8_length, List.length_drop, List.length_cons]
      omega
termination_by bs => bs.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

theorem chunks8_getD (bs : List Octet) (k : ℕ) (hk : k < (chunks8 bs).length) :
    (chunks8 bs).getD k 0 = Shake.laneOf bs k := by
  induction k generalizing bs with
  | zero =>
    match bs, hk with
    | [], hk => simp [chunks8] at hk
    | b :: rest, _ =>
      rw [chunks8, List.getD_cons_zero]
      refine Shake.laneOf_ext fun i hi => ?_
      rw [Shake.leWord_getLsbD _ (by simp) _ hi, Shake.laneOf_getLsbD _ _ _ hi, Nat.mul_zero, Nat.zero_add,
        List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD]
  | succ k ih =>
    match bs, hk with
    | [], hk => simp [chunks8] at hk
    | b :: rest, hk =>
      have hk' : k < (chunks8 ((b :: rest).drop 8)).length := by
        rw [chunks8, List.length_cons] at hk; omega
      rw [chunks8, List.getD_cons_succ, ih _ hk']
      refine Shake.laneOf_ext fun i hi => ?_
      rw [Shake.laneOf_getLsbD _ _ _ hi, Shake.laneOf_getLsbD _ _ _ hi, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_drop, show 8 + (8 * k + i / 8) = 8 * (k + 1) + i / 8 by omega]

def nPad (len : ℕ) : ℕ := (64 + len + 1 + 135) / 136 * 136 - 64

theorem msgPad_length (m : List Octet) : (msgPad m).length = nPad m.length := by simp [msgPad, nPad]

theorem msgPad_getD (x m : List Octet) (hx : x.length = 64) (p : ℕ) :
    (msgPad m).getD p 0 = (Shake.padBytes (x ++ m)).getD (64 + p) 0 := by
  have hl : (x ++ m).length = 64 + m.length := by simp [hx]
  have hn : 136 * Shake.nBlocks (x ++ m) = nPad m.length + 64 := by
    unfold Shake.nBlocks nPad; rw [hl]; omega
  by_cases hp : p < nPad m.length
  · rw [List.getD_eq_getElem _ _ (by rw [msgPad_length]; exact hp),
      List.getD_eq_getElem _ _ (by rw [Shake.padBytes_length]; omega)]
    simp only [msgPad, Shake.padBytes, List.getElem_map, List.getElem_range, Shake.padByte]
    congr 1
    rw [hl, hn]
    have e1 : (64 + p < 64 + m.length) ↔ p < m.length := by omega
    have e2 : (64 + p = 64 + m.length) ↔ p = m.length := by omega
    have e3 : (64 + p + 1 = nPad m.length + 64) ↔ p + 1 = nPad m.length := by omega
    by_cases h1 : p < m.length
    · rw [if_pos h1, if_pos (e1.2 h1), List.getD_append_right _ _ _ _ (by omega)]
      simp only [hx, Nat.add_sub_cancel_left]
      unfold nPad at e3 ⊢
      split_ifs <;> omega
    · rw [if_neg h1, if_neg (fun h => h1 (e1.1 h))]
      unfold nPad at e2 e3 ⊢
      split_ifs <;> omega
  · rw [List.getD_eq_default _ _ (by rw [msgPad_length]; omega),
      List.getD_eq_default _ _ (by rw [Shake.padBytes_length]; omega)]

theorem laneOf_msgPad (x m : List Octet) (hx : x.length = 64) (k : ℕ) :
    Shake.laneOf (msgPad m) k = Shake.laneOf (Shake.padBytes (x ++ m)) (8 + k) := by
  refine Shake.laneOf_ext fun i hi => ?_
  rw [Shake.laneOf_getLsbD _ _ _ hi, Shake.laneOf_getLsbD _ _ _ hi, msgPad_getD x m hx]
  congr 3
  omega

theorem nPad_one (len : ℕ) (h : len ≤ 71) : nPad len = 72 := by unfold nPad; omega
theorem nPad_two (len : ℕ) (h1 : 72 ≤ len) (h2 : len ≤ 207) : nPad len = 208 := by unfold nPad; omega

theorem sw_lt (m : List Octet) (k : ℕ) (hk : k < 26) :
    sw m k = if k < (chunks8 (msgPad m)).length then (chunks8 (msgPad m)).getD k 0 else 0 := by
  unfold sw selWords
  simp only
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk,
    ← List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl

theorem sw_pad (x m : List Octet) (hx : x.length = 64) (hm : m.length ≤ 207) (k : ℕ) (hk : 8 + k < 17 * Shake.nBlocks (x ++ m))
    (hk26 : k < 26) : sw m k = Shake.laneOf (Shake.padBytes (x ++ m)) (8 + k) := by
  have hl : (x ++ m).length = 64 + m.length := by simp [hx]
  have hlen : (chunks8 (msgPad m)).length = nPad m.length / 8 := by
    rw [chunks8_length, msgPad_length]
    rcases Nat.lt_or_ge m.length 72 with h | h
    · rw [nPad_one _ (by omega)]
    · rw [nPad_two _ h hm]
  have hkn : k < nPad m.length / 8 := by
    unfold Shake.nBlocks at hk; rw [hl] at hk; unfold nPad; omega
  rw [sw_lt m k hk26, if_pos (by rw [hlen]; exact hkn), chunks8_getD _ _ (by rw [hlen]; exact hkn), laneOf_msgPad x m hx]

theorem sw_hi (m : List Octet) (hm : m.length ≤ 71) (k : ℕ) (h9 : 9 ≤ k) (hk : k < 26) : sw m k = 0 := by
  rw [sw_lt m k hk, if_neg]
  rw [chunks8_length, msgPad_length, nPad_one _ hm]; omega

theorem laneOf_pad_tr (x m : List Octet) (hx : x.length = 64) (l : ℕ) (hl : l < 8) :
    Shake.laneOf (Shake.padBytes (x ++ m)) l = Shake.laneOf x l := by
  have hl' : (x ++ m).length = 64 + m.length := by simp [hx]
  rw [Shake.laneOf_padBytes, hl', if_neg (by omega), if_neg (by unfold Shake.nBlocks; omega),
    Shake.laneOf_append _ _ (show x.length = 8 * 8 by omega), if_pos hl]
  simp

theorem trB_length (z : ℕ → W) : (trB z).length = 64 := by rw [trB, wbytes_length]

theorem u0_lane (m : List Octet) (hm : m.length ≤ 207) (z : ℕ → W) (l : ℕ) (hl : l < 17) :
    ((((List.range 8).map (fun i => wd (trW i)) ++ (List.range 9).map (fun i => kc (sw m i)))).getD l (kc 0)).eval z =
      Shake.laneOf (Shake.padBytes (trB z ++ m)) l := by
  by_cases h8 : l < 8
  · rw [List.getD_append _ _ _ _ (by simpa using h8), List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range h8, Option.map_some, Option.getD_some, eval_wd, laneOf_pad_tr _ _ (trB_length z) l h8,
      trB, wbytes, Shake.laneOf_lanesBytes _ h8]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_map]
    simp only [List.length_map, List.length_range]
    rw [List.getElem?_range (by omega), Option.map_some, Option.getD_some, eval_kc,
      sw_pad (trB z) m (trB_length z) hm (l - 8) (by unfold Shake.nBlocks; simp [trB_length]; omega) (by omega)]
    congr 1; omega

theorem absorbLanes_one (b : Fin 17 → W) : Shake.absorbLanes [b] = Shake.absorbBlock Shake.zeroSt b := by
  simp only [Shake.absorbLanes, List.foldl_cons, List.foldl_nil]
theorem absorbLanes_two (b c : Fin 17 → W) :
    Shake.absorbLanes [b, c] = Shake.absorbBlock (Shake.absorbBlock Shake.zeroSt b) c := by
  simp only [Shake.absorbLanes, List.foldl_cons, List.foldl_nil]

theorem state_tMu (m : List Octet) (hm : m.length ≤ 207) (z : ℕ → W) (hu0 : ∀ u ∈ u0 m, u.Ok tl z) :
    state tl z tMu = Shake.absorbBlock Shake.zeroSt (fun l => Shake.laneOf (Shake.padBytes (trB z ++ m)) l.val) := by
  unfold u0 at hu0
  have := sponge_prefix tl 0 _ z hu0 0 (by simp)
  rw [show 24 * (0 + 0) + 23 = tMu from rfl] at this
  rw [this, blocksOf, show List.range (0 + 1) = [0] from rfl, List.map_singleton, absorbLanes_one]
  congr 1
  funext l
  rw [show 17 * 0 + l.val = l.val by omega, u0_lane m hm z l.val l.isLt]

theorem padLanes_one (y : List Octet) (h : y.length < 136) :
    Shake.padLanes y = [fun l => Shake.laneOf (Shake.padBytes y) l.val] := by
  unfold Shake.padLanes
  rw [show Shake.nBlocks y = 1 by unfold Shake.nBlocks; omega]
  simp

theorem padLanes_two (y : List Octet) (h1 : 136 ≤ y.length) (h2 : y.length < 272) :
    Shake.padLanes y = [fun l => Shake.laneOf (Shake.padBytes y) l.val,
      fun l => Shake.laneOf (Shake.padBytes y) (17 + l.val)] := by
  unfold Shake.padLanes
  rw [show Shake.nBlocks y = 2 by unfold Shake.nBlocks; omega]
  simp [List.range_succ]

end Aggregate.Circuit.Rounds.Circ.Slot
