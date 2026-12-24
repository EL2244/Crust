import Forms.Keccak
import Sylvanite.Spec.Lemmas.Math.Fips202.Lists
import Sylvanite.Spec.Lemmas.Eqns.Spec.Fips202.Lanes
/-! # `keccakF` is KECCAK-p[1600, 24] of note 000014; bytes, blocks and the lengths of the sponge -/
namespace Sylvanite.Fips202
open Standards.Fips202 (KECCAK_p Rnd)
open Agree.Keccak (Cube arr arr_congr string getElem_string)

theorem lane_ofLanes (f : Nat → Nat → BitVec 64) (x y : Nat) :
    lane (ofLanes f) x y = f (x % 5) (y % 5) := by
  unfold lane ofLanes
  rw [getD_map_range, if_pos (by omega)]
  congr 1 <;> omega

theorem lane_mod (s : List (BitVec 64)) (x y : Nat) : lane s (x % 5) y = lane s x y := by
  unfold lane; rw [Nat.mod_mod]

/-! ## The step mappings -/

theorem getLsbD_rotateLeft_lt (w : BitVec 64) (k z : Nat) (hz : z < 64) :
    (w.rotateLeft k).getLsbD z = w.getLsbD (((z : Int) - k) % 64).toNat := by
  rw [BitVec.getLsbD_rotateLeft]
  by_cases h : z < k % 64
  · rw [if_pos h]; congr 1; omega
  · rw [if_neg h]
    simp only [hz, decide_true, Bool.true_and]
    congr 1; omega

/-- The bits of the lanes. -/
def cube (s : List (BitVec 64)) : Cube := fun x y z => (lane s x y).getLsbD z

theorem arr_ofLanes {g : Nat → Nat → BitVec 64} {A : Cube}
    (h : ∀ x < 5, ∀ y < 5, ∀ z < 64, (g x y).getLsbD z = A x y z) : arr (cube (ofLanes g)) = arr A :=
  arr_congr fun x hx y hy z hz => by rw [cube, lane_ofLanes, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, h x hx y hy z hz]

theorem arr_theta (s) : arr (cube (theta s)) = arr (Agree.Keccak.theta (cube s)) := by
  unfold theta
  refine arr_ofLanes fun x hx y _ z hz => ?_
  simp only [getD_map_range, hx, ite_true, Nat.mod_lt _ (by omega : 0 < 5), BitVec.getLsbD_xor,
    Agree.Keccak.getLsbD_rotateLeft _ (by omega : 1 < 64) hz, Agree.Keccak.theta, Agree.Keccak.parity, cube]

theorem arr_rho (s) : arr (cube (rho s)) = arr (Agree.Keccak.rho (cube s)) := arr_ofLanes fun _ _ _ _ _ hz =>
  Agree.Keccak.getLsbD_rotateLeft _ (Agree.Keccak.offsets_lt _ (by omega)) hz

theorem arr_pi (s) : arr (cube (pi s)) = arr (Agree.Keccak.pi (cube s)) := arr_ofLanes fun x _ y _ z _ => by
  rw [Agree.Keccak.pi, cube, lane_mod]

theorem arr_chi (s) : arr (cube (chi s)) = arr (Agree.Keccak.chi (cube s)) := arr_ofLanes fun x _ y _ z hz => by
  simp only [Agree.Keccak.chi, cube, lane_mod, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hz,
    decide_true, Bool.true_and]

theorem arr_iota (c : Nat) {s} (h : s ≠ []) :
    arr (cube (iota (.ofNat 64 c) s)) = arr (Agree.Keccak.iota c (cube s)) := arr_congr fun x hx y hy z hz => by
  obtain ⟨a, r, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [iota]; unfold Agree.Keccak.iota cube lane
  split
  · next h => simp [h.1, h.2, BitVec.getLsbD_ofNat, hz, -BitVec.getLsbD_eq_getElem]
  · obtain ⟨k, hk⟩ : ∃ k, x % 5 + 5 * (y % 5) = k + 1 := ⟨x % 5 + 5 * (y % 5) - 1, by omega⟩
    rw [hk, List.getD_cons_succ, List.getD_cons_succ]

open Agree.Keccak (constants theta_eq rho_eq pi_eq chi_eq iota_eq) in
theorem round_eq {s : List (BitVec 64)} {i : Nat} (hi : i < 24) :
    (round s (.ofNat 64 (constants.getD i 0))).length = 25 ∧
      arr (cube (round s (.ofNat 64 (constants.getD i 0)))) = Rnd (arr (cube s)) i :=
  ⟨rfl, by rw [round, arr_iota _ (by simp [chi, ofLanes]), iota_eq _ hi, arr_chi, chi_eq, arr_pi, pi_eq, arr_rho, rho_eq,
    arr_theta, theta_eq, Rnd]⟩

theorem getElem_cube (s : List (BitVec 64)) (i : Nat) (h : i < 1600) :
    (string (cube s))[i] = (s.getD (i / 64) 0#64).getLsbD (i % 64) := by
  rw [getElem_string, cube, lane]; congr 2; omega

/-- KECCAK-f on the bits of 25 lanes is `keccakF` on the lanes. -/
theorem keccakF_eq {s : List (BitVec 64)} (h : s.length = 25) :
    (keccakF s).length = 25 ∧ string (cube (keccakF s)) = KECCAK_p 1600 24 (string (cube s)) := by
  rw [keccakF, show roundConstants = Agree.Keccak.constants.map (.ofNat 64) by decide, Agree.Keccak.foldl_constants]
  exact Agree.Keccak.rounds_eq cube (·.length = 25) _ (fun _ _ _ => round_eq) (Nat.le_refl _) s h

theorem keccakF_length {s : List (BitVec 64)} (h : s.length = 25) : (keccakF s).length = 25 := (keccakF_eq h).1

/-! ## Bytes -/

theorem length_bytesOfLane (w : BitVec 64) : (bytesOfLane w).length = 8 := by simp [bytesOfLane]

theorem length_bytesOfState (s : List (BitVec 64)) : (bytesOfState s).length = 8 * s.length :=
  length_flatMap_const _ 8 length_bytesOfLane s

/-! ## Blocks -/

theorem getLsbD_laneOfBytes (l : List (BitVec 8)) (z : Nat) (hz : z < 64) (hl : l.length ≤ 8) :
    (laneOfBytes l).getLsbD z = (l.getD (z / 8) 0#8).getLsbD (z % 8) := by
  induction l generalizing z with
  | nil => simp [laneOfBytes]
  | cons b r ih =>
    rw [laneOfBytes, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    simp only [hz, decide_true, Bool.true_and]
    by_cases h : z < 8
    · have h0 : z / 8 = 0 := by omega
      have h1 : z % 8 = z := by omega
      rw [h0, h1]; simp [h]
    · have e : z / 8 = (z - 8) / 8 + 1 := by omega
      have e2 : z % 8 = (z - 8) % 8 := by omega
      rw [ih _ (by omega) (by simp only [List.length_cons] at hl; omega), e, e2, List.getD_cons_succ,
        BitVec.getLsbD_of_ge b z (by omega)]
      simp [h]

theorem length_xorBlock (s : List (BitVec 64)) (b : List (BitVec 8)) : (xorBlock s b).length = s.length := by
  induction s generalizing b with
  | nil => rfl
  | cons w r ih => simp [xorBlock, ih]

theorem getD_xorBlock (s : List (BitVec 64)) (b : List (BitVec 8)) (k : Nat) (hk : k < s.length) :
    (xorBlock s b).getD k 0#64 = s.getD k 0#64 ^^^ laneOfBytes ((b.drop (8 * k)).take 8) := by
  induction s generalizing b k with
  | nil => exact absurd hk (by simp)
  | cons w r ih =>
    cases k with
    | zero => simp [xorBlock]
    | succ k =>
      rw [xorBlock, List.getD_cons_succ, List.getD_cons_succ, ih _ _ (by simpa using hk), List.drop_drop,
        Nat.mul_succ, Nat.add_comm (8 * k) 8]

theorem length_blocks {rate n : Nat} {p : List (BitVec 8)} (h : n * rate ≤ p.length) :
    ∀ b ∈ blocks rate n p, b.length = rate := by
  induction n generalizing p with
  | zero => intro b hb; exact absurd hb (by simp [blocks])
  | succ n ih =>
    rw [Nat.succ_mul] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [List.length_take]; omega
    · exact ih (by rw [List.length_drop]; omega) b hb

theorem length_absorb {rate : Nat} (_ : rate ≤ 200) (p : List (BitVec 8)) (s : List (BitVec 64)) (hs : s.length = 25) :
    (absorb rate s p).length = 25 := by
  unfold absorb
  generalize blocks .. = bs
  induction bs generalizing s with
  | nil => exact hs
  | cons b r ih => exact ih _ (keccakF_length (by rw [length_xorBlock, hs]))

/-! ## Squeezing and padding -/

theorem length_squeeze {rate : Nat} (hr : rate ≤ 200) (n : Nat) (s : List (BitVec 64)) (hs : s.length = 25) :
    (squeeze rate n s).length = rate * n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have e : rate * (n + 1) = rate * n + rate := Nat.mul_succ ..
    rw [squeeze, List.length_append, ih _ (keccakF_length hs), List.length_take, length_bytesOfState, hs, e]
    omega

theorem length_pad (rate : Nat) (hr : 0 < rate) (suffix : BitVec 8) (m : List (BitVec 8)) :
    (pad rate suffix m).length = rate * (m.length / rate + 1) := by
  have hq : m.length % rate < rate := Nat.mod_lt _ hr
  have hdm := Nat.div_add_mod m.length rate
  unfold pad
  simp only []
  rw [Nat.mul_succ]
  split
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]; omega

/-! ## The sponge -/

theorem length_absorbed {rate : Nat} (hr : rate ≤ 200) (suffix : BitVec 8) (m : List (BitVec 8)) :
    (absorbed rate suffix m).length = 25 :=
  length_absorb hr _ _ rfl

/-! ## Lengths -/

theorem length_sponge {rate : Nat} (hr0 : 0 < rate) (hr : rate ≤ 200) (suffix : BitVec 8) (m : List (BitVec 8)) (n : Nat) :
    (sponge rate suffix m n).length = n := by
  unfold sponge
  rw [List.length_take, length_squeeze hr _ _ (length_absorbed hr suffix m)]
  have h3 := Nat.div_add_mod (n + rate - 1) rate
  have h4 := Nat.mod_lt (n + rate - 1) hr0
  omega

end Sylvanite.Fips202
