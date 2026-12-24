import Sponge.Keccak
/-! Keccak-f is a permutation. -/
namespace MlDsa.Sponge
open Keccak (State lane lanes rotl)
variable {A B : State}
theorem lane_lanes (g : Nat → Nat → Nat) (x y : Nat) : lane (lanes g) x y = g (x % 5) (y % 5) := by
  rw [lane, lanes, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos (by omega)]
  show g _ _ = _
  congr 1 <;> dsimp only <;> omega
theorem lane_mod (A : State) {x y x' y' : Nat} (h : x % 5 = x' % 5) (h' : y % 5 = y' % 5) : lane A x y = lane A x' y' := by rw [lane, lane, h, h']
theorem bits_ext (hA : Lanes A) (hB : Lanes B) (h : ∀ x < 5, ∀ y < 5, ∀ z < 64, (lane A x y).testBit z = (lane B x y).testBit z) : A = B := by
  refine Array.ext (hA.1.trans hB.1.symm) fun j h1 h2 => Nat.eq_of_testBit_eq fun z => ?_
  have e : ∀ C : State, (k : j < C.size) → C[j] = lane C (j % 5) (j / 5) := fun C k => by
    have := hA.1
    rw [lane, show j % 5 % 5 + 5 * (j / 5 % 5) = j by omega]; simp [k]
  rw [e A, e B]
  by_cases hz : z < 64
  · exact h _ (by omega) _ (by have := hA.1; omega) z hz
  · have p : 2 ^ 64 ≤ 2 ^ z := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hA.lane ..) p), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hB.lane ..) p)]
theorem of_lanes {f g : Nat → Nat → Nat} (h : lanes f = lanes g) {x y : Nat} (hx : x < 5) (hy : y < 5) (z : Nat) :
    (f x y).testBit z = (g x y).testBit z := by
  have := congrArg (lane · x y) h
  simp only [lane_lanes, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  rw [this]
theorem rotl_bit {v n z : Nat} (hv : v < 2 ^ 64) (hn : n < 64) (hz : z < 64) : (rotl v n).testBit z = v.testBit ((z + 64 - n) % 64) := by
  simp only [rotl, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hz, decide_true, Bool.true_and]
  by_cases h : n ≤ z
  · rw [Nat.testBit_lt_two_pow (i := 64 - n + z) (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))),
      show (z + 64 - n) % 64 = z - n by omega]
    simp [h]
  · rw [show (z + 64 - n) % 64 = 64 - n + z by omega]; simp [h]
/-- A plane of bits that is the sum of its two neighbours under θ is zero. -/
theorem plane {P : Nat → Nat → Bool} (h5 : ∀ x z, P (x + 5) z = P x z) (h64 : ∀ x z, P x (z + 64) = P x z)
    (h : ∀ x z, P x z = (P (x + 4) z ^^ P (x + 1) (z + 63))) (x z : Nat) : P x z = false := by
  have d : ∀ k x z, P x z = (P (x + 4 * 2 ^ k) z ^^ P (x + 2 ^ k) (z + 63 * 2 ^ k)) := fun k => by
    induction k with
    | zero => exact h
    | succ k ih =>
      intro x z
      rw [ih x z, ih (x + 4 * 2 ^ k) z, ih (x + 2 ^ k), show x + 4 * 2 ^ k + 2 ^ k = x + 2 ^ k + 4 * 2 ^ k by omega,
        show x + 4 * 2 ^ (k + 1) = x + 4 * 2 ^ k + 4 * 2 ^ k by omega, show x + 2 ^ (k + 1) = x + 2 ^ k + 2 ^ k by omega,
        show z + 63 * 2 ^ (k + 1) = z + 63 * 2 ^ k + 63 * 2 ^ k by omega]
      generalize P _ _ = a, P (x + 2 ^ k + 4 * 2 ^ k) _ = b, P (x + 2 ^ k + 2 ^ k) _ = c
      cases a <;> cases b <;> cases c <;> rfl
  have m5 : ∀ n x, P (x + 5 * n) z = P x z := fun n x => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, h5, ih]
  have m64 : ∀ n x, P x (z + 64 * n) = P x z := fun n x => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, h64, ih]
  have e : ∀ x, P x z = (P (x + 1) z ^^ P (x + 4) z) := fun x => by
    rw [d 6 x z, show z + 63 * 2 ^ 6 = z + 64 * 63 from rfl, m64, show x + 4 * 2 ^ 6 = x + 1 + 5 * 51 by omega, m5,
      show x + 2 ^ 6 = x + 4 + 5 * 12 by omega, m5]
  have e0 := e x; have e1 := e (x + 1); have e2 := e (x + 2); have e3 := e (x + 3); have e4 := e (x + 4)
  simp only [Nat.add_assoc, Nat.reduceAdd] at e1 e2 e3 e4
  rw [h5] at e1 e4
  rw [show x + 6 = x + 1 + 5 from rfl, h5] at e2
  rw [show x + 7 = x + 2 + 5 from rfl, h5] at e3
  rw [show x + 8 = x + 3 + 5 from rfl, h5] at e4
  revert e0 e1 e2 e3 e4
  generalize P x z = a, P (x + 1) z = b, P (x + 2) z = c, P (x + 3) z = d, P (x + 4) z = e
  revert a b c d e; decide
def column (A : State) (x : Nat) : Nat := lane A x 0 ^^^ lane A x 1 ^^^ lane A x 2 ^^^ lane A x 3 ^^^ lane A x 4
theorem Lanes.column (h : Lanes A) (x : Nat) : column A x < 2 ^ 64 :=
  have x := @Nat.xor_lt_two_pow
  x (x (x (x (h.lane ..) (h.lane ..)) (h.lane ..)) (h.lane ..)) (h.lane ..)
theorem column_mod (A : State) {x x' : Nat} (h : x % 5 = x' % 5) : column A x = column A x' := by
  simp only [column, fun y => lane_mod A h (rfl : y % 5 = y % 5)]
attribute [local irreducible] lane lanes rotl in
theorem theta_bit (h : Lanes A) (x y z : Nat) : (lane (Keccak.theta A) x y).testBit (z % 64) =
    ((lane A x y).testBit (z % 64) ^^ ((column A (x + 4)).testBit (z % 64) ^^ (column A (x + 1)).testBit ((z + 63) % 64))) := by
  have e : lane (Keccak.theta A) x y = lane A (x % 5) (y % 5) ^^^ (column A (x % 5 + 4) ^^^ rotl (column A (x % 5 + 1)) 1) := by
    rw [Keccak.theta, lane_lanes, column, column]
  rw [e, Nat.testBit_xor, Nat.testBit_xor, rotl_bit (h.column _) (by decide) (Nat.mod_lt _ (by decide)), lane_mod A (Nat.mod_mod x 5) (Nat.mod_mod y 5),
    column_mod A (show (x % 5 + 4) % 5 = (x + 4) % 5 by omega), column_mod A (show (x % 5 + 1) % 5 = (x + 1) % 5 by omega),
    show (z % 64 + 64 - 1) % 64 = (z + 63) % 64 by omega]
attribute [local irreducible] lane Keccak.theta rotl in
theorem theta_inj (hA : Lanes A) (hB : Lanes B) (h : Keccak.theta A = Keccak.theta B) : A = B := by
  let P x z := (column A x).testBit (z % 64) ^^ (column B x).testBit (z % 64)
  have k : ∀ x, ∀ y < 5, ∀ z, ((lane A x y).testBit (z % 64) ^^ (lane B x y).testBit (z % 64)) = (P (x + 4) z ^^ P (x + 1) (z + 63)) := fun x y hy z => by
    have := theta_bit hA x y z
    rw [h, theta_bit hB] at this
    revert this
    simp only [P]
    generalize Nat.testBit (lane A _ _) _ = a, Nat.testBit (lane B _ _) _ = b, Nat.testBit (column A (x + 4)) _ = c,
      Nat.testBit (column B (x + 4)) _ = d, Nat.testBit (column A (x + 1)) _ = e, Nat.testBit (column B (x + 1)) _ = f
    revert a b c d e f; decide
  have z := plane (P := P) (fun x z => by simp only [P, fun C => column_mod C (Nat.add_mod_right x 5)]) (fun x z => by simp only [P, Nat.add_mod_right])
    fun x z => by
      have k0 := k x 0 (by decide) z; have k1 := k x 1 (by decide) z; have k2 := k x 2 (by decide) z
      have k3 := k x 3 (by decide) z; have k4 := k x 4 (by decide) z
      generalize (P (x + 4) z ^^ P (x + 1) (z + 63)) = e at *
      simp only [P, column, Nat.testBit_xor]
      revert k0 k1 k2 k3 k4
      generalize (lane A x 0).testBit _ = a0, (lane A x 1).testBit _ = a1, (lane A x 2).testBit _ = a2, (lane A x 3).testBit _ = a3,
        (lane A x 4).testBit _ = a4, (lane B x 0).testBit _ = b0, (lane B x 1).testBit _ = b1, (lane B x 2).testBit _ = b2,
        (lane B x 3).testBit _ = b3, (lane B x 4).testBit _ = b4
      revert a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 e; decide +kernel
  refine bits_ext hA hB fun x _ y hy w hw => ?_
  have := k x y hy w
  rw [z, z, Nat.mod_eq_of_lt hw] at this
  simpa using this
theorem rho_inj (hA : Lanes A) (hB : Lanes B) (h : Keccak.rho A = Keccak.rho B) : A = B := bits_ext hA hB fun x hx y hy z hz => by
  have n : lane Keccak.offsets x y < 64 := (show ∀ x < 5, ∀ y < 5, lane Keccak.offsets x y < 64 by decide +kernel) x hx y hy
  have := of_lanes h hx hy ((z + lane Keccak.offsets x y) % 64)
  rwa [rotl_bit (hA.lane ..) n (Nat.mod_lt _ (by decide)), rotl_bit (hB.lane ..) n (Nat.mod_lt _ (by decide)),
    show ((z + lane Keccak.offsets x y) % 64 + 64 - lane Keccak.offsets x y) % 64 = z by omega] at this
theorem pi_inj (hA : Lanes A) (hB : Lanes B) (h : Keccak.pi A = Keccak.pi B) : A = B := bits_ext hA hB fun x hx y hy z _ => by
  have := of_lanes h hy (Nat.mod_lt (2 * x + 3 * y) (by decide)) z
  rwa [lane_mod A (x' := x) (by omega) rfl, lane_mod B (x' := x) (by omega) rfl] at this
theorem chi_inj (hA : Lanes A) (hB : Lanes B) (h : Keccak.chi A = Keccak.chi B) : A = B := bits_ext hA hB fun x hx y hy z hz => by
  have k := fun x (hx : x < 5) => of_lanes h hx hy z
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hz, decide_true] at k
  have k0 := k 0 (by decide); have k1 := k 1 (by decide); have k2 := k 2 (by decide); have k3 := k 3 (by decide); have k4 := k 4 (by decide)
  simp only [Nat.reduceAdd, fun C => lane_mod C (show 5 % 5 = 0 % 5 from rfl) (rfl : y % 5 = y % 5),
    fun C => lane_mod C (show 6 % 5 = 1 % 5 from rfl) (rfl : y % 5 = y % 5)] at k0 k1 k2 k3 k4
  suffices a : ∀ x ∈ [0, 1, 2, 3, 4], (lane A x y).testBit z = (lane B x y).testBit z from a x (by simp; omega)
  simp only [List.forall_mem_cons]
  revert k0 k1 k2 k3 k4
  generalize (lane A 0 y).testBit z = a0, (lane A 1 y).testBit z = a1, (lane A 2 y).testBit z = a2, (lane A 3 y).testBit z = a3,
    (lane A 4 y).testBit z = a4, (lane B 0 y).testBit z = b0, (lane B 1 y).testBit z = b1, (lane B 2 y).testBit z = b2,
    (lane B 3 y).testBit z = b3, (lane B 4 y).testBit z = b4
  simp only [List.not_mem_nil, false_imp_iff, implies_true, and_true]
  revert a0 a1 a2 a3 a4 b0 b1 b2 b3 b4; decide +kernel
theorem iota_inj {i : Nat} (hA : Lanes A) (hB : Lanes B) (h : Keccak.iota i A = Keccak.iota i B) : A = B := bits_ext hA hB fun x hx y hy z _ => by
  have := of_lanes h hx hy z
  split at this
  · next e => rw [e.1, e.2]; simpa [Nat.testBit_xor] using this
  · exact this
theorem round_inj {i : Nat} (hA : Lanes A) (hB : Lanes B) (h : Keccak.round A i = Keccak.round B i) : A = B := by
  rw [Keccak.round, Keccak.round] at h
  exact theta_inj hA hB (rho_inj hA.theta hB.theta (pi_inj hA.theta.rho hB.theta.rho (chi_inj hA.theta.rho.pi hB.theta.rho.pi
    (iota_inj hA.theta.rho.pi.chi hB.theta.rho.pi.chi h))))
attribute [local irreducible] Keccak.round in
theorem rounds_inj (l : List Nat) (k : ∀ i ∈ l, i < 24) (hA : Lanes A) (hB : Lanes B) (h : l.foldl Keccak.round A = l.foldl Keccak.round B) : A = B := by
  induction l generalizing A B with
  | nil => exact h
  | cons i l ih =>
    have hi := k i List.mem_cons_self
    exact round_inj hA hB (ih (fun j hj => k j (List.mem_cons_of_mem _ hj)) (hA.round hi) (hB.round hi) h)
theorem keccakF_inj (x y : St) (h : keccakF x = keccakF y) : x = y := by
  have := congrArg lanesOf h
  rw [lanesOf_keccakF, lanesOf_keccakF] at this
  exact lanesOf_inj (rounds_inj _ (fun i hi => List.mem_range.1 hi) (lanes_lanesOf _) (lanes_lanesOf _) this)
end MlDsa.Sponge
