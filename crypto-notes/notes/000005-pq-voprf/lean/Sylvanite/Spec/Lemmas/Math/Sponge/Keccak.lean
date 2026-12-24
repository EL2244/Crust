import Sylvanite.Spec.Sponge.Shake
import Sylvanite.Spec.Lemmas.Math.Fips202.Agree
/-! Keccak-f[1600] is a permutation: each step mapping is injective on states of 25 lanes. -/
namespace Sylvanite.Fips202

theorem length_ofLanes (f) : (ofLanes f).length = 25 := by simp [ofLanes]

theorem lanes_ext {a b : List (BitVec 64)} (ha : a.length = 25) (hb : b.length = 25)
    (h : ∀ x < 5, ∀ y < 5, lane a x y = lane b x y) : a = b := by
  refine ext_getD 0#64 (ha.trans hb.symm) fun i hi => ?_
  have := h (i % 5) (by omega) (i / 5) (by omega)
  unfold lane at this
  rwa [show i % 5 % 5 + 5 * (i / 5 % 5) = i by omega] at this

theorem lane_congr (a : List (BitVec 64)) {x y x' y' : ℕ} (hx : x % 5 = x' % 5)
    (hy : y % 5 = y' % 5) : lane a x y = lane a x' y' := by
  unfold lane; rw [hx, hy]

theorem ofLanes_inj {f g : ℕ → ℕ → BitVec 64} (e : ofLanes f = ofLanes g) (x y : ℕ) :
    f (x % 5) (y % 5) = g (x % 5) (y % 5) := by
  rw [← lane_ofLanes f, e, lane_ofLanes]

theorem lane_bits {u v : BitVec 64} (h : ∀ z < 64, u.getLsbD z = v.getLsbD z) : u = v :=
  BitVec.eq_of_getLsbD_eq h

theorem rotl_inj {u v : BitVec 64} {k : ℕ} (e : u.rotateLeft k = v.rotateLeft k) : u = v := by
  refine lane_bits fun z hz => ?_
  have := congrArg (·.getLsbD ((z + k) % 64)) e
  simp only [getLsbD_rotateLeft_lt _ _ _ (Nat.mod_lt _ (by decide : 0 < 64))] at this
  convert this using 2 <;> omega

theorem iota_inj {rc a b} (e : iota rc a = iota rc b) : a = b := by
  cases a <;> cases b <;> simp_all [iota]

theorem length_iota (rc a) : (iota rc a).length = a.length := by cases a <;> rfl

theorem chi_bits : ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool,
    (a0 ^^ (!a1 && a2)) = (b0 ^^ (!b1 && b2)) → (a1 ^^ (!a2 && a3)) = (b1 ^^ (!b2 && b3)) →
    (a2 ^^ (!a3 && a4)) = (b2 ^^ (!b3 && b4)) → (a3 ^^ (!a4 && a0)) = (b3 ^^ (!b4 && b0)) →
    (a4 ^^ (!a0 && a1)) = (b4 ^^ (!b0 && b1)) →
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 := by decide

theorem chi_inj {a b} (ha : a.length = 25) (hb : b.length = 25) (e : chi a = chi b) : a = b := by
  refine lanes_ext ha hb fun x hx y hy => lane_bits fun z hz => ?_
  have h : ∀ i j k, i < 5 → (i + 1) % 5 = j % 5 → (i + 2) % 5 = k % 5 →
      ((lane a i y).getLsbD z ^^ (!(lane a j y).getLsbD z && (lane a k y).getLsbD z)) =
      ((lane b i y).getLsbD z ^^ (!(lane b j y).getLsbD z && (lane b k y).getLsbD z)) := by
    intro i j k hi hj hk
    have := congrArg (·.getLsbD z) (ofLanes_inj e i y)
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hy, lane_congr a hj rfl, lane_congr a hk rfl,
      lane_congr b hj rfl, lane_congr b hk rfl] at this
    simpa [hz] using this
  obtain ⟨h0, h1, h2, h3, h4⟩ := chi_bits _ _ _ _ _ _ _ _ _ _ (h 0 1 2 (by decide) rfl rfl)
    (h 1 2 3 (by decide) rfl rfl) (h 2 3 4 (by decide) rfl rfl) (h 3 4 0 (by decide) rfl rfl)
    (h 4 0 1 (by decide) rfl rfl)
  interval_cases x <;> assumption

theorem pi_inj {a b} (ha : a.length = 25) (hb : b.length = 25) (e : pi a = pi b) : a = b := by
  refine lanes_ext ha hb fun x hx y hy => ?_
  have := ofLanes_inj e y (2 * x + 3 * y)
  rwa [lane_congr a (x' := x) (y' := y) (by omega) (by omega),
    lane_congr b (x' := x) (y' := y) (by omega) (by omega)] at this

theorem rho_inj {a b} (ha : a.length = 25) (hb : b.length = 25) (e : rho a = rho b) : a = b := by
  refine lanes_ext ha hb fun x hx y hy => ?_
  have := rotl_inj (ofLanes_inj e x y)
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- The map that θ induces on column parities, with shifts multiplied by `s`, sends `g` to zero. -/
def Kills (g : ℕ → ℕ → Bool) (s : ℕ) : Prop :=
  ∀ x z, (g x z ^^ g (x + 4 * s) z ^^ g (x + s) (z + 63 * s)) = false

/-- Applying the map twice doubles the shifts. -/
theorem Kills.double {g s} (h : Kills g s) : Kills g (2 * s) := by
  intro x z
  have h0 := h x z
  have h1 := h (x + 4 * s) z
  have h2 := h (x + s) (z + 63 * s)
  rw [show x + 4 * s + 4 * s = x + 4 * (2 * s) by omega] at h1
  rw [show x + s + 4 * s = x + 4 * s + s by omega, show x + s + s = x + 2 * s by omega,
    show z + 63 * s + 63 * s = z + 63 * (2 * s) by omega] at h2
  revert h0 h1 h2
  generalize g x z = a, g (x + 4 * s) z = b, g (x + s) (z + 63 * s) = c,
    g (x + 4 * (2 * s)) z = d, g (x + 4 * s + s) (z + 63 * s) = e,
    g (x + 2 * s) (z + 63 * (2 * s)) = f
  revert a b c d e f; decide

theorem five_bits : ∀ a0 a1 a2 a3 a4 : Bool, (a0 ^^ a1 ^^ a4) = false → (a1 ^^ a2 ^^ a0) = false →
    (a2 ^^ a3 ^^ a1) = false → (a3 ^^ a4 ^^ a2) = false → (a4 ^^ a0 ^^ a3) = false →
    a0 = false ∧ a1 = false ∧ a2 = false ∧ a3 = false ∧ a4 = false := by decide

theorem Kills.zero {g : ℕ → ℕ → Bool}
    (hp : ∀ x z x' z', x % 5 = x' % 5 → z % 64 = z' % 64 → g x z = g x' z') (h : Kills g 1)
    (x z : ℕ) : g x z = false := by
  have h64 : Kills g 64 := h.double.double.double.double.double.double
  have k : ∀ i j l, (i + 256) % 5 = j % 5 → (i + 64) % 5 = l % 5 →
      (g i z ^^ g j z ^^ g l z) = false := fun i j l hj hl => by
    rw [← hp (i + 4 * 64) z j z hj rfl, ← hp (i + 64) (z + 63 * 64) l z hl (by omega)]
    exact h64 i z
  obtain ⟨h0, h1, h2, h3, h4⟩ := five_bits _ _ _ _ _ (k 0 1 4 rfl rfl) (k 1 2 0 rfl rfl)
    (k 2 3 1 rfl rfl) (k 3 4 2 rfl rfl) (k 4 0 3 rfl rfl)
  rw [hp x z (x % 5) z (by omega) rfl]
  have : x % 5 < 5 := by omega
  interval_cases x % 5 <;> assumption

/-- The parity of column `(x, z)`. -/
def parity (a : List (BitVec 64)) (x z : ℕ) : Bool :=
  (lane a x 0 ^^^ lane a x 1 ^^^ lane a x 2 ^^^ lane a x 3 ^^^ lane a x 4).getLsbD (z % 64)

theorem parity_congr (a) {x z x' z'} (hx : x % 5 = x' % 5) (hz : z % 64 = z' % 64) :
    parity a x z = parity a x' z' := by
  simp only [parity, hz, lane_congr a hx rfl]

theorem theta_bit (a) (x y z : ℕ) : (lane (theta a) x y).getLsbD (z % 64) =
    ((lane a x y).getLsbD (z % 64) ^^ (parity a (x + 4) z ^^ parity a (x + 1) (z + 63))) := by
  have h5 : ∀ i, i % 5 < 5 := fun i => by omega
  simp only [theta, lane_ofLanes, getD_map_range, h5, if_true, BitVec.getLsbD_xor,
    getLsbD_rotateLeft_lt _ _ _ (Nat.mod_lt z (by decide : 0 < 64))]
  rw [lane_congr a (x := x % 5) (y := y % 5) (x' := x) (y' := y) (by omega) (by omega),
    parity_congr a (x := x + 4) (x' := (x % 5 + 4) % 5) (by omega) rfl,
    parity_congr a (x := x + 1) (x' := (x % 5 + 1) % 5) (z := z + 63) (z' := z % 64 + 63)
      (by omega) (by omega)]
  rw [show (((z % 64 : ℕ) - (1 : ℕ) : ℤ) % 64).toNat = (z % 64 + 63) % 64 by omega]
  simp only [parity, BitVec.getLsbD_xor]

theorem parity_theta (a) (x z : ℕ) : parity (theta a) x z =
    (parity a x z ^^ parity a (x + 4) z ^^ parity a (x + 1) (z + 63)) := by
  conv_lhs => rw [parity]; simp only [BitVec.getLsbD_xor, theta_bit]
  conv_rhs => enter [1, 1]; simp only [parity, BitVec.getLsbD_xor]
  generalize parity a (x + 4) z = p, parity a (x + 1) (z + 63) = q
  generalize (lane a x 0).getLsbD _ = a0, (lane a x 1).getLsbD _ = a1, (lane a x 2).getLsbD _ = a2,
    (lane a x 3).getLsbD _ = a3, (lane a x 4).getLsbD _ = a4
  revert p q a0 a1 a2 a3 a4; decide

theorem theta_inj {a b} (ha : a.length = 25) (hb : b.length = 25) (e : theta a = theta b) :
    a = b := by
  have hp : ∀ x z, parity a x z = parity b x z := fun x z => by
    have := Kills.zero (g := fun x z => parity a x z ^^ parity b x z)
      (fun _ _ _ _ hx hz => by rw [parity_congr a hx hz, parity_congr b hx hz]) (fun x z => by
        have h := (parity_theta a x z).symm.trans (e ▸ parity_theta b x z)
        revert h
        simp only [Nat.mul_one]
        generalize parity a x z = p0, parity a (x + 4) z = p1, parity a (x + 1) (z + 63) = p2,
          parity b x z = q0, parity b (x + 4) z = q1, parity b (x + 1) (z + 63) = q2
        revert p0 p1 p2 q0 q1 q2; decide) x z
    simpa using this
  refine lanes_ext ha hb fun x _ y _ => lane_bits fun z hz => ?_
  have h := (theta_bit a x y z).symm.trans (e ▸ theta_bit b x y z)
  rw [hp, hp (x + 1), Nat.mod_eq_of_lt hz] at h
  exact Bool.xor_left_inj.1 h

theorem length_round (a rc) : (round a rc).length = 25 :=
  (length_iota ..).trans (length_ofLanes _)

theorem round_inj {a b rc} (ha : a.length = 25) (hb : b.length = 25)
    (e : round a rc = round b rc) : a = b :=
  theta_inj ha hb (rho_inj (by simp [theta, ofLanes]) (by simp [theta, ofLanes]) (pi_inj (length_ofLanes _)
    (length_ofLanes _) (chi_inj (length_ofLanes _) (length_ofLanes _) (iota_inj e))))

theorem keccakF_inj {a b} (ha : a.length = 25) (hb : b.length = 25) (e : keccakF a = keccakF b) :
    a = b := by
  unfold keccakF at e
  generalize roundConstants = l at e
  induction l generalizing a b with
  | nil => exact e
  | cons rc l ih => exact round_inj ha hb (ih (length_round ..) (length_round ..) e)

end Sylvanite.Fips202

namespace Sylvanite
open Fips202

theorem keccakState_eq (s : KState) (i) : keccakState s i = (keccakF (List.ofFn s)).getD i 0 := by
  have e : Agree.Keccak.string (cube (List.ofFn s)) = .ofFn fun k => (s ⟨k / 64, by omega⟩).getLsbD (k % 64) :=
    Vector.ext fun k hk => by rw [getElem_cube, getD_of_lt _ (by simp; omega), List.getElem_ofFn, Vector.getElem_ofFn]
  have h := (keccakF_eq (s := List.ofFn s) List.length_ofFn).2
  refine BitVec.eq_of_getLsbD_eq fun z hz => ?_
  rw [e, show 24 = 12 + 2 * Standards.Fips202.l 1600 by decide] at h
  unfold keccakState
  rw [BitVec.getLsbD_ofNat, Standards.testBit_natOfBitsLsb, List.getElem?_ofFn, dif_pos hz,
    Standards.Fips202.KECCAK_f, ← h, getElem_cube, decide_eq_true hz,
    show (64 * i.val + z) / 64 = i by omega, show (64 * i.val + z) % 64 = z by omega]
  rfl

theorem ofFn_keccakState (s : KState) : List.ofFn (keccakState s) = keccakF (List.ofFn s) :=
  have h := keccakF_length (s := List.ofFn s) List.length_ofFn
  List.ext_getElem (List.length_ofFn.trans h.symm) fun i _ h2 => by
    rw [List.getElem_ofFn, keccakState_eq]; exact getD_of_lt _ h2

theorem keccakState_bijective : Function.Bijective keccakState :=
  Finite.injective_iff_bijective.1 fun a b e => List.ofFn_injective <|
    keccakF_inj List.length_ofFn List.length_ofFn
      (by rw [← ofFn_keccakState, e, ofFn_keccakState])

theorem Shake.keccak_bijective : Function.Bijective Shake.keccak :=
  Shake.lanes.symm.bijective.comp (keccakState_bijective.comp Shake.lanes.bijective)

end Sylvanite
