import Proof.Sample.Shapes
import Proof.Math.KemSample
import Proof.Math.DsaSample
/-! # The values accepted by the sampler shapes are those of FIPS 203 and FIPS 204 -/
namespace PQ.Sample
open PQ.Spec (Byte)

theorem number_lt : ∀ a : List Byte, number a < 2 ^ (8 * a.length)
  | [] => by decide
  | b :: r => by
    have := number_lt r; have := b.isLt
    rw [number, List.length_cons, Nat.mul_succ, Nat.pow_add]; omega

theorem number_append : ∀ a r : List Byte, number (a ++ r) = number a + 2 ^ (8 * a.length) * number r
  | [], r => by simp [number]
  | b :: a, r => by
    rw [List.cons_append, number, number, number_append a r, List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.mul_add,
      Nat.mul_comm (2 ^ (8 * a.length)) (2 ^ 8), Nat.mul_assoc]; omega

namespace Shape
variable {g : Shape}

theorem candidate_left (a r : List Byte) {t : Nat} (h : g.stride * t + g.bits ≤ 8 * a.length) :
    g.candidate (a ++ r) t = g.candidate a t := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [candidate, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, number_append]
  by_cases c : i < g.bits
  · rw [Nat.add_comm (number a), Nat.testBit_two_pow_mul_add _ (number_lt a), ite_eq_left (by omega)]
  · simp [c]

theorem candidate_right (a r : List Byte) {n : Nat} (h : g.stride * n = 8 * a.length) (t : Nat) :
    g.candidate (a ++ r) (n + t) = g.candidate r t := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [candidate, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, number_append]
  rw [Nat.add_comm (number a), Nat.testBit_two_pow_mul_add _ (number_lt a), Nat.mul_add, h, ite_eq_right (by omega)]
  congr 2; omega

theorem verdicts_append (s : 0 < g.stride) (b : g.bits ≤ g.stride) (a r : List Byte) {n : Nat} (h : g.stride * n = 8 * a.length) :
    g.verdicts (a ++ r) = g.verdicts a ++ g.verdicts r := by
  have e1 : 8 * a.length / g.stride = n := by rw [← h, Nat.mul_div_cancel_left _ s]
  have e2 : 8 * (a ++ r).length / g.stride = n + 8 * r.length / g.stride := by
    rw [List.length_append, Nat.mul_add, ← h, Nat.mul_add_div s]
  simp only [verdicts, e1, e2, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun t ht => ?_
    have : g.stride * (t + 1) ≤ g.stride * n := Nat.mul_le_mul_left _ (List.mem_range.1 ht)
    rw [candidate_left a r (by rw [Nat.mul_succ] at this; omega)]
  · exact List.map_congr_left fun t _ => by simp only [Function.comp, candidate_right a r h]

/-- Calls on consecutive pieces of a stream accept what one call on the whole accepts. -/
theorem accepted_append (s : 0 < g.stride) (b : g.bits ≤ g.stride) (a r : List Byte) {n : Nat} (h : g.stride * n = 8 * a.length) :
    g.accepted (a ++ r) = g.accepted a ++ g.accepted r := by
  simp only [accepted, verdicts_append s b a r h, List.filterMap_append]

end Shape

/-! ### ML-KEM -/

section
open PQ.Spec PQ.Spec.Kem

theorem kem_three (a : Bool) (x y z : Byte) : (kemSample a).accepted [x, y, z] =
    [x.toNat + 256 * (y.toNat % 16), y.toNat / 16 + 16 * z.toNat].filter (· < 3329) := by
  have := x.isLt; have := y.isLt; have := z.isLt
  have e0 : (kemSample a).candidate [x, y, z] 0 = x.toNat + 256 * (y.toNat % 16) := by
    simp only [Shape.candidate, kemSample, number, Nat.shiftRight_eq_div_pow]; omega
  have e1 : (kemSample a).candidate [x, y, z] 1 = y.toNat / 16 + 16 * z.toNat := by
    simp only [Shape.candidate, kemSample, number, Nat.shiftRight_eq_div_pow]; omega
  have v : (kemSample a).verdicts [x, y, z] = [0, 1].map fun t => (Rule.below 3329).take ((kemSample a).candidate [x, y, z] t) := by
    simp [Shape.verdicts, kemSample, List.range_succ]
  simp only [Shape.accepted, v, List.map, e0, e1, Rule.take, List.filter]
  by_cases c0 : x.toNat + 256 * (y.toNat % 16) < 3329 <;> by_cases c1 : y.toNat / 16 + 16 * z.toNat < 3329 <;> simp [c0, c1]

/-- On the first `3 t` bytes of a stream. -/
theorem kem_accepted (a : Bool) (s : Nat → Byte) : ∀ t,
    ((kemSample a).accepted (take s (3 * t))).map (Fin.ofNat q) = PQ.Math.Kem.accepted s (2 * t)
  | 0 => by simp [Shape.accepted, Shape.verdicts, take, PQ.Math.Kem.accepted]
  | t + 1 => by
    have e : take s (3 * (t + 1)) = take s (3 * t) ++ [s (3 * t), s (3 * t + 1), s (3 * t + 2)] := by
      simp [take, Nat.mul_succ, List.range_succ]
    have c0 : PQ.Math.Kem.candidate s (2 * t) = (s (3 * t)).toNat + 256 * ((s (3 * t + 1)).toNat % 16) := by
      simp [PQ.Math.Kem.candidate]
    have c1 : PQ.Math.Kem.candidate s (2 * t + 1) = (s (3 * t + 1)).toNat / 16 + 16 * (s (3 * t + 2)).toNat := by
      have : (2 * t + 1) / 2 = t := by omega
      simp [PQ.Math.Kem.candidate, this]
    rw [e, Shape.accepted_append (n := 2 * t) (by cases a <;> decide) (by cases a <;> decide) _ _ (by simp [kemSample, take]; omega),
      List.map_append, kem_accepted a s t, kem_three, Nat.mul_succ, PQ.Math.Kem.accepted_succ, PQ.Math.Kem.accepted_succ, c0, c1,
      List.append_assoc]
    congr 1
    simp only [List.filter, show q = 3329 from rfl]
    by_cases c0 : (s (3 * t)).toNat + 256 * ((s (3 * t + 1)).toNat % 16) < 3329 <;>
      by_cases c1 : (s (3 * t + 1)).toNat / 16 + 16 * (s (3 * t + 2)).toNat < 3329 <;> simp [c0, c1]

theorem kem_accepted_lt (a : Bool) (z : List Byte) : ∀ x ∈ (kemSample a).accepted z, x < 3329 := by
  intro x h
  obtain ⟨o, ho, e⟩ := List.mem_filterMap.1 h
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 ho
  simp only [kemSample, Rule.take, id, Option.ite_none_right_eq_some, Option.some.injEq] at e
  omega

end

/-! ### ML-DSA -/

section
open PQ.Spec PQ.Spec.Dsa PQ.Math.Dsa

theorem dsa_accepted (a : Bool) : ∀ z : List Byte, ((dsaSample a).accepted z).map (fun (x : Nat) => (x : Int)) = triples z
  | [] | [_] | [_, _] => by simp [Shape.accepted, Shape.verdicts, dsaSample, triples]
  | x :: y :: z :: r => by
    have := x.isLt; have := y.isLt; have := z.isLt
    have e0 : (dsaSample a).candidate [x, y, z] 0 = 2 ^ 16 * (if z.toNat > 127 then z.toNat - 128 else z.toNat) + 2 ^ 8 * y.toNat + x.toNat := by
      simp only [Shape.candidate, dsaSample, number, Nat.shiftRight_eq_div_pow]; split <;> omega
    have v : (dsaSample a).verdicts [x, y, z] = [(Rule.below 8380417).take ((dsaSample a).candidate [x, y, z] 0)] := by
      simp [Shape.verdicts, dsaSample, List.range_succ]
    rw [show x :: y :: z :: r = [x, y, z] ++ r from rfl,
      Shape.accepted_append (n := 1) (by cases a <;> decide) (by cases a <;> decide) _ _ rfl, List.map_append, dsa_accepted a r]
    show _ = (coeffFromThreeBytes x.toNat y.toNat z.toNat).toList ++ triples r
    congr 1
    simp only [Shape.accepted, v, e0, Rule.take, coeffFromThreeBytes]
    generalize 2 ^ 16 * (if z.toNat > 127 then z.toNat - 128 else z.toNat) + 2 ^ 8 * y.toNat + x.toNat = w
    by_cases c : w < 8380417 <;> simp [c, show q = 8380417 from rfl]

theorem eta_accepted {g : Shape} {η : Nat} (s : g.stride = 4) (b : g.bits = 4)
    (r : ∀ x, x < 16 → g.rule.take x = (coeffFromHalfByte η x).map byte) : ∀ z : List Byte, g.accepted z = (halves η z).map byte
  | [] => by simp [Shape.accepted, Shape.verdicts, halves]
  | x :: z => by
    have := x.isLt
    have e0 : g.candidate [x] 0 = x.toNat % 16 := by simp [Shape.candidate, s, b, number]
    have e1 : g.candidate [x] 1 = x.toNat / 16 := by
      simp only [Shape.candidate, s, b, number, Nat.shiftRight_eq_div_pow]; omega
    have v : g.verdicts [x] = [g.rule.take (g.candidate [x] 0), g.rule.take (g.candidate [x] 1)] := by
      simp [Shape.verdicts, s, List.range_succ]
    rw [show x :: z = [x] ++ z from rfl, Shape.accepted_append (n := 2) (by omega) (by omega) _ _ (by simp [s]), halves_append,
      List.map_append, eta_accepted s b r z]
    congr 1
    simp only [Shape.accepted, v, e0, e1, r _ (show x.toNat % 16 < 16 by omega), r _ (show x.toNat / 16 < 16 by omega), halves,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    cases coeffFromHalfByte η (x.toNat % 16) <;> cases coeffFromHalfByte η (x.toNat / 16) <;> rfl

theorem eta2_accepted (a : Bool) (z : List Byte) : (dsaEta2 a).accepted z = (halves 2 z).map byte :=
  eta_accepted rfl rfl (by cases a <;> decide) z

theorem eta4_accepted (a : Bool) (z : List Byte) : (dsaEta4 a).accepted z = (halves 4 z).map byte :=
  eta_accepted rfl rfl (by cases a <;> decide) z

end

end PQ.Sample
