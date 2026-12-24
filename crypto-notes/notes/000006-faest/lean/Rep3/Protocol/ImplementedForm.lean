import Rep3.Spec.Plans
import Rep3.Protocol.Strings
/-! The form in which the code hashes published values loses nothing. -/
namespace Faest.Rep3.Three
open List (range)

theorem codeCoord_inj {k} {x y : Nat → Bool} (h : ∀ c, c < k → codeCoord k x c = codeCoord k y c) {b} (hb : b < k) : x b = y b := by
  by_cases e : k = 4
  · subst e
    have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
    simp [codeCoord] at h0 h1 h2 h3
    have := (by decide : ∀ a b c a' b' c' : Bool, (a ^^ b) = (a' ^^ b') → (a ^^ c) = (a' ^^ c') → c = c' → a = a' ∧ b = b') _ _ _ _ _ _ h1 h2 h3
    obtain rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
    all_goals simp only [*]
  · simpa [codeCoord, e] using h b hb

theorem quotient {a b c : Nat} (h : c < b) : (a * b + c) / b = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

theorem implementedFormKeeps : ImplementedFormKeeps := fun shamir k count lanes x y hx hy h => by
  refine List.ext_getElem (hx.trans hy.symm) fun j hj hj' => ?_
  generalize hw : 64 * ((lanes + 63) / 64) = width
  have le : lanes ≤ width := by omega
  have n : j < count * lanes * k := hx ▸ hj
  have k0 : 0 < k := Nat.pos_of_ne_zero fun z => by simp [z] at n
  have l0 : 0 < lanes := Nat.pos_of_ne_zero fun z => by simp [z] at n
  have size : count * lanes * k + count * k * (width - lanes) = count * k * width := by
    rw [Nat.mul_right_comm, ← Nat.mul_add, Nat.add_sub_cancel' le]
  have whole (z : Bits) (hz : z.length = count * lanes * k) :
      (slicedManner shamir k count lanes).hashed z = (slicedManner shamir k count lanes).form z := by
    rw [Manner.hashed, ite_eq_right fun e => by rw [e] at hz; exact absurd (hz ▸ n) (by simp)]
    exact fit_self (by simp [slicedManner, hw, hz, size])
  rw [whole x hx, whole y hy] at h
  have l : j / k % lanes < lanes := Nat.mod_lt _ l0
  have e : j / k / lanes < count := Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm k, Nat.mul_comm lanes]; exact n))
  have at' (c) (hc : c < k) := by
    have r : j / k / lanes * k + c < count * k :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ e)
    have i : (j / k / lanes * k + c) * width + j / k % lanes < count * k * width :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le l le) _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ r)
    have := congrArg (·[(j / k / lanes * k + c) * width + j / k % lanes]?) h
    simp only [slicedManner, hw, List.getElem?_map, List.getElem?_range i, Option.map_some, Option.some.injEq,
      Nat.mul_add_mod_of_lt (Nat.lt_of_lt_of_le l le), Nat.mul_add_mod_of_lt hc, l, decide_true, Bool.true_and,
      quotient (Nat.lt_of_lt_of_le l le), quotient hc, Nat.div_add_mod'] at this
    exact this
  simpa [Nat.div_add_mod', hj, hj'] using codeCoord_inj at' (Nat.mod_lt j k0)

end Faest.Rep3.Three
