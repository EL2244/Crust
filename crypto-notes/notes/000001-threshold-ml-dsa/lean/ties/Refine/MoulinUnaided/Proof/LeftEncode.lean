import Refine.MoulinUnaided.Statement.Wire
import Fips204.Proof.Keccak
/-! # left_encode by the number of bytes -/
namespace Refine.MoulinUnaided.Wire
open Common

theorem leftEncode_form (x : ℕ) :
    leftEncode x = let w := max 1 (Nat.clog 256 (x + 1)); .ofNat 256 w :: (le w x).reverse := by
  unfold leftEncode
  rw [Fips204.Keccak.leftEncode]
  by_cases h : x = 0
  · subst h; simp [le, pack]
  have lt := Nat.lt_base_pow_length_digits (b := 256) (m := x) (by decide)
  have pos := List.length_pos_iff.2 ((Nat.digits_ne_nil_iff_ne_zero (b := 256)).2 h)
  have w : max 1 (Nat.clog 256 (x + 1)) = (Nat.digits 256 x).length := by
    have : Nat.clog 256 (x + 1) = (Nat.digits 256 x).length := eq_of_forall_ge_iff fun k => by
      rw [Nat.clog_le_iff_le_pow (by decide), Nat.add_one_le_iff, Nat.digits_length_le_iff (by decide)]
    omega
  simp only [if_neg h, w, List.map_cons, List.length_reverse, List.map_reverse]
  refine congrArg _ (congrArg _ (List.ext_getElem (by simp [le, pack]; omega) fun i h1 _ => Fin.ext ?_))
  simp only [le, pack, List.getElem_map, List.getElem_ofFn, Fin.val_ofNat, Nat.ofDigits_singleton, Nat.mod_eq_of_lt lt]
  rw [List.getElem_eq_getD 0, Nat.getD_digits _ _ (by decide), Nat.mod_mod]
  rfl
attribute [eqns leftEncode_form] leftEncode

end Refine.MoulinUnaided.Wire
