import NistP.Small.Aeneas.Extra.Contract
import NistP.Small.Extra.Api
/-! # What check_point, multiply, multiples, public_keys8 and sign8 promise (statements) -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp
variable [Routines] (C : Curve) {L : Usize}

/-- The arrays one after the other -/
def flat {T : Type} {N : Usize} (l : List (Std.Array T N)) : List T := (l.map (·.val)).flatten

structure Multiplies (e : curve.public.Extra L) : Prop where
  check_point : ∀ w point, curve.public.Curve.check_point e.of w point ⦃ y => Extra.Answer C 0 [] [] [] (half point 0) (half point 1) 7 [status y.1] ⦄
  multiply : ∀ w product d point seed, curve.public.Extra.multiply e w product d point seed ⦃ y =>
    Extra.Answer C 0 (bl d.val) [] [] (half point 0) (half point 1) 6 (status y.1 :: shown (bl (flat y.2.2.val))) ⦄
  multiples : ∀ w out point, curve.public.Extra.multiples e w out point ⦃ y => if out.length ∈ [2, 3, 6] then
    Extra.Answer C out.length [] [] [] (half point 0) (half point 1) 10 (status y.1 :: shown (bl (flat (flat y.2.2.val)))) else y.1 = .Err () ∧ y.2.2 = out ⦄
  public_keys8 : ∀ w out d, curve.public.Extra.public_keys8 e w out d ⦃ y => Extra.Answer C 0 (bl (flat d.val)) [] [] [] [] 8 (status y.1 :: shown (bl (flat (flat y.2.2.val)))) ⦄
  sign8 : ∀ w out d k h, curve.public.Extra.sign8 e w out d k h ⦃ y => let r := status y.1 :: shown (bl (flat (flat y.2.2.val)))
    if 8 ∣ h.length then Extra.Answer C (h.length / 8) (bl (flat d.val)) (bl (flat k.val)) (bl h.val) [] [] 9 r else r = refusal (16 * C.bytes) ⦄

end NistP.Small.Aeneas
