import NistP.Spec.Facts
import NistP.Spec.CombThm

/-!
# Sanity checks

Known multiples of the base points, small instances of the checkers, and inputs that they refuse.
-/
namespace NistP

/-! `2 G` and `112233445566778899 G`, as computed by PARI/GP. -/

example : P384.toExec (2 • P384.G) = some
    (0x08d999057ba3d2d969260045c55b97f089025959a6f434d651d207d19fb96e9e4fe0e86ebe0e64f85b96a9c75295df61,
     0x8e80f1fa5b1b3cedb7bfe8dffd6dba74b275d875bc6cc43e904e505f256ab4255ffd43e94d39e22d61501e700a940e80) := by
  rw [← Curve.toExec_mul, Curve.toExec_G]; decide +kernel

example : P384.toExec (112233445566778899 • P384.G) = some
    (0xa499efe48839bc3abcd1c5cedbdd51904f9514db44f4686db918983b0c9dc3aee05a88b72433e9515f91a329f5f4fa60,
     0x3b7ca28ef31f809c2f1ba24aaed847d0f8b406a4b8968542de139db5828ca410e615d1182e25b91b1131e230b727d36a) :=
  Curve.mulAff_sound (A := (P384.gx, P384.gy)) P384.G_isAff (by decide +kernel)

example : P521.toExec (2 • P521.G) = some
    (0x00433c219024277e7e682fcb288148c282747403279b1ccc06352c6e5505d769be97b3b204da6ef55507aa104a3a35c5af41cf2fa364d60fd967f43e3933ba6d783d,
     0x00f4bb8cc7f86db26700a7f3eceeeed3f0b5c6b5107c4da97740ab21a29906c42dbbb3e377de9f251f6b93937fa99a3248f4eafcbe95edc0f4f71be356d661f41b02) := by
  rw [← Curve.toExec_mul, Curve.toExec_G]; decide +kernel

example : P521.toExec (112233445566778899 • P521.G) = some
    (0x01650048fbd63e8c30b305bf36bd7643b91448ef2206e8a0ca84a140789a99b0423a0a2533ea079ca7e049843e69e5fa2c25a163819110cec1a30acbbb3a422a40d8,
     0x010c9c64a0e0db6052dbc5646687d06dece5e9e0703153efe9cb816fe025e85354d3c5f869d6db3f4c0c01b5f97919a5e72ceebe03042e5aa99112691cffc2724828) :=
  Curve.mulAff_sound (A := (P521.gx, P521.gy)) P521.G_isAff (by decide +kernel)

/-- The curve `y^2 = x^3 - 3x + 10` over `F_43` has 37 points. -/
def toy : Params := { p := 43, n := 37, b := 10, gx := 27, gy := 2, bits := 6, bytes := 1 }

example : Nat.card (Pt (-3 : ZMod 43) (10 : ℕ)) = 37 :=
  (Params.check_sound (c := toy) (tx := 9) (ty := 2) (by decide +kernel) (by decide +kernel)).2.2.2

/-- No other order below 100 is accepted. -/
example : ((List.range 100).filter fun n => { toy with n := n }.check 9 2) = [37] := by
  decide +kernel

/-- The complete addition goes once round the group. -/
example : ((List.range 75).filter fun k => toy.mul k toy.g == none) = [0, 37, 74] := by
  decide +kernel

/-- The incomplete formulas agree with it, and report the exceptional case. -/
example : (List.range 38).all fun k => toy.mulAff k (27, 2) == toy.mul k toy.g := by
  decide +kernel

/-- A comb table with three teeth, the top one positive: `16 ± 1 ± 4`. Exchanging two entries is refused. -/
example : toy.isComb ⟨16, [1, 4]⟩ (27, 2)
    ([11, 13, 19, 21].filterMap fun k => toy.mul k toy.g) = true := by decide +kernel

example : toy.isComb ⟨16, [1, 4]⟩ (27, 2)
    ([11, 19, 13, 21].filterMap fun k => toy.mul k toy.g) = false := by decide +kernel

/-- Trial division finds the primes below 30. -/
example : ((List.range 30).filter fun n => trialPrime n n.sqrt) =
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29] := by decide +kernel

/-- No step with next prime 13 certifies `25`, while some step certifies `23`. -/
example : (List.range 25).all fun a => (List.range 25).all fun x => (List.range 25).all fun y =>
    !ecppStep 25 a x y 13 := by decide +kernel

example : (List.range 23).any fun a => (List.range 23).any fun x => (List.range 23).any fun y =>
    ecppStep 23 a x y 13 := by decide +kernel

end NistP
