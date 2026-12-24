import Channels.P521
import Channels.Witness.Drawn
import Channels.Witness.Scalar
/-! Witnesses for the exchange on P-521. -/
namespace Channels.Witness
open Common Common.Standard Curve
open Standards.Sp800186 (P521)

/-- A first byte and two numbers in 66 bytes each. -/
def tagged (t : Fin 256) (x y : ℕ) : Bytes := t :: ((written 66 x).1 ++ (written 66 y).1)
/-- The draw whose first 66 bytes write u. -/
def draw (u : ℕ) : Bytes := toBytes (drawOf u).toList
/-- **The premise is met** beside each suite, inner KEM and combiner. **The parts compute**: the draws of the scalars 1 and 2
give G and 2G, and 3 times 2G has the coordinate of 6G. -/
def P521Met : Prop := (∀ S X, (join S (composite (p521 X))).toKem = composite (p521 X)) ∧ ∀ X,
  let x := 0x433c219024277e7e682fcb288148c282747403279b1ccc06352c6e5505d769be97b3b204da6ef55507aa104a3a35c5af41cf2fa364d60fd967f43e3933ba6d783d
  let y := 0xf4bb8cc7f86db26700a7f3eceeeed3f0b5c6b5107c4da97740ab21a29906c42dbbb3e377de9f251f6b93937fa99a3248f4eafcbe95edc0f4f71be356d661f41b02
  let z := 0x1ee4569d6cdb59219532eff34f94480d195623d30977fd71cf3981506ade4ab01525fbcca16153f7394e0727a239531be8c2f66e95657f380ae23731bedf79206b9
  ((p521 X).base (draw 0)).1 = tagged 4 P521.G.1.val P521.G.2.val ∧ ((p521 X).base (draw 1)).1 = tagged 4 x y ∧
  (p521 X).dh (draw 2) (tagged 4 x y) = written 66 z
/-- **The test refuses** another first byte, another length, a coordinate that is not reduced, a pair off the curve and the
forms of the point at infinity, and it passes G. -/
def P521Tested : Prop := ∀ X, let x := P521.G.1.val; let y := P521.G.2.val; let p := Standards.Sp800186.P521.p
  (p521 X).point (tagged 4 x y) ∧ ∀ P ∈ [tagged 2 x y, tagged 6 x y, tagged 7 x y, (tagged 2 x y).take 67, (tagged 3 x y).take 67,
    tagged 4 x y ++ [0], (tagged 4 x y).take 132, tagged 4 (x + p) y,
    tagged 4 x (y + p), tagged 4 x (y + 1), tagged 4 y x, tagged 4 0 0, tagged 0 0 0, [0]], ¬ (p521 X).point P

theorem p521Met : P521Met := ⟨fun _ _ => rfl, fun _ => by
  simp only [p521]
  decide +kernel⟩
theorem p521Tested : P521Tested := fun _ => by
  simp only [p521]
  decide +kernel

end Channels.Witness
