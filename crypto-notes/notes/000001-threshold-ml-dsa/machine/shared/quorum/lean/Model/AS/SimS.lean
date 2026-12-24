import Model.AR.SimX
/-! The guess, moved to the holder in the ideal game. -/
namespace E2E.AS
open E2E E2E.RO E2E.AR E2E.AX
variable {K : Kem1}
noncomputable def placeA (cap : Caps) (o : (Party × Nat) × Vec) (σ : Sh K) : Party × Vec :=
  (holderOf cap σ o.1.1 (((σ.w.disk o.1.1)[o.1.2]?).map (·.name)), o.2)
/-- **The adversary against the game over ideal channels.** -/
noncomputable def simS (K : Kem1) (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (A : RAdvA K ((Party × Nat) × Vec)) :
    AL.AdvA (Party × Vec) := simBy K cd U cap np nk cm false (placeA cap) A
end E2E.AS
