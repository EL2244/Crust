import Graupel.Keygen.Links.Witness.Spec
/-! # Rounds 23 to 32 on real messages: a party that has stored takes steps of signing

The forgers of Spec send no message of signing, so they would win as often in a game that refuses all such messages. This claim fixes
that part of the game. It shows one step and no signature. -/
noncomputable section
namespace Graupel.Keygen.Links.Control
open Classical Finset Function Common Common.Threshold Whole
open Whole.Control (rate)
/-- After the relay, each party answers each first input of signing, and the log of signing holds the step. With no key generation the
game refuses the input. -/
def Served : Prop := Each fun Λ T N _ F => ∀ (i : Party) n x, i.val < N →
  let step : Player Λ T N F _ := .ask (.inl (.inl (.step i n x))) .ret
  rate T N ∅ (·.bit = 1) ≤ trial Λ T N F prim (relay Λ T N F >>= fun _ => step)
    (fun _ r s => ∃ y ∈ r, s.2.1.log.events = [.step i n x y.1 y.2]) ∧
  trial Λ T N F prim step (fun _ r _ => r.isSome) = 0
end Graupel.Keygen.Links.Control
