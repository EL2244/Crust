import Potluck.Spec.BlackBoxGames
import Potluck.Spec.QuantumSign
import Potluck.Spec.QuantumStatic
import Potluck.Spec.SingleReductions
import Potluck.Spec.ThresholdSimulator
import Test.Toy
/-! As `Test/Pins.lean`, on the scheme of `Test/Toy.lean`. -/
namespace Faest.Pins
open Prog hiding pure bind

/-- A presignature draws its root and its IV. -/
theorem presignature_drawn : let p := roll ones (toy.freshPresig 4 ⟨0, 4⟩) 8; p.keys[0]? = some 8 ∧ p.pub.ivpre = 9 := by
  decide +kernel

/-- A guess wins before the seed is revealed, and not after. -/
theorem guess_before_reveal :
    let p := roll ones (BlackBox.seededPresig toy 4 ⟨0, 4⟩) 0
    let wins (P : Prog (BlackBox.PredSig toy 1) Unit) : Bool :=
      (roll ones (P.simulate (σ := BlackBox.PredState toy 1) (BlackBox.predOracles toy #v[p]) {}) 0).2.won
    let last : Prog (BlackBox.PredSig toy 1) Unit := .query (.guess p.2.a) fun _ => .query (.reveal 0) fun _ => .pure ()
    wins last ∧ ¬wins (.query (.reveal 0) fun _ => last) := by decide +kernel

/-- The masks of a simulated presignature are the verifier's labels plus `d`. -/
theorem simulated_masks :
    let r := roll ones (Single.simDraft toy ⟨0, 4⟩ 0 5 (0, [1, 2, 3, 4])) 200
    let lv := toy.leaves 0 r.2.iv (toy.openedKeys r.2.iv 5 [1, 2, 3, 4])
    r.2.vals.map (· ^^^ r.1.pub.d.setWidth _) = toy.labels (toy.verifierCols 5 r.1.pub.c (toy.streams r.2.iv lv)) := by decide +kernel

/-- The tests of the presignatures drop an output on a message that the ordinary signer has signed, and keep any other. -/
theorem stale_output_dropped :
    let out (msg : Bits) := (Quantum.Sign.withSigner toy false ⟨1, fun _ => .query (.sign [true] 0) fun _ => .pure (msg, [])⟩ 4).run ⟨0, 4⟩
    let kept (msg : Bits) := qProbWith (fun _ => 3) (((out msg).against (toy.preOracles 4 ⟨0, 4⟩) {}).bind fun r => .pure (r.1.1 == msg))
    kept [true] = 0 ∧ kept [false] = 1 := by decide +kernel

/-- Two of two parties sign, and each keeps records. -/
abbrev duo : Group := ⟨toy, 2, 2, 1, true⟩

/-- No share is the key. -/
theorem shares_hide_key (i : Fin 2) : (roll (S := RO 0) ones (duo.deal ⟨4⟩) 1 i)[0] ≠ ⟨4⟩ := by revert i; decide +kernel

def setup : Static.Setup duo := ⟨[0], fun _ => [], fun _ => [], fun _ => .table duo⟩

def prf : Static.Prf duo := ⟨fun _ _ => duo.noCoins, fun _ _ => duo.zeros⟩

/-- The key check passes honest shares. It refuses a shift of `ξ` by 1 and of `θ` by `1 + k`, which would pass exactly for a right
guess of `k` if `θ` were `ξ² + ξ k`. -/
theorem key_check_tests_no_guess :
    let share := roll (S := RO 0) ones (duo.deal ⟨4⟩) 2
    let check (shift : duo.Triple) := (roll ones (Static.withPrf prf (Static.oracles setup 4 ⟨0, 4⟩ 0 share (.check #v[0, 1]
      #v[duo.plus (share 0) (shift.map ((duo.weight [0, 1] 0).inverse * ·)), default]) {})) 1).1
    check duo.zeros = some 0 ∧ check #v[0, 1, ⟨5⟩] ≠ some 0 := by decide +kernel

/-- The box opens `a` under a mask. -/
theorem box_masks_a :
    let r := roll ones (Static.withPrf prf (Static.oracles setup 4 ⟨0, 4⟩ 0 default
      (.presign 0 ⟨[], #v[0, 1], [0, 1]⟩ (.replicate _ duo.noCoins)) { checks := [some 4] })) 1
    (match r.1 with | .ok _ x => r.2.sessions.map (·.2.1.a.toList == x.toList) | _ => []) = [false] := by decide +kernel

/-- With records, the simulator refuses a second digest in a session, and answers one in another session. -/
theorem simulator_keeps_records :
    let ans : (q : duo.CoreQ) → duo.CoreApi.R q
      | .base (.ro q) => ones q | .base (.sign ..) => none | .base (.corrupt _) => () | .base (.presign ..) => .refused
      | .base (.reveal ..) => none | .base (.round2 ..) => .refused | .ready .. => true | .release .. => fun _ => duo.zeros
    let sid (name : Bits) : duo.Sid := ⟨name, #v[0, 1], [0, 1]⟩
    let s := (roll ans (duo.middle ⟨0, 4⟩ (.round1 (sid []) 0 #v[true, true] []) {}) 0).2
    let answers (name : Bits) := (roll ans (duo.middle ⟨0, 4⟩ (.round1 (sid name) 0 #v[true, true] [true]) s) 0).1.isSome
    ¬answers [] ∧ answers [true] := by decide +kernel

/-- The term for collisions allows the cubic success of a quantum search. -/
theorem collision_term_is_cubic : 20 ^ 3 / 2 ^ 16 ≤ Static.epsQuantum duo ⟨fun _ => 20, 0, 0, 0, 0, 0⟩ := by decide +kernel

end Faest.Pins
