import Rep3.Spec.SboxCircuit
/-!
# The S-box gadgets give a valid listing, for every circuit and every choice of gadgets

This is the claim of `app:mpc-listing` about the two masked gadgets for S-boxes, apart from AES. To make a program of a circuit, each party
inputs `n` bytes, and chosen bytes are opened at the end. The proof is in `Rep3/Circuit/SboxMain.lean`.
-/
namespace Faest.Rep3.Sbox

/-- Byte `(i, j)` starts as byte `j` of the input of party `i` if `j < n`, and otherwise as zero. -/
abbrev Place := Party × Nat

def program (c : Nat → Layer Place) (depth n : Nat) (opened : List Place) : Program where
  inputs _ := 8 * n
  coins := 0
  run input _ :=
    let y := evalLayers c (fun p => if p.2 < n then ⟨(input p.1).extractLsb' (8 * p.2) 8⟩ else 0) depth
    ⟨opened.flatMap fun p => toBits (y p).val, fun _ => []⟩

def onInputs (c : Nat → Layer Place) (plan : List Stretch) (n : Nat) : Build (Sec (Place → B8)) :=
  sboxCircuit c plan 0 fun s p => if p.2 < n then inputElement 8 p.1 p.2 s else 0

def listing (sched : Scheduler) (c : Nat → Layer Place) (plan : List Stretch) (n : Nat) (opened : List Place) : Listing :=
  .compute sched 0 (onInputs c plan n) fun y => .reveal (fun s => opened.flatMap fun p => toBits (y s p).val) fun _ => .done

def CircuitsValid : Prop := ∀ c : Nat → Layer Place, (∀ k, (c k).Affine) → ∀ (plan : List Stretch) (n : Nat),
  (∀ sched : Scheduler, sched.Sound → ∀ opened,
    (listing sched c plan n opened).Valid (program c (plan.map Stretch.depth).sum n opened)) ∧
  ((onInputs c plan n).run 0 0).2.rounds ≤ (plan.map Stretch.rounds).sum

end Faest.Rep3.Sbox
