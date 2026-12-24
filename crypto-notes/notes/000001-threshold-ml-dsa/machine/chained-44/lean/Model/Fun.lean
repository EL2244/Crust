import Model.Legal
/-! The key part of the functionality. -/
namespace E2E
open Lean.Grind MM Fields Classical Skel
attribute [local instance] Semiring.natCast Ring.intCast

/-- Calls of key generation: the first, the shift e of s modulo q, and Convert with its weights. -/
inductive KQ
  | first
  | shift (e : Nat → Fq)
  | tie (V : List (List Int))
inductive KA
  /-- s less the wide integers, and sd -/
  | masked (x : Nat → Int) (sd : Nat → Nat)
  /-- Ā s -/
  | t (t : List Fq)
  | ints (y : Nat → Int)
structure FKey where
  s : Nat → Int
  sd : Nat → Nat
noncomputable def fkey : Dist FKey := keyLaw.bind fun s => (draws (unifNat 16291530649) 0 12).map fun sd => ⟨s, sd⟩
/-- The wide integers, the shift, and whether Convert was called. -/
structure KSt where
  w : Option (Nat → Int) := none
  e : Option (Nat → Fq) := none
  tied : Bool := false
namespace FKey
variable (E : Env) (k : FKey)
def rho : Rho := rhoOf (tab 12 fun n => (k.sd n : FP))
/-- The key under the shift e: t = Ā (s + e). -/
noncomputable def key (e : Nat → Fq) : Key := ⟨k.rho, moveT (E.xa k.rho) (tOf (E.xa k.rho) k.s) e⟩
noncomputable def pass : Bool := decide (rowL.KeyTest k.s)
/-- The first call, then the shift and Convert, once each. Another call ends the game. -/
noncomputable def kr (s : KSt) : KQ → Dist (KA × KSt)
  | .first => if s.w.isSome then .zero else
      (draws wideL 0 2097).map fun w => (.masked (fun n => if n < 2048 then k.s n - w n else 0) k.sd, { s with w := some w })
  | .shift e => if s.w.isSome ∧ s.e.isNone then .pure (.t (tOf (E.xa k.rho) k.s), { s with e := some e }) else .zero
  | .tie V => match s.w with
    | some w => if s.tied ∨ ¬ TieOk (.tie V) then .zero else
        .pure (.ints fun l => if l < 49 then Sig.sumTo 2048 (fun n => (V.getD l []).getD n 0 * k.s n) + w (2048 + l) else 0, { s with tied := true })
    | none => .zero
end FKey

end E2E
