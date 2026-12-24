import Model.PF.BlockA
namespace E2E.PF
open E2E.P44
open Lean.Grind MM Fields Classical Skel Skel.Dist
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT unifNat dtLaw eLaw condOn condPass flatW blockLaw noiseLaw

section
variable (E : Env) (k : FKey) (i : I0) (x : Nat → Int)
noncomputable def pst (j : Fin 4) (y : Y) (c : Nat × Option (Nat → Int)) : Dist Entry :=
  if i.2.1 j then .pure .done else post1 E (k.key' E) i j y c
noncomputable def viaNoise (j : Fin 4) (En : Nat) : Dist Entry :=
  if i.2.1 j then .pure .done else (condPass (univ Y) E.pass).bind fun y =>
    (coreE (polys k.s) i.f (E.chal y) (fun n => x (2816 * j + n)) En).bind (post1 E (k.key' E) i j y)
end

end E2E.PF
