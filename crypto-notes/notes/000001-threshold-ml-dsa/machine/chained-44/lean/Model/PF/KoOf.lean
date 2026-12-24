import Model.PF.Prod
namespace E2E
open E2E.P44
open Lean.Grind MM Fields Classical Skel
open Sig.Assemble (toq)
attribute [local instance] Semiring.natCast Ring.intCast

/-- A uniform vector w, and the residues of f rounders. -/
noncomputable def flatW : Dist Wv := prodF (fun _ => unifT Fq) (fun _ => 0) (List.finRange 1024)
def usLaw (f : Nat) : Dist (Nat → Nat → Nat) := draws (draws (unifNat 16476570255361) 0 2816) (fun _ => 0) f
/-- Ā y as a vector. -/
def wOfA (A : Mat) (y : Nat → Int) : Wv := fun n => (abar A (polysQ y) (n / 256)).coeff (n % 256)
namespace P44
/-- z̄ = ȳ + c s modulo q, from Z = qΛx + P c s + e, x^kn and the residues us. -/
def zbar (f : Nat) (xk Z : Nat → Int) (us : Nat → Nat → Nat) (n : Nat) : Int :=
  let N := Z n - 8380417 * lam n * xk n
  let res := Sig.cmod (-N) 16476570255361
  let σ := Sig.sumTo f fun i => Sig.cmod (us i n) 16476570255361
  Sig.Lift.roundP N + (σ + Sig.cmod (res - σ) 16476570255361 - res) / 16476570255361
/-- w = Ā z̄ − c t. -/
def wAcc (E : Env) (k : Key) (y : Y) (zb : Nat → Int) : Wv := fun n =>
  (abar (E.xa k.ρ) (polysQ zb) (n / 256) - toq (E.chal y) * polyQ (k.t.getD · 0) 0 (n / 256)).coeff (n % 256)

abbrev Entry := EStage Wv Y FP0 (Option Zv) Y
abbrev NonceKit := (FB × Y) × (Fin 4 → Entry)
/-- What attempt j hands out, from its entry (v, Z or nothing) of the core. A refused attempt reveals a uniform w. -/
noncomputable def post1 (E : Env) (k : Key) (i : I0) (j : Fin 4) (y : Y) : Nat × Option (Nat → Int) → Dist Entry
  | (v, none) => flatW.map fun w => .fresh w y (nat v) none
  | (v, some Z) => (usLaw i.f).map fun us =>
      let zb := zbar i.f (fun m => (ofFin (i.1 j) 0 m).val) Z us
      .fresh (wAcc E k y zb) y (nat v) (some fun n => (zb n : Fq))
noncomputable def postAll (E : Env) (k : Key) (tr : Y) (i : I0) (ys : Fin 4 → Y) (c : Nat → Nat × Option (Nat → Int)) : Dist NonceKit :=
  (prodF (fun j => if i.2.1 j then .pure .done else post1 E k i j (ys j) (c j)) (fun _ => .done) (List.finRange 4)).map
    fun e => ((.res (i, fun j => if i.2.1 j then none else some ()), tr), e)
/-- Four values of H that pass the filter. -/
noncomputable def ysLaw (E : Env) (tr : Y) : Dist (Fin 4 → Y) :=
  prodF (fun _ => condPass (univ Y) E.pass) (fun _ => tr) (List.finRange 4)
/-- A block whose core has the law D, given f and the four challenges. -/
noncomputable def kitOf (E : Env) (k : Key) (tr : Y)
    (D : Nat → (Nat → Sig.NP Int) → Dist (Nat → Nat × Option (Nat → Int))) (i : I0) : Dist NonceKit :=
  (ysLaw E tr).bind fun ys => (D i.f fun j => E.chal (ofFin ys tr j)).bind (postAll E k tr i ys)
noncomputable def simBlock (H : Ana) (E : Env) (k : Key) (tr : Y) : Sys (DQ (Fin 4) Wv (MO I0 (Fin 4) Y)) (FB × Y) :=
  kitSys (pubs E k tr) id E.pass (kitOf E k tr H.sim)

def FKey.key' (E : Env) (k : FKey) : Key := ⟨k.rho, tOf (E.xa k.rho) k.s⟩
noncomputable abbrev FKey.att (E : Env) (k : FKey) := (k.lit E).toAtt (id : Y → Y) (List.finRange 4)

end P44
end E2E
