import Signer.Spec
import Problems.Defs
import Quant.Model
/-! Single attempts of the signing loop as a service that shows w1 and the failing places, and its simulator. -/
namespace MlDsa.Signer
open Skel Skel.Q Classical Spec
open Problems (Y Env Mat Sol polysQ polyQ tab draws unifNat unifT)
open Sig.Polys (Rq coef toq matVec)
open Modular (Fq)

/-- An attempt on μ. The commitment is shifted by v, and the bound on z is lowered by b. -/
structure Req where
  μ : Bytes
  v : List Fq := []
  b : Fin (2 ^ 16) := 0
/-- The value of H, w1Encode(w1), the failing places of z and of LowBits(r), and z if there are none and the test on the hint passes. -/
structure View where
  y : Y
  w1 : Bytes
  (fz fr : List Bool)
  z : Option (List Int)
def view (y : Y) (w1 : Bytes) (fz fr : List Bool) (z : Nat → Int) (ok : Bool) : View :=
  ⟨y, w1, fz, fr, if fz.or || fr.or || !ok then none else some (tab 1024 z)⟩
def polys (t : List Fq) : Nat → Rq := polyQ (t.getD · 0) 0
/-- The test on the hint, from t. -/
noncomputable def hintPasses (t : List Fq) (c : Rq) (r : Nat → Rq) : Bool :=
  decide (hintOk (fun i => c * polysQ (fun n => (Rounding.power2Round (t.getD n 0).val).2) i) r)
def hpt (x : Bytes) : XQ := (.shake256, x, 0)
/-- Uniform on (-γ₁, γ₁], and on the values that pass the test on z. -/
def maskLaw : Dist (Nat → Int) := draws ((unifNat (2 ^ 18)).map fun x : Nat => 131072 - (x : Int)) 0 1024
def passLaw (b : Nat) : Dist (Nat → Int) := draws ((unifNat (2 * (130994 - b) - 1)).map fun x : Nat => 130993 - b - (x : Int)) 0 1024

section
variable (A : Mat) (chal : Y → Sig.NP Int)
def commitment (r : Req) (y : Nat → Int) (i : Nat) : Rq := matVec A (polysQ y) i + polys r.v i
/-- The view of an attempt with the key s, the mask y and the value Y of H. -/
noncomputable def realView (s : Nat → Int) (r : Req) (y : Nat → Int) (Y : Y) : View :=
  let (w, c) := (commitment A r y, toq (chal Y))
  let z := cent fun l => polysQ y l + c * polysQ s l
  view Y (high w) (failZ r.b z) (failR fun i => w i - c * polysQ s (4 + i)) z (hintPasses (Problems.tOf A s) c fun i => w i - c * polysQ s (4 + i))
/-- The simulated view for the value Y, from t alone, with the z behind it. -/
noncomputable def simView (t : List Fq) (r : Req) (Y : Y) : Dist (View × List Int) := maskLaw.bind fun y => (passLaw r.b).map fun z =>
  let u := fun i => commitment A r z i - toq (chal Y) * polys t i
  (view Y (high u) (failZ r.b y) (failR u) z (hintPasses t (toq (chal Y)) u), tab 1024 z)

abbrev Low := XQ ⊕ Req
abbrev LowAns := Y ⊕ View
noncomputable def realStep (s : Nat → Int) (l : List (Req × View)) : Low → Orc (LowAns × List (Req × View))
  | .inl p => .ask p fun y => .ret (.inl y, l)
  | .inr r => .coin maskLaw fun y => .ask (hpt (r.μ ++ high (commitment A r y))) fun Y =>
      .ret (.inr (realView A chal s r y Y), (r, realView A chal s r y Y) :: l)
abbrev Book := List ((Req × View) × List Int)
/-- The programmed entries. -/
def Book.ov (l : Book) : Table XQ Y := l.map fun e => (hpt (e.1.1.μ ++ e.1.2.w1), e.1.2.y)
def Book.read (l : Book) (p : XQ) : Orc Y := (look l.ov p).elim (.ask p .ret) .ret
noncomputable def simStep (t : List Fq) (l : Book) : Low → Orc (LowAns × Book)
  | .inl p => (l.read p).map fun y => (.inl y, l)
  | .inr r => .coin (unifT Y) fun Y => .coin (simView A chal t r Y) fun v => .ret (.inr v.1, ((r, v.1), v.2) :: l)
end
def Low.isXof : Low → Nat | .inl _ => 1 | .inr _ => 0
def Low.isReq : Low → Nat | .inl _ => 0 | .inr _ => 1
/-- The input of H for a claimed solution. -/
def solPt (x : Sol) : XQ := hpt (x.μ ++ Sig.Encode.w1Encode x.w1)
/-- The solution is valid under the oracle itself, at a point that is not programmed. -/
noncomputable def free (E : Env) (A : Mat) (t : List Fq) (r : Sol × Book) : Orc Bool :=
  if (look r.2.ov (solPt r.1)).isSome then .ret false else .ask (solPt r.1) fun y => .ret (decide (r.1.Ok A t (E.chal y)))
/-- The difference of the solution and the simulated attempt that programmed its point. -/
noncomputable def gap (E : Env) (A : Mat) (t : List Fq) (r : Sol × Book) : Nat → Int :=
  match r.2.find? fun e => hpt (e.1.1.μ ++ e.1.2.w1) = solPt r.1 with
  | some e =>
    let z := (e.2.getD · 0)
    let u := fun i => matVec A (polysQ z) i - toq (E.chal e.1.2.y) * polys t i
    fun n => if n < 1024 then r.1.z n - z n else r.1.e (n - 1024) + Rounding.lowBits 95232 (flat u (n - 1024))
  | none => fun _ => 0
end MlDsa.Signer
