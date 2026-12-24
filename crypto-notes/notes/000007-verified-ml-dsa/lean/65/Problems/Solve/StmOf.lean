import Problems.Plant
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Problems
open Lean.Grind FinSum Modular Classical Skel
open Sig.Polys (coef toq ofInts matVec)

/-- z as a flat vector. -/
def sigFlat (σ : Bytes) (n : Nat) : Int := Sig.Encode.sigZ σ (n / 256) (n % 256)
/-- 2γ₂ w_1 − (A z − c t), row i. -/
def slack (A : Mat) (t : List Fq) (c : Sig.NP Int) (z : Nat → Int) (w1 : Nat → Nat → Int) (i : Nat) : Sig.Polys.Rq :=
  ofInts (fun j => 523776 * w1 i j) - (matVec A (polysQ z) i - toq c * polyQ (t.getD · 0) 0 i)
/-- The solution that the signature σ gives, for μ and the w_1 of the verifier: e is the slack, centred modulo q. -/
def solOf (E : Env) (k : Key) (σ : Bytes) (w1 : Nat → Nat → Int) (μ : Y) : Sol :=
  ⟨bytesOf μ, w1, sigFlat σ, fun n => Sig.cmod
    (coef (slack (E.xa k.ρ) k.t (E.sib (Sig.Encode.sigC σ)) (sigFlat σ) w1 (n / 256)) (n % 256)) 8380417⟩
end Problems
