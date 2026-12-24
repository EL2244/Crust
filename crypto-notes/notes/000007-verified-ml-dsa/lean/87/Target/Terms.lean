import Target.RedDef
/-! Terms of the proof. -/
namespace MlDsa.Target
open Skel Skel.Q Classical Quant
open Cnt (Key Str)
open Problems (Y Env Mat Sb Sol bytesOf polysQ polyQ)
open Sig.Polys (matVec toq ofInts)
open Modular (Fq)

def sign (s : Str) (t : Nat) : Bool := ((bytesOf s).getD (t / 8) 0).testBit (t % 8)
/-- The stream does not run out, and its challenge. -/
def Fills (s : Str) : Prop := 256 ≤ (Sig.sibLoop (sign s) ((bytesOf s).drop 8) 196 fun _ => 0).2
def chal (s : Str) : Sig.NP Int := Sig.sampleInBall (sign s) ((bytesOf s).drop 8)
def cut (y : Y) : Key := fun i => y ⟨i, Nat.lt_of_lt_of_le i.isLt (by decide)⟩
def Ball.poly (c : Ball) : Sig.NP Int := .ofCoeffs fun j => c.coef (.ofNat 256 j)
/-- A solution of the form with two oracles, at the bound ζ. -/
def Good (ζ : Nat) (A : Mat) (t : List Fq) (c : Sig.NP Int) (x : Sol) : Prop :=
  (∀ i j, 0 ≤ x.w1 i j ∧ x.w1 i j < 16) ∧ (∀ n < 1792, (x.z n).natAbs ≤ ζ) ∧ (∀ n < 2048, (x.e n).natAbs ≤ ζ) ∧
  ∀ i < 8, matVec A (polysQ x.z) i - toq c * polyQ (t.getD · 0) 0 i + polysQ x.e i = ofInts fun j => 523776 * x.w1 i j
def input (x : Sol) : Bytes := x.μ ++ Sig.Encode.w1Encode x.w1
/-- The chance to win the standard game on the matrix A. -/
noncomputable def wins (ζ : Nat) (A : Wide) (P : Prog Pt Ball ((Nat → Int) × Octets)) : Rat :=
  ((P.bind fun (y, M) => .ask (image A y, M) fun c =>
    .ret (decide ((∀ n < 256 * 16, (y n).natAbs ≤ ζ) ∧ ∀ j : Fin 256, y (256 * 15 + j) = c.coef j))).out
      ⟨_, .pure [], lazy (FinSum.univ Ball)⟩).Pr id
theorem succ_eq (ζ B) : succ ζ B = (Problems.unifT Wide).E fun A => wins ζ A (B A) := rfl
/-- The mean of the payoff w at the claimed solution and the value of H at its input. -/
noncomputable def pay (P : Prog Bytes Y Sol) (w : Sol → Y → Rat) : Rat :=
  (P.run (lazy (FinSum.univ Y)) []).E fun r => (lazy (FinSum.univ Y) r.2 (input r.1)).E fun s => w r.1 s.1
/-- For all lists that are long enough. -/
def Large {K : Type} (p : List K → Prop) : Prop := ∃ z₀ : List K, ∀ z, z.Nodup → (∀ x ∈ z₀, x ∈ z) → p z
variable {J : Type} [FinSum.FinT J] [Nonempty J]
section
variable {K : Type} (hot : K → Option Pt) (P : Plan J) (γ : Pt → Ball) (a : K → Aux J)
/-- The table of values and of flags that a table γ of the oracle and a table a of spare values give. -/
noncomputable def tableOf (κ : K) : Y := value hot P κ (γ ((hot κ).getD (fun _ _ => 0, []))).1 (a κ)
noncomputable def flagOf (κ : K) : Bool := (P.back (γ ((hot κ).getD (fun _ _ => 0, []))).1 (a κ)).isSome
end
noncomputable def aux₀ (J : Type) [Nonempty J] : Aux J := (Classical.ofNonempty, fun _ => 0)
noncomputable def slot₀ (J : Type) [Nonempty J] : Slot J := (first, Classical.ofNonempty)
noncomputable def flagLaw (P : Plan J) : Dist Bool := (Problems.unifT (Slot J)).map fun v => (P.back v.1.1 (v.2, fun _ => 0)).isSome
end MlDsa.Target
