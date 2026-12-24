import Sylvanite.Spec.Passwords.Claims
/-! Obliviousness when the web server's decoy secret is not secret. -/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final Final.Model

/-- Checks for an unknown account whose name differs on the two sides. -/
def Blind.renames : Blind → ℕ
  | .verify _ (.inr a) _ => if a.1 = a.2 then 0 else 1
  | _ => 0

/-- `oblivious` with the decoy secret `d`, which the adversary may know. -/
def unveiled (shape : Bytes → Option Shape) (d : Bytes) (b : Bool) : Game Blind Blind.Ans Bool :=
  { oblivious shape b with init := pure { decoy := d } }

/-- The claim, in the form of Claims, for adversaries that rename no unknown account. -/
def Unveiled {Leak : Type} {M : Model Bytes H} (Γ : Played M Leak) (shape : Bytes → Option Shape) (o : Oprf M Leak)
    (work : Budget → ℕ) (δ : ℕ → ℝ≥0∞) : Prop :=
  ∀ d A b T, d.length = 32 → o.Covers Blind.weights b T A → Calls A (Sum.elim Blind.renames fun _ => 0) 0 →
    adv (Γ (unveiled shape d false) A) (Γ (unveiled shape d true) A) ≤ o.at' Blind.weights b T (unveiled shape d false) A +
      o.at' Blind.weights b T (unveiled shape d true) A + δ (work b)

end Sylvanite.Pw.Harden
