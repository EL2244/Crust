import Sylvanite.Spec.Lemmas.Math.PkCert.Key
/-!
# The key certificate: its published constants, the committed ring elements, KeyGen's test (K1) and the checks on the constants
-/

namespace Sylvanite.Math.PkCert
open Sylvanite.Neg Finset Matrix

/-- The published constants of the certificate. -/
structure KeyCert where
  logN : ℕ
  κ : ℕ
  T : ℕ → ℤ
  (g₀ g₁ g₂ : Grp)
  /-- The guard projection gives `‖cent s₀‖² ≤ B2`. -/
  B2 : ℤ
  /-- `tt k ≥ 2^20 |t(w_k)|²`. -/
  tt : ℕ → ℤ
  (σ₁sq σv σk : ℤ)

variable {P : Params}

/-- The ring elements committed in `π_pk`. -/
structure WitQ (P : Params) where
  Pr : Matrix (Fin P.n) P.Col P.Rq
  Pu : Matrix (Fin P.n) P.Col P.Rq
  Pv : Matrix (Fin P.m) P.Col P.Rq
  kt : P.Blk → P.Rq

/-- Group 0: the entries of two matrices. -/
def grp₀ {α β γ : Type} (a b : Matrix α β γ) : (α × β) ⊕ (α × β) → γ :=
  Sum.elim (fun p => a p.1 p.2) fun p => b p.1 p.2
/-- Group 1: the entries of a matrix. -/
def grp₁ {α β γ : Type} (a : Matrix α β γ) : α × β → γ := fun p => a p.1 p.2

/-- `‖cent s₀‖²`, the squared norm of the projected vector. -/
noncomputable def WitQ.normSq (w : WitQ P) : ℤ :=
  nsqV (fun a => lift (grp₀ w.Pr w.Pu a)) + nsqV (fun a => lift (grp₁ w.Pv a)) +
    nsqV fun b => lift (w.kt b)

/-- The centred lift. -/
noncomputable def WitQ.lift (w : WitQ P) : P.PkWit where
  Pr := w.Pr.map Neg.lift
  Pu := w.Pu.map Neg.lift
  Pv := w.Pv.map Neg.lift
  kt b := slot P.hN (Neg.lift (w.kt b)) ⟨0, s_pos P⟩

/-- Reduction modulo `q`. -/
noncomputable def WitQ.ofWit (w : P.PkWit) : WitQ P :=
  ⟨w.Pr.map P.red, w.Pu.map P.red, w.Pv.map P.red, fun b => P.red (P.incl (w.kt b))⟩

namespace KeyCert
variable (C : KeyCert)

/-- KeyGen's test (K1) of SPEC.md 8.1. -/
def Test (w : P.PkWit) : Prop :=
  C.g₀.Test (P.N / 2) C.κ C.T (grp₀ w.Pr w.Pu) ∧ C.g₁.Test (P.N / 2) C.κ C.T (grp₁ w.Pv) ∧
    C.g₂.Test (P.N / 2) C.κ C.T fun b => P.incl (w.kt b)

/-- The integer side conditions. -/
def ok (N q d : ℕ) : Bool :=
  let h := N / 2
  N = 2 ^ C.logN && N = 2 * h && N ∣ 512 && d ∣ 512 && 2 ∣ d &&
  C.g₀.ok h q C.κ C.B2 && C.g₁.ok h q C.κ C.B2 && C.g₂.ok h q C.κ C.B2 &&
  0 ≤ C.σv && 0 ≤ C.σk &&
  (List.range h).all fun k =>
    C.tt (k % d) * C.g₀.up h C.κ k ≤ 2 ^ (20 + C.κ) * C.σ₁sq &&
    C.tt (k % d) ^ 2 * C.g₁.up h C.κ k ≤ 2 ^ (40 + C.κ) * C.σv ^ 2 &&
    C.tt (k % d) * ((d / 2 : ℕ) * C.g₂.F2) ≤ 2 ^ 20 * C.σk ^ 2

/-- The constants `C` pass the checks for the parameters `P`; `tl` lists the coefficients of `t`. -/
def Fits (P : Params) : Prop :=
  ∃ tl : List ℤ, tl.length = P.d ∧ (∀ i : Fin P.d, coeff P.t i = tl.getD i 0) ∧
    cosOk P.N C.κ C.T = true ∧ ttOk tl C.tt = true ∧ C.ok P.N P.q P.d = true

end KeyCert
end Sylvanite.Math.PkCert
