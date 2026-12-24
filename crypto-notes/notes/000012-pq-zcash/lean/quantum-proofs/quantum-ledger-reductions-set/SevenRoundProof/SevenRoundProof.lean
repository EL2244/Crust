import FlatLedger.UniformView
import SevenRoundProof.GeneratorBound
/-! The proof with seven rounds. Definitions. Rounds count from 0; each round draws all coins and reads its own. -/
open Finset BigOperators Classical Polynomial
namespace FlatLedger.PaymentProof
open TapeTheorems
variable {k B K F Inst : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
  [Fintype K] [Fintype F] [Fintype B] {P : Par k B K F Inst}

/-- m, the monomials, the basis X_j and the set J. -/
structure Sev (P : Par k B K F Inst) where
  (m nw dd : ℕ)
  mon : Option P.I → (Fin nw →₀ ℕ)
  mon_inj : Function.Injective mon
  mon_deg : ∀ i, ((mon i).sum fun _ e => e) ≤ dd
  Xb : Fin (m + 1) → F[X]
  basis : PolyMultLevels.IsBasis Xb
  wide : PolyMultLevels.IsLagrange Xb ∨ P.kk + 3 * m ≤ P.A
  two : P.kk + 2 * m + 1 ≤ P.A
  big : P.kk + Module.finrank k K * P.μ + m ≤ P.A
  J : Finset P.I
namespace Sev
variable (S : Sev P)
abbrev First := Fin (S.m + 1) → F × (Fin S.nw → F)
/-- (u_j, u'_j); a; the coins of six rounds, less their alpha. -/
abbrev Chal := S.First × (P.I → B) × P.Chal
noncomputable def α (χ : S.First) (i : Option P.I) : F[X] :=
  ∑ j, C ((χ j).1 * (S.mon i).prod fun v e => (χ j).2 v ^ e) * S.Xb j
/-- R_i + a_i m_θ on J. -/
noncomputable def mult (r : Pt K) (θ ξ : K) (a : P.I → B) (i : Option P.I) : B[X] :=
  P.mult r θ ξ i + P.mult r θ ξ none * C (i.elim 0 fun i => if i ∈ S.J then a i else 0)
def FitG (χ : S.First) (g : F[X]) (p : ℕ) (col : P.Col) : Prop := g.eval (algebraMap B F (P.x p)) =
  ∑ s, P.κ s * algebraMap B F (col.2 s) + ∑ i, (S.α χ i).eval (algebraMap B F (P.x p)) * algebraMap B F (col.1 i)
def FitZ (r : Pt K) (θ ξ : K) (a : P.I → B) (z : B[X]) (p : ℕ) (col : P.Col) : Prop :=
  z.eval (P.x p) = ∑ i, (S.mult r θ ξ a i).eval (P.x p) * col.1 i
abbrev Step := S.Chal × P.Msg
variable {S} in
def rr (e3 e4 e5 : S.Step) : Pt K := ![e3.1.2.2.r0, e4.1.2.2.r1, e5.1.2.2.r2]
def Fit (e1 e3 e4 e5 e6 : S.Step) (p : ℕ) (col : P.Col) : Prop :=
  S.FitG e1.1.1 e1.2.g p col ∧ S.FitZ (rr e3 e4 e5) e6.1.2.2.θ e6.1.2.2.ξ e6.1.2.1 e6.2.z p col
/-- The verifier.  e_i = (rho_i, message i + 1): g, P_1, P_2, P_3, (v, v_0), z. -/
def V (X : Inst) : List S.Step → S.Chal → (ℕ → P.Col) → Prop
  | [e6, e5, e4, e3, e2, e1], ρ, f => (e1.2.g.degree < (P.kk + S.m : ℕ) ∧ P.Checks X e2.1.2.2.u (rr e3 e4 e5) e6.1.2.2.θ e6.1.2.2.ξ 0
      ![e2.2.p, e3.2.p, e4.2.p] e5.2.v e5.2.v0 e6.2.z) ∧ ∀ p ∈ P.pos ρ.2.2, S.Fit e1 e3 e4 e5 e6 p (f p)
  | _, _, _ => False
/-- Fractions N_i/D, also written psi_i/chi(sigma). -/
structure Sol (P : Par k B K F Inst) where
  D : B[X]
  N : P.Tup
  χ : k[X]
  ψ : P.Tup
structure Rep (u : ℕ → Option P.I → B) (T : Finset ℕ) (s : Sol P) : Prop where
  D0 : s.D ≠ 0
  dD : s.D.natDegree ≤ S.m
  dN : ∀ i, (s.N i).degree < (P.kk + S.m : ℕ)
  fit : ∀ i, ∀ p ∈ T, s.D.eval (P.x p) * u p i = (s.N i).eval (P.x p)
  χ0 : s.χ ≠ 0
  dχ : s.χ.natDegree ≤ P.dB * s.D.natDegree
  eq : ∀ i, s.D * s.ψ i = P.R.io s.χ * s.N i
/-- The rule that fixes D. -/
noncomputable def sol (u : ℕ → Option P.I → B) (T : Finset ℕ) : Sol P := if h : ∃ s, S.Rep u T s then h.choose else ⟨0, 0, 0, 0⟩
noncomputable def Sol.row (s : Sol P) (row : Row K P.Z) : k[X] := (P.loc row).elim 0 fun ic => P.R.comp ic.2 (s.ψ (some ic.1))
/-- pp: the polynomial part, read on the first k_0 entries. -/
noncomputable def Sol.tab (s : Sol P) : P.Tab := fun row => P.co (s.row row / s.χ)
noncomputable def Sol.wit (s : Sol P) : P.Wit := fun a => s.tab (.inl (.inl a))
/-- The known columns that fit. -/
noncomputable def known (e1 e3 e4 e5 e6 : S.Step) (f : ℕ → Option P.Col) : Finset ℕ :=
  {p ∈ range P.ℓ | ∃ col, f p = some col ∧ S.Fit e1 e3 e4 e5 e6 p col}
/-- The decoder gives 0 unless A known columns fit, so that the rule for D does not show in its output. -/
noncomputable def Dec : List S.Step → (ℕ → Option P.Col) → P.Wit
  | [e6, e5, e4, e3, _, e1], f => if P.A ≤ #(S.known e1 e3 e4 e5 e6 f) then
      (S.sol (fun p => (f p).elim 0 (·.1)) (S.known e1 e3 e4 e5 e6 f)).wit else 0
  | _, _ => 0
noncomputable def ε : ℕ → ℝ
  | 0 => ((S.dd + 1) / Fintype.card F) ^ (S.m + 1) * P.ℓ.choose (P.kk + 2 * S.m + 1) / (P.A - (S.m + 1)).choose (P.kk + S.m)
  | 1 => P.dl / Fintype.card K
  | 5 => (P.k0 + P.dB * S.m - 1 : ℕ) / Fintype.card P.Th + 1 / Fintype.card K
  | i + 1 => P.ε i
/-- chi times (v less the combination cf of the rows of the fractions). -/
noncomputable def Sol.err (s : Sol P) (v : Fin P.k0 → K) (cf : Row K P.Z → K) : K[X] :=
  s.χ.map (algebraMap k K) * ∑ j, C (v j) * (P.xb j).map (algebraMap k K) - ∑ row, C (cf row) * (s.row row).map (algebraMap k K)
noncomputable def all (f : ℕ → P.Col) (e1 : S.Step) : Finset ℕ := {p ∈ range P.ℓ | S.FitG e1.1.1 e1.2.g p (f p)}
/-- The fractions that columns, alpha and g fix. -/
noncomputable def φ (f : ℕ → P.Col) (e1 : S.Step) : Sol P := S.sol (fun p => (f p).1) (S.all f e1)
def Lie (X : Inst) (f : ℕ → P.Col) (e1 : S.Step) : Prop :=
  S.Rep (fun p => (f p).1) (S.all f e1) (S.φ f e1) ∧ ¬ P.Rel X (S.φ f e1).wit
def Bset (X : Inst) (f : ℕ → P.Col) : List S.Step → S.Chal → Prop
  | [], ρ => ∃ g : F[X], g.degree < (P.kk + S.m : ℕ) ∧ ∃ T ⊆ range P.ℓ, P.A ≤ #T ∧ (∀ p ∈ T, S.FitG ρ.1 g p (f p)) ∧
      ¬ ∃ s, S.Rep (fun p => (f p).1) T s
  | [e1], ρ => S.Lie X f e1 ∧ ∑ a ∈ P.D 0, P.T0 X ρ.2.2.u (S.φ f e1).tab a = ∑ ι, P.lam ρ.2.2.u ι * P.y X ι
  | [e2, e1], ρ => S.Lie X f e1 ∧ Par.Hit (P.d 0) e2.2.p (P.T0 X e2.1.2.2.u (S.φ f e1).tab) ρ.2.2.r0
  | [e3, e2, e1], ρ => S.Lie X f e1 ∧ Par.Hit (P.d 1) e3.2.p (P.T1 X e2.1.2.2.u (S.φ f e1).tab e3.1.2.2.r0) ρ.2.2.r1
  | [e4, e3, e2, e1], ρ => S.Lie X f e1 ∧
      Par.Hit (P.d 2) e4.2.p (P.T2 X e2.1.2.2.u (S.φ f e1).tab e3.1.2.2.r0 e4.1.2.2.r1) ρ.2.2.r2
  | [e5, e4, e3, _, e1], ρ => S.Lie X f e1 ∧ ¬ ((S.φ f e1).err e5.2.v (P.coef (rr e3 e4 e5) 0) = 0 ∧
        (S.φ f e1).err e5.2.v0 (P.coef (rr e3 e4 e5) 1 - P.coef (rr e3 e4 e5) 0) = 0) ∧
      ((S.φ f e1).err e5.2.v (P.coef (rr e3 e4 e5) 0)).eval ρ.2.2.θ +
        ρ.2.2.ξ * ((S.φ f e1).err e5.2.v0 (P.coef (rr e3 e4 e5) 1 - P.coef (rr e3 e4 e5) 0)).eval ρ.2.2.θ = 0
  | _, _ => False
end Sev
end FlatLedger.PaymentProof
