import Faest.Spec.Bound
import Faest.Proof.GF
/-! Abstract hypotheses under which the ROM theorems are proved. -/
namespace Faest
namespace Ctx
variable (C : Ctx)

/-- The signer's constraint polynomials for field-valued `V`, `w`. -/
def polys (pk : PK C.P) (V w : Vector C.K C.P.ell) : List (List C.K) :=
  C.cons (signerAlg _) pk (Vector.ofFn fun i => [V[i], w[i]])

/-- `p₀ + p₁Δ + … + p₆Δ⁶` -/
def low7 (p : List C.K) (Δ : C.K) : C.K :=
  (List.range 7).foldl (fun acc j => acc + p.getD j 0 * Δ ^ j) 0

/-- What the ROM proofs use about the constraint program. `top pk V w` lists the `X⁷` coefficients. -/
structure CSOK (top : PK C.P → Vector C.K C.P.ell → Vector C.K C.P.ell → List C.K) : Prop where
  len : ∀ pk V w, (top pk V w).length = (C.polys pk V w).length
  len_le : ∀ pk V w, (top pk V w).length ≤ 2 ^ 13
  eval : ∀ pk V w (Δ : C.K),
    (C.cons (verifierAlg Δ) pk (Vector.ofFn fun i => (V[i] + w[i] * Δ, 1))).map (·.1) =
      List.zipWith (fun p t => C.low7 p Δ + t * Δ ^ 7) (C.polys pk V w) (top pk V w)
  complete : ∀ pk V k, C.validKey pk k = true →
    ∀ t ∈ top pk V (C.bitsToField (C.ext pk.x k)), t = 0
  ext_prefix : ∀ x k, (C.ext x k).setWidth C.P.lam = k
  sound : ∀ pk V w, (∀ t ∈ top pk V w, t = 0) →
    ∃ b : BitVec C.P.ell, w = C.bitsToField b ∧ C.validKey pk (b.setWidth C.P.lam) = true

/-- The part of `CSOK` that correctness uses. -/
structure CSComplete (top : PK C.P → Vector C.K C.P.ell → Vector C.K C.P.ell → List C.K) : Prop where
  len : ∀ pk V w, (top pk V w).length = (C.polys pk V w).length
  eval : ∀ pk V w (Δ : C.K),
    (C.cons (verifierAlg Δ) pk (Vector.ofFn fun i => (V[i] + w[i] * Δ, 1))).map (·.1) =
      List.zipWith (fun p t => C.low7 p Δ + t * Δ ^ 7) (C.polys pk V w) (top pk V w)
  complete : ∀ pk V k, C.validKey pk k = true →
    ∀ t ∈ top pk V (C.bitsToField (C.ext pk.x k)), t = 0

theorem CSOK.toComplete {C : Ctx} {top} (h : C.CSOK top) : C.CSComplete top := ⟨h.len, h.eval, h.complete⟩

structure ParamsOK (P : Params) : Prop where
  lam_ge : 128 ≤ P.lam
  lam_le : P.lam ≤ 256
  ell_ge : P.lam ≤ P.ell
  tau_ge : 2 ≤ P.tau
  w_pos : 1 ≤ P.w
  w_lt : P.w < P.lam
  tau_le : P.tau ≤ P.nD
  L_lt : P.L + P.tau < 2 ^ 31
  com_ne : ∀ i, i < P.tau → P.ncom * P.N i ≠ 2 * P.lam * P.tau
  nmult_lt : P.nmult < 2 ^ 32
  lhat_lt : P.lhat < 2 ^ 32

structure OK : Prop where
  params : ParamsOK C.P
  field : GF.IsField C.P.lam
  field3 : C.P.em = false → GF.IsField (3 * C.P.lam)
  tables : C.TablesOK
  cs : ∃ top, C.CSOK top

end Ctx
end Faest
