import Graupel.Proof.Rejection.Defs
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal NNReal Nat

namespace Mldsa.LawG

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev MP (ι : Type) := MvPolynomial ι ℝ

noncomputable def lin (A : Matrix ι ι ℝ) : MP ι →ₐ[ℝ] MP ι := aeval fun i => ∑ j, C (A i j) * X j

noncomputable def transl (v : ι → ℝ) : MP ι →ₐ[ℝ] MP ι := aeval fun i => X i + C (v i)

noncomputable def dv (u : ι → ℝ) : MP ι →ₗ[ℝ] MP ι :=
  ∑ i, u i • ((pderiv i : Derivation ℝ (MP ι) (MP ι)) : MP ι →ₗ[ℝ] MP ι)

noncomputable def mfac (m : ι →₀ ℕ) : ℝ := ∏ i, ((m i)! : ℝ)

noncomputable def fis (p q : MP ι) : ℝ := ∑ m ∈ p.support, mfac m * p.coeff m * q.coeff m

noncomputable def wick (p : MP ι) (x : ι → ℝ) : ℝ :=
  ∑ m ∈ p.support, p.coeff m * ∏ i, He' (m i) (x i)

noncomputable def cp (S : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ) : MP ι :=
  ∑ m ∈ piAntidiag S K, monomial (Finsupp.equivFunOnFinite.symm m) (a m / √(∏ i, ((m i)! : ℝ)))

noncomputable def oc (p : MP ι) (m : ι → ℕ) : ℝ :=
  p.coeff (Finsupp.equivFunOnFinite.symm m) * √(∏ i, ((m i)! : ℝ))

def dg (ε : ι → Bool) : Matrix ι ι ℝ := diagonal (sign ε)

noncomputable def piP (p : MP ι) : MP ι := ((2 : ℝ) ^ Fintype.card ι)⁻¹ • ∑ ε, lin (dg ε) p

def On (S : Finset ι) (p : MP ι) : Prop := ∀ m ∈ p.support, ∀ i, i ∉ S → m i = 0

def sqn (v : ι → ℝ) : ℝ := ∑ i, v i ^ 2

structure Alg (ι : Type) [Fintype ι] [DecidableEq ι] : Prop where
  symm : ∀ p q : MP ι, fis p q = fis q p
  add_left : ∀ p p' q : MP ι, fis (p + p') q = fis p q + fis p' q
  smul_left : ∀ (c : ℝ) (p q : MP ι), fis (c • p) q = c * fis p q
  sum_left : ∀ {α : Type} (s : Finset α) (f : α → MP ι) (q : MP ι),
    fis (∑ a ∈ s, f a) q = ∑ a ∈ s, fis (f a) q
  nonneg : ∀ p : MP ι, 0 ≤ fis p p
  cs : ∀ p q : MP ι, fis p q ^ 2 ≤ fis p p * fis q q
  eq_sum : ∀ (p q : MP ι) (s : Finset (ι →₀ ℕ)), p.support ⊆ s →
    fis p q = ∑ m ∈ s, mfac m * p.coeff m * q.coeff m
  X_mul : ∀ (i : ι) (p q : MP ι), fis (X i * p) q = fis p (pderiv i q)
  euler : ∀ (K : ℕ) (p q : MP ι), p.IsHomogeneous K →
    (K : ℝ) * fis p q = ∑ i, fis (pderiv i p) (pderiv i q)
  orth_deg : ∀ (K K' : ℕ) (p q : MP ι), p.IsHomogeneous K → q.IsHomogeneous K' → K ≠ K' → fis p q = 0
  lin_lin : ∀ (A B : Matrix ι ι ℝ) (p : MP ι), lin A (lin B p) = lin (B * A) p
  lin_one : ∀ p : MP ι, lin 1 p = p
  lin_hom : ∀ (A : Matrix ι ι ℝ) (K : ℕ) (p : MP ι), p.IsHomogeneous K → (lin A p).IsHomogeneous K
  lin_adj : ∀ (A : Matrix ι ι ℝ) (p q : MP ι), fis (lin A p) q = fis p (lin Aᵀ q)
  dv_lin : ∀ (A : Matrix ι ι ℝ) (u : ι → ℝ) (p : MP ι), dv u (lin A p) = lin A (dv (A *ᵥ u) p)
  dv_single : ∀ (i : ι) (p : MP ι), dv (Pi.single i 1) p = pderiv i p
  dv_comm : ∀ (u u' : ι → ℝ) (p : MP ι), dv u (dv u' p) = dv u' (dv u p)
  dv_hom : ∀ (u : ι → ℝ) (K : ℕ) (p : MP ι), p.IsHomogeneous K → (dv u p).IsHomogeneous (K - 1)
  dv_hom_zero : ∀ (u : ι → ℝ) (p : MP ι), p.IsHomogeneous 0 → dv u p = 0
  dv_on : ∀ (u : ι → ℝ) (S : Finset ι) (p : MP ι), On S p → On S (dv u p)
  lin_le : ∀ (A : Matrix ι ι ℝ) (s : ℝ) (K : ℕ) (p : MP ι), 0 ≤ s →
    (∀ v, sqn (A *ᵥ v) ≤ s ^ 2 * sqn v) → p.IsHomogeneous K →
    fis (lin A p) (lin A p) ≤ s ^ (2 * K) * fis p p
  dv_le : ∀ (u : ι → ℝ) (S : Finset ι) (K : ℕ) (p : MP ι), On S p → p.IsHomogeneous K →
    fis (dv u p) (dv u p) ≤ (∑ i ∈ S, u i ^ 2) * K * fis p p
  sum_rows : ∀ (U : Matrix ι ι ℝ) (K : ℕ) (p : MP ι), Uᵀ * U = 1 → p.IsHomogeneous K →
    ∑ a, fis (dv (U a) p) (dv (U a) p) = K * fis p p
  lin_proj : ∀ (S : Finset ι) (p : MP ι), On S p →
    lin (diagonal fun i => if i ∈ S then (1 : ℝ) else 0) p = p
  coeff_piP : ∀ (p : MP ι) (m : ι →₀ ℕ),
    (piP p).coeff m = if ∀ i, Even (m i) then p.coeff m else 0
  piP_hom : ∀ (K : ℕ) (p : MP ι), p.IsHomogeneous K → (piP p).IsHomogeneous K
  piP_sq : ∀ p : MP ι, fis (piP p) (piP p) = fis p (piP p)
  piP_le : ∀ p : MP ι, fis (piP p) (piP p) ≤ fis p p
  cp_hom : ∀ (S : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ), (cp S K a).IsHomogeneous K
  cp_on : ∀ (S : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ), On S (cp S K a)
  fis_cp : ∀ (S S' : Finset ι) (K : ℕ) (a a' : (ι → ℕ) → ℝ),
    fis (cp S K a) (cp S' K a') = ∑ m ∈ piAntidiag S K ∩ piAntidiag S' K, a m * a' m
  cp_oc : ∀ (S : Finset ι) (K : ℕ) (p : MP ι), On S p → p.IsHomogeneous K → cp S K (oc p) = p

structure WickS (ι : Type) [Fintype ι] [DecidableEq ι] : Prop where
  add : ∀ (p q : MP ι) (x : ι → ℝ), wick (p + q) x = wick p x + wick q x
  smul : ∀ (c : ℝ) (p : MP ι) (x : ι → ℝ), wick (c • p) x = c * wick p x
  sub : ∀ (p q : MP ι) (x : ι → ℝ), wick (p - q) x = wick p x - wick q x
  sum : ∀ {α : Type} (s : Finset α) (f : α → MP ι) (x : ι → ℝ),
    wick (∑ a ∈ s, f a) x = ∑ a ∈ s, wick (f a) x
  lin : ∀ (O : Matrix ι ι ℝ) (p : MP ι) (x : ι → ℝ), O * Oᵀ = 1 → wick (lin O p) x = wick p (O *ᵥ x)
  transl : ∀ (v : ι → ℝ) (p : MP ι) (x : ι → ℝ), wick (transl v p) x = wick p (x + v)
  cp : ∀ (S : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ), wick (cp S K a) = chaos S K a
  pi_rot : ∀ (U : Matrix ι ι ℝ) (p : MP ι), Uᵀ * U = 1 →
    Pi (rot U (wick p)) = wick (piP (LawG.lin Uᵀ p))
  cont : ∀ p : MP ι, Continuous (wick p)
  memLp : ∀ (p : MP ι) (r : ℝ≥0), MemLp (wick p) r (gaussian ι)
  inner : ∀ p q : MP ι, ∫ x, wick p x * wick q x ∂(gaussian ι) = fis p q
  rot_inv : ∀ O : Matrix ι ι ℝ, O * Oᵀ = 1 → MeasurePreserving (fun x : ι → ℝ => O *ᵥ x) (gaussian ι) (gaussian ι)
  flip_inv : ∀ ε : ι → Bool, MeasurePreserving (Graupel.Rejection.Abstract.flip ε) (gaussian ι) (gaussian ι)
  contract : ∀ (U : Matrix ι ι ℝ) (g : (ι → ℝ) → ℝ), Uᵀ * U = 1 → MemLp g 2 (gaussian ι) →
    MemLp (Pi (rot U g)) 2 (gaussian ι) ∧ ∫ y, Pi (rot U g) y ^ 2 ∂(gaussian ι) ≤ ∫ x, g x ^ 2 ∂(gaussian ι)

noncomputable def FP (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r K : ℕ) : MP ι :=
  piP (lin Uᵀ (∑ S ∈ powersetCard r (univ : Finset ι), cp S K (dS d S)))

noncomputable def GK (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (K : ℕ) (y : ι → ℝ) : ℝ :=
  ∑ r ∈ Icc 1 (Fintype.card ι), FrK d U r K y

structure L2S (ι : Type) [Fintype ι] [DecidableEq ι] : Prop where
  FrK_eq : ∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r K : ℕ), Uᵀ * U = 1 → FrK d U r K = wick (FP d U r K)
  FP_hom : ∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r K : ℕ), (FP d U r K).IsHomogeneous K
  nsq_dS : ∀ (d : ℕ → ℝ) (S : Finset ι) (K : ℕ), nsq S K (dS d S) = aRK d S.card K
  poly : ∀ (U : Matrix ι ι ℝ) (S : Finset ι) (K : ℕ) (p : MP ι), Uᵀ * U = 1 → On S p →
    p.IsHomogeneous K → fis (piP (lin Uᵀ p)) (piP (lin Uᵀ p)) ≤ fis p p * betaS U S K
  one : ∀ (U : Matrix ι ι ℝ) (S : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ), Uᵀ * U = 1 →
    ∫ y, Pi (rot U (chaos S K a)) y ^ 2 ∂(gaussian ι) ≤ nsq S K a * betaS U S K
  main : ∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r K : ℕ) (β : ℝ), d 0 = 0 → Uᵀ * U = 1 → 0 ≤ β →
    (∀ S : Finset ι, S.card = r → betaS U S K ≤ β) →
    ∫ y, FrK d U r K y ^ 2 ∂(gaussian ι) ≤
      (Fintype.card ι).choose r * aRK d r K * min 1 ((Fintype.card ι).choose r * β)
  group : ∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (R : Finset ℕ) (K : ℕ), d 0 = 0 → Uᵀ * U = 1 →
    ∫ y, (∑ r ∈ R, FrK d U r K y) ^ 2 ∂(gaussian ι) ≤ ∑ r ∈ R, (Fintype.card ι).choose r * aRK d r K
  orth : ∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r r' K K' : ℕ), Uᵀ * U = 1 → K ≠ K' →
    ∫ y, FrK d U r K y * FrK d U r' K' y ∂(gaussian ι) = 0
  gen : ∀ (d : ℕ → ℝ) (r : ℕ) (z X : ℝ) (Ks : Finset ℕ), 0 ≤ z →
    (∀ n, ∑ k ∈ range n, d k ^ 2 * z ^ k ≤ X) → ∑ K ∈ Ks, aRK d r K * z ^ K ≤ X ^ r

structure Exp1 (f : ℝ → ℝ) (c : ℕ → ℝ) : Prop where
  meas : Measurable f
  memLp : MemLp f 2 gaussian₁
  c0 : c 0 = 1
  coef : ∀ k, ∫ x, f x * h' k x ∂gaussian₁ = c k
  parseval : HasSum (fun k => c k ^ 2) (∫ x, f x ^ 2 ∂gaussian₁)

structure ExpS (ι : Type) [Fintype ι] [DecidableEq ι] : Prop where
  l2 : ∀ (f : ℝ → ℝ) (c : ℕ → ℝ) (U : Matrix ι ι ℝ) (K0 : ℕ), Exp1 f c → Uᵀ * U = 1 →
    MemLp (Pi (rot U fun x => ∏ i, f (x i))) 2 (gaussian ι) ∧
    HasSum (fun j => ∫ y, GK (fun k => if k = 0 then 0 else c k) U (K0 + j) y ^ 2 ∂(gaussian ι))
      (∫ y, (Pi (rot U fun x => ∏ i, f (x i)) y - 1
        - ∑ K ∈ range K0, GK (fun k => if k = 0 then 0 else c k) U K y) ^ 2 ∂(gaussian ι))
  shifted : ∀ (f : ℝ → ℝ) (c : ℕ → ℝ) (U : Matrix ι ι ℝ) (K0 : ℕ) (v : ι → ℝ) (N : ℕ → ℝ) (T : ℝ),
    Exp1 f c → Uᵀ * U = 1 → (∀ j, 0 ≤ N j) →
    (∀ j, ∫ y, GK (fun k => if k = 0 then 0 else c k) U (K0 + j) (y - v) ^ 2 ∂(gaussian ι) ≤ N j ^ 2) →
    (∀ n, ∑ j ∈ range n, N j ≤ T) →
    MemLp (fun y => Pi (rot U fun x => ∏ i, f (x i)) (y - v)) 2 (gaussian ι) ∧
    ∫ y, (Pi (rot U fun x => ∏ i, f (x i)) (y - v) - 1
        - ∑ K ∈ range K0, GK (fun k => if k = 0 then 0 else c k) U K (y - v)) ^ 2 ∂(gaussian ι) ≤ T ^ 2

def EvenBound (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℕ) (k2 : ℕ → ℝ) (M : ℕ) : Prop :=
  ∀ (s : Finset (ι → ℕ)) (a : (ι → ℕ) → ℝ), (∀ m ∈ s, ∀ i, m i ≤ M) →
    nrm (gaussian ι) p (fun y => ∑ m ∈ s, a m * Hm (fun i => 2 * m i) y) ^ 2 ≤
      ∑ m ∈ s, a m ^ 2 * ∏ i, k2 (m i)

def NelsonB (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℕ) : Prop :=
  ∀ (K : ℕ) (a : (ι → ℕ) → ℝ), nrm (gaussian ι) p (chaos univ K a) ^ 2 ≤ ((p : ℝ) - 1) ^ K * nsq univ K a

def ExpDom (q : ℝ) (k2 E : ℕ → ℝ) (J : ℕ) : Prop :=
  1 ≤ E 0 ∧ (∀ D, 0 ≤ E D) ∧ ∀ D, 1 ≤ D → D ≤ J →
    q * ∑ m ∈ Icc 2 D, (m : ℝ) * k2 m / ((2 * m)! : ℝ) * E (D - m) ≤ D * E D

noncomputable def B4 (ρ : ℝ) (k2 β E : ℕ → ℝ) (J : ℕ) : ℝ :=
  ∑ D ∈ range (J + 1), k2 1 ^ (J - D) * ((2 * J).descFactorial (2 * D) : ℝ) * β (2 * (J - D))
    * ρ ^ (2 * D) * E D

structure L4S (ι : Type) [Fintype ι] [DecidableEq ι] : Prop where
  one : ∀ (U : Matrix ι ι ℝ) (S : Finset ι) (J p M : ℕ) (k2 β E : ℕ → ℝ) (a : (ι → ℕ) → ℝ),
    Flat U → S.Nonempty → J ≤ M → k2 0 = 1 → (∀ m, 0 ≤ k2 m) → EvenBound ι p k2 M →
    (∀ j, j ≤ J → betaS U S (2 * j) ≤ β (2 * j)) →
    ExpDom ((Fintype.card ι : ℝ) / S.card) k2 E J →
    nrm (gaussian ι) p (Pi (rot U (chaos S (2 * J) a))) ^ 2 ≤
      nsq S (2 * J) a * B4 ((S.card : ℝ) / Fintype.card ι) k2 β E J
  main : ∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r J p M : ℕ) (k2 β E : ℕ → ℝ),
    Flat U → 1 ≤ r → 1 ≤ p → J ≤ M → k2 0 = 1 → (∀ m, 0 ≤ k2 m) → EvenBound ι p k2 M →
    (∀ S : Finset ι, S.card = r → ∀ j, j ≤ J → betaS U S (2 * j) ≤ β (2 * j)) →
    ExpDom ((Fintype.card ι : ℝ) / r) k2 E J →
    nrm (gaussian ι) p (FrK d U r (2 * J)) ≤
      (Fintype.card ι).choose r * √(aRK d r (2 * J) * B4 ((r : ℝ) / Fintype.card ι) k2 β E J)
  nelson : ∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (R : Finset ℕ) (K p : ℕ), Uᵀ * U = 1 → NelsonB ι p →
    nrm (gaussian ι) p (fun y => ∑ r ∈ R, FrK d U r K y) ^ 2 ≤
      ((p : ℝ) - 1) ^ K * ∫ y, (∑ r ∈ R, FrK d U r K y) ^ 2 ∂(gaussian ι)
  odd : ∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r K : ℕ), Uᵀ * U = 1 → Odd K → FrK d U r K = 0

structure L6S (ι : Type) [Fintype ι] [DecidableEq ι] : Prop where
  shift : ∀ (p : MP ι) (K : ℕ) (v : ι → ℝ), p.IsHomogeneous K →
    ∫ y, wick p (y - v) ^ 2 ∂(gaussian ι) ≤
      min (Real.exp (sqn v * K)) (Real.exp (2 * √(sqn v * K))) * fis p p
  diff : ∀ (p : MP ι) (K : ℕ) (v : ι → ℝ), p.IsHomogeneous K →
    ∫ y, (wick p (y - v) - wick p y) ^ 2 ∂(gaussian ι) ≤
      min (Real.exp (sqn v * K)) (Real.exp (2 * √(sqn v * K))) * fis (dv v p) (dv v p)
  grad : ∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (k : ℕ) (v : ι → ℝ), Flat U →
    fis (dv v (FP d U 1 k)) (dv v (FP d U 1 k)) =
      sqn v * (k / Fintype.card ι) * fis (FP d U 1 k) (FP d U 1 k)
  main : ∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (k : ℕ) (v : ι → ℝ), Flat U →
    ∫ y, (FrK d U 1 k (y - v) - FrK d U 1 k y) ^ 2 ∂(gaussian ι) ≤
      sqn v * (k / Fintype.card ι) *
        min (Real.exp (sqn v * k)) (Real.exp (2 * √(sqn v * k))) * ∫ y, FrK d U 1 k y ^ 2 ∂(gaussian ι)
  group : ∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (R : Finset ℕ) (K : ℕ) (v : ι → ℝ), Uᵀ * U = 1 →
    ∫ y, (∑ r ∈ R, FrK d U r K (y - v)) ^ 2 ∂(gaussian ι) ≤
      min (Real.exp (sqn v * K)) (Real.exp (2 * √(sqn v * K))) *
        ∫ y, (∑ r ∈ R, FrK d U r K y) ^ 2 ∂(gaussian ι)
  mass : ∀ (B : Set (ι → ℝ)) (v : ι → ℝ) (x : ℝ), MeasurableSet B → 0 ≤ x →
    (gaussian ι).real {y | y - v ∈ B} ≤
             Real.exp (√(sqn v) * √(2 * x) + sqn v / 2) * (gaussian ι).real B + Real.exp (-x)

end Mldsa.LawG
