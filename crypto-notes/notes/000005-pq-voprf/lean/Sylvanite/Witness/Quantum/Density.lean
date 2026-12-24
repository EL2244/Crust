import Sylvanite.Witness.Quantum.SanityPower
import Sylvanite.Spec.Final.QClaims
/-!
The semantics of `qfixed` (unit vectors, Born sampling, renormalising) is that of density operators: an instrument acts as
ρ ↦ K ρ Kᴴ, a query as ρ ↦ U ρ Uᴴ, and the weight of a leaf is the trace.
-/
open ENNReal Matrix
namespace Sylvanite.Witness.Density
open Sylvanite Sylvanite.Quantum Sylvanite.Final
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Nonempty (R q)] {M : Reg Q} {α : Type}

/-- The matrix of the unitary |w⟩ ↦ |e w⟩. -/
def U {W : Type} [DecidableEq W] (e : Equiv.Perm W) : Matrix W W ℂ := Matrix.of fun v w => if v = e w then 1 else 0

noncomputable def dens (H : ∀ q, R q) (f : α → ℝ≥0∞) : Prog R M Q R α → Matrix M.W M.W ℂ → ℝ≥0∞
  | .pure a, ρ => ENNReal.ofReal (trace ρ).re * f a
  | .query (.inl (.act I)) k, ρ => ∑ i, dens H f (k i) (I.K i * ρ * (I.K i)ᴴ)
  | .query (.inl (.query q)) k, ρ => dens H f (k ()) (U (q.σ H) * ρ * (U (q.σ H))ᴴ)
  | .query (.inr y) k, ρ => dens H f (k (H y)) ρ
  | .sample p k, ρ => ∑' b, p b * dens H f (k b) ρ

def outer {W : Type} (φ : W → ℂ) : Matrix W W ℂ := vecMulVec φ (star φ)

theorem conj_outer {W : Type} [Fintype W] (K : Matrix W W ℂ) (φ : W → ℂ) :
    K * outer φ * Kᴴ = outer (K *ᵥ φ) := by
  simp only [outer, mul_vecMulVec, vecMulVec_mul, star_mulVec]

theorem outer_normalize {W : Type} [Fintype W] [DecidableEq W] (φ : W → ℂ) (ψ : Ket W) :
    outer φ = ((∑ w, ‖φ w‖ ^ 2 : ℝ) : ℂ) • outer (normalize φ ψ).1 := by
  by_cases h : ∑ w, ‖φ w‖ ^ 2 = 0
  · have : φ = 0 := funext fun w => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).1 h w (Finset.mem_univ w)
      simpa using this
    rw [h]; simp [this, outer]
  · have h0 : 0 ≤ ∑ w, ‖φ w‖ ^ 2 := by positivity
    have e' : (Quantum.normalize φ ψ).1 = fun w => φ w / (√(∑ w, ‖φ w‖ ^ 2) : ℝ) :=
      congrArg Subtype.val (dif_neg h)
    have h1 : ((√(∑ w, ‖φ w‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show √(∑ w, ‖φ w‖ ^ 2) ≠ 0 by rwa [ne_eq, Real.sqrt_eq_zero h0])
    have h2 : ((∑ w, ‖φ w‖ ^ 2 : ℝ) : ℂ) = ((√(∑ w, ‖φ w‖ ^ 2) : ℝ) : ℂ) * ((√(∑ w, ‖φ w‖ ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
    ext v w
    rw [e', h2]
    generalize (√(∑ w, ‖φ w‖ ^ 2) : ℝ) = r at h1
    simp [outer, vecMulVec_apply]
    field_simp

theorem U_mulVec {W : Type} [Fintype W] [DecidableEq W] (e : Equiv.Perm W) (ψ : Ket W) :
    U e *ᵥ ψ.1 = (ψ.perm e).1 := by
  funext v
  simp only [U, mulVec, dotProduct, of_apply, Ket.perm, ← Equiv.symm_apply_eq, ite_mul, one_mul, zero_mul]
  simp [eq_comm]

theorem run_fixed {β} (H : ∀ q, R q) (d : Comp Q R β) :
    d.run (fun q (u : Unit) => PMF.pure (H q, u)) () = (d.eval H).map (·, ()) := by
  induction d with
  | pure a => simp [Comp.run, PMF.pure_map]
  | query q k ih => simp [Comp.run, ih]
  | sample p k ih => simp [Comp.run, ih, PMF.map_bind]

/-- `qfixed` for any oracle type. -/
noncomputable def gfixed (H : ∀ q, R q) (M : Reg Q) (c : Op R M → ℕ) : Model Q R :=
  (fixed H).extend (E := Op R M) (RE := OpR) (fun e => step Comp.ask (.inl e)) M.init c

theorem main (H : ∀ q, R q) (co) (f : α → ℝ≥0∞) (c : Prog R M Q R α) (ψ : Ket M.W) (s : ℝ) (hs : 0 ≤ s) :
    dens H f c ((s : ℂ) • outer ψ.1) =
      ENNReal.ofReal s * Ex (c.run (gfixed H M co).step (ψ, ())) (fun o => f o.1) := by
  induction c generalizing ψ s with
  | pure a =>
    have : (trace (outer ψ.1)) = 1 := by
      have := congrArg (fun x : ℝ => (x : ℂ)) ψ.2
      simp only [outer, trace, diag, vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj']
      simpa using this
    simp [dens, Comp.run, ex_pure, this]
  | sample p k ih =>
    simp only [dens, Comp.run, ex_bind, ih _ ψ s hs]
    simp only [Ex, ← ENNReal.tsum_mul_left, mul_left_comm]
  | query x k ih =>
    rcases x with (I | q) | y
    · have st : (gfixed H M co).step (.inl (.act I)) (ψ, ()) = (I.born ψ).map fun o => (o.1, o.2, ()) := by
        show ((Comp.coin (I.born ψ)).run (fun q (u : Unit) => PMF.pure (H q, u)) ()).map _ = _
        rw [run_fixed, Comp.eval_coin]; erw [PMF.map_comp]; rfl
      simp only [dens, Comp.run]
      erw [st]
      erw [ex_bind, ex_map, Instr.born, ex_map]
      rw [Ex, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      erw [Matrix.mul_smul, Matrix.smul_mul, conj_outer, outer_normalize _ ψ, smul_smul, ← Complex.ofReal_mul,
        ih i _ _ (by positivity), PMF.ofFintype_apply, ENNReal.ofReal_mul hs, mul_assoc]
      rfl
    · obtain ⟨H', e, h'⟩ := eval_readAll_mem H M.D.toList
      have σ : q.σ H' = q.σ H := Equiv.ext fun w => q.reads _ _ w fun c hc =>
        h' c (Finset.mem_toList.2 (q.dom w c hc))
      have st : (gfixed H M co).step (.inl (.query q)) (ψ, ()) = PMF.pure ((), ψ.perm (q.σ H), ()) := by
        show (((fun H => ((), ψ.perm (q.σ H))) <$> readAll Comp.ask M.D.toList).run
          (fun q (u : Unit) => PMF.pure (H q, u)) ()).map _ = _
        rw [run_fixed, Comp.eval_map, e, PMF.pure_map, PMF.pure_map, σ]; erw [PMF.pure_map]; rfl
      simp only [dens, Comp.run]
      erw [st]
      erw [PMF.pure_bind, Matrix.mul_smul, Matrix.smul_mul, conj_outer, U_mulVec]
      exact ih () _ s hs
    · have st : (gfixed H M co).step (.inr y) (ψ, ()) = PMF.pure (H y, ψ, ()) := by
        show (PMF.pure (H y, ())).map _ = _
        erw [PMF.pure_map]; rfl
      simp only [dens, Comp.run]
      erw [st]
      erw [PMF.pure_bind]
      exact ih _ ψ s hs

/-- Under a fixed function: the model of the claims is the density-operator semantics. -/
theorem qfixed_dens (H : ∀ q, Bridge.RB Final.Bytes Block q) (M : Reg Final.Bytes) (f : α → ℝ≥0∞) (c : (Qrom M).Prog α) :
    Ex ((qfixed H M).run c) f = dens H f c (outer M.init.1) := by
  have := main H (Qrom M).cost f c M.init 1 zero_le_one
  simp only [Complex.ofReal_one, one_smul, ENNReal.ofReal_one, one_mul] at this
  rw [this]
  show Ex (((PMF.pure ()).map _).bind _) f = _
  erw [PMF.pure_map, PMF.pure_bind, ex_map]
  rfl

end Sylvanite.Witness.Density
