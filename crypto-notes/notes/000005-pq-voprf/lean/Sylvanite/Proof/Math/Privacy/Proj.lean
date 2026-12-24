import Sylvanite.Proof.Math.Privacy.Core
import Sylvanite.Proof.Math.Privacy.Tail

/-!
# Privacy of one attempt with the two masked projections

The observer sees v = ν + A β, a fresh challenge ρ that gives two Bin_1 matrices R, R', and R ξ + y, R' ξ' + y', where
ξ = f v + M β and ξ' = f' v + M' β depend on β only through M β and M' β.
-/

namespace Sylvanite.Privacy

open scoped ENNReal BigOperators
open Matrix Math.Projection

/-- All coins of one attempt. -/
structure Coins (G B Ch J J' : Type) where
  ν : G
  β : B
  y : J → ℤ
  y' : J' → ℤ
  ρ : Ch

/-- What the observer sees of one attempt, before any function of it is applied. -/
structure Seen (G Ch J J' : Type) where
  v : G
  ρ : Ch
  z : J → ℤ
  z' : J' → ℤ

/-- An operator bound s2 and a Frobenius bound F2, both squared, for M : ℤ^D → ℤ^X. -/
structure Bounded {D X : Type} [Fintype D] [DecidableEq D] [Fintype X]
    (M : (D → ℤ) →+ (X → ℤ)) (s2 F2 : ℝ) : Prop where
  nonneg : 0 ≤ s2
  op : ∀ n, sqNorm (M n) ≤ s2 * sqNorm n
  frob : ∑ j, sqNorm (M (Pi.single j 1)) ≤ F2

/-- Reordering the columns leaves the law of a Bin_1 matrix unchanged. -/
theorem binMat_submatrix {Ω J X X' : Type} [Fintype Ω] [Nonempty Ω] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (e : Ω → ℤ) (σ : X' ≃ X) :
    (binMat e J X).map (fun R => R.submatrix id σ) = binMat e J X' := by
  let E : (J → X → Ω) ≃ (J → X' → Ω) := (Equiv.refl J).arrowCongr (σ.symm.arrowCongr (Equiv.refl Ω))
  have : (PMF.uniformOfFintype (J → X → Ω)).map E = PMF.uniformOfFintype (J → X' → Ω) := by
    ext r; rw [map_equiv_apply]; simp [Fintype.card_congr σ]
  rw [binMat, binMat, ← this, PMF.map_comp, PMF.map_comp]; rfl

section
variable {B Φ D G I Γ X X' J J' Ω Ch : Type} [AddCommGroup B] [AddCommGroup Φ] [AddCommGroup G]
  [AddCommGroup Γ] [Fintype D] [DecidableEq D] [Fintype I] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
  [Fintype Ω] [Nonempty Ω]
  (C : Coset B Φ D) (coord : G ≃+ (I → ℤ)) (s : I → ℝ) (sβ sy sy' : ℝ) (ctr : PMF (D → ℝ))
  (γ : G →+ Γ) (Dc : PMF Ch) (R : Ch → Matrix J X ℤ) (R' : Ch → Matrix J' X' ℤ)

/-- One attempt's coins. The centre δ of the coset Gaussian is drawn from any law `ctr`. -/
noncomputable def attempt (Λ : Γ → Φ) : PMF (Coins G B Ch J J') :=
  ctr.bind fun δ => (coins C coord s sβ δ γ Λ).bind fun ω =>
  (dGaussVec (fun _ => sy) 0).bind fun y => (dGaussVec (fun _ => sy') 0).bind fun y' =>
  Dc.map fun ρ => ⟨ω.1, ω.2, y, y', ρ⟩

/-- The observer's part of the coins. -/
def seen (A : B →+ G) (M : B →+ (X → ℤ)) (M' : B →+ (X' → ℤ)) (f : G → X → ℤ) (f' : G → X' → ℤ)
    (c : Coins G B Ch J J') : Seen G Ch J J' :=
  ⟨c.ν + A c.β, c.ρ, R c.ρ *ᵥ (f (c.ν + A c.β) + M c.β) + c.y,
    R' c.ρ *ᵥ (f' (c.ν + A c.β) + M' c.β) + c.y'⟩

/-- The shift of (ν, y, y') caused by β, for fixed R, R'. -/
def shift (A : B →+ G) (M : B →+ (X → ℤ)) (M' : B →+ (X' → ℤ)) (R : Matrix J X ℤ)
    (R' : Matrix J' X' ℤ) : B →+ G × (J → ℤ) × (J' → ℤ) :=
  A.prod ((R.mulVecLin.toAddMonoidHom.comp M).prod (R'.mulVecLin.toAddMonoidHom.comp M'))

variable {C coord s sβ sy sy' ctr γ Dc R R'}

omit [DecidableEq D] [DecidableEq X] [DecidableEq X'] [DecidableEq J] [DecidableEq J'] in
theorem attempt_seen (hs : ∀ i, 0 < s i) (hy : 0 < sy) (hy' : 0 < sy')
    (A : B →+ G) (M : B →+ (X → ℤ)) (M' : B →+ (X' → ℤ)) (f : G → X → ℤ) (f' : G → X' → ℤ)
    (Λ : Γ → Φ) :
    (attempt C coord s sβ sy sy' ctr γ Dc Λ).map (seen R R' A M M' f f') =
      Dc.bind fun ρ => ctr.bind fun δ =>
        (view C (coordProd coord (coordProd (AddEquiv.refl _) (AddEquiv.refl _)))
          (Sum.elim s (Sum.elim (fun _ => sy) fun _ => sy')) sβ δ
          (γ.comp (AddMonoidHom.fst _ _)) (shift A M M' (R ρ) (R' ρ)) Λ).map
          fun w => ⟨w.1, ρ, R ρ *ᵥ f w.1 + w.2.1, R' ρ *ᵥ f' w.1 + w.2.2⟩ := by
  have h2 : ∀ i, 0 < Sum.elim (fun _ : J => sy) (fun _ : J' => sy') i := by
    rintro (i | i) <;> simpa
  simp only [attempt, view, coins, gaussOn_prod _ _ hs h2,
    gaussOn_prod _ _ (fun _ : J => hy) (fun _ : J' => hy'), gaussOn_refl]
  simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
  simp only [PMF.bind_comm _ Dc]
  congr 1; funext ρ
  congr 1; funext δ
  congr 1; funext ν
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_fst]
  rw [PMF.bind_comm]
  congr 1; funext y
  rw [PMF.bind_comm]
  congr 1; funext y'
  congr 1; funext β
  simp [seen, shift, mulVec_add, add_comm, add_left_comm]

/-- Privacy of one attempt, abstract form. a bounds the budget spent on A; u2 and u2' are the
squared operator norms allowed for R M T and R' M' T. -/
theorem attempt_close {e : Ω → ℤ} (he : IsBin1 e) (hR : Dc.map R = binMat e J X)
    (hR' : Dc.map R' = binMat e J' X') (hs : ∀ i, 0 < s i) (hβ : 0 < sβ) (hy : 0 < sy)
    (hy' : 0 < sy') {η : ℝ} (hη : 0 < η) (hε : eps1 η ≤ 1)
    {A : B →+ G} {M : B →+ (X → ℤ)} {M' : B →+ (X' → ℤ)} (f : G → X → ℤ) (f' : G → X' → ℤ)
    {a s2 F2 u2 s2' F2' u2' : ℝ}
    (hAa : ∀ n, ∑ i, (coord (A (C.T n)) i : ℝ) ^ 2 / s i ^ 2 ≤ a * sqNorm n)
    (hM : Bounded (M.comp C.T) s2 F2) (hM' : Bounded (M'.comp C.T) s2' F2')
    (hu : 0 < u2) (hu' : 0 < u2')
    (budget : 1 / sβ ^ 2 + a + u2 / sy ^ 2 + u2' / sy' ^ 2 ≤ 1 / η ^ 2)
    {κ : Φ → Γ} (hA : ∀ β, γ (A β) = κ (C.π β)) {Λ Λ' : Γ → Φ}
    (hΛ : Function.Bijective fun g => g + κ (Λ g))
    (hΛ' : Function.Bijective fun g => g + κ (Λ' g)) (k k' : ℕ) :
    Close (ENNReal.ofReal (4 * Fintype.card D * eps1 η) +
        (ENNReal.ofReal (binTail (Fintype.card J) k F2 s2 u2) +
        ENNReal.ofReal (binTail (Fintype.card J') k' F2' s2' u2')))
      ((attempt C coord s sβ sy sy' ctr γ Dc Λ).map (seen R R' A M M' f f'))
      ((attempt C coord s sβ sy sy' ctr γ Dc Λ').map (seen R R' A M M' f f')) := by
  rw [attempt_seen hs hy hy', attempt_seen hs hy hy']
  have t1 := binMat_tail_int (J := J) he (M.comp C.T) hM.nonneg hM.op hM.frob hu k
  have t2 := binMat_tail_int (J := J') he (M'.comp C.T) hM'.nonneg hM'.op hM'.frob hu' k'
  rw [← hR, Pr_map] at t1
  rw [← hR', Pr_map] at t2
  refine Close.bind_of_bad _ ((Pr_or _ _ _).trans (add_le_add t1 t2)) fun ρ hρ => ?_
  refine Close.bind_left fun δ _ => Close.map ?_ _
  refine view_close (by rintro (i | i | i) <;> simp [*]) hβ hη hε (fun n => ?_)
    (κ := κ) (fun β => by simpa [shift] using hA β) hΛ hΛ'
  push Not at hρ
  have h1 := hρ.1 n; have h2 := hρ.2 n; have h3 := hAa n
  have h0 : 0 ≤ sqNorm n := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e1 : ∑ j, (((R ρ *ᵥ M (C.T n)) j : ℤ) : ℝ) ^ 2 / sy ^ 2 ≤ u2 / sy ^ 2 * sqNorm n := by
    rw [← Finset.sum_div, div_mul_eq_mul_div]; gcongr; exact h1
  have e2 : ∑ j, (((R' ρ *ᵥ M' (C.T n)) j : ℤ) : ℝ) ^ 2 / sy' ^ 2 ≤ u2' / sy' ^ 2 * sqNorm n := by
    rw [← Finset.sum_div, div_mul_eq_mul_div]; gcongr; exact h2
  have e3 := mul_le_mul_of_nonneg_right budget h0
  simp only [Fintype.sum_sum_type, coordProd, shift, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    Sum.elim_inl, Sum.elim_inr, AddMonoidHom.prod_apply, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, mulVecLin_apply, AddEquiv.refl_apply]
  rw [div_eq_mul_one_div (sqNorm n), div_eq_mul_one_div (sqNorm n)]
  linarith

end

end Sylvanite.Privacy
