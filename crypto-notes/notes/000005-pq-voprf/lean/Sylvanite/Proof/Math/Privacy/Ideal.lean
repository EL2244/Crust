import Sylvanite.Spec.Math.Privacy.Ideal
import Sylvanite.Proof.Math.Privacy.View
import Sylvanite.Spec.Games
/-!
# Conditions on keys, samplers and the projection under which privacy of one attempt is stated
-/

namespace Sylvanite.Privacy

open scoped ENNReal BigOperators
open Matrix Params Math.Projection

/-- What privacy of one attempt uses of a key witness: squared operator bounds a₁, a₂ and squared Frobenius
bounds Φ₁, Φ₂ (sums of ‖entry‖² over the ring matrix) for (P_r; P_u) t and for K t. -/
structure KeyBounds {P : Params} (w : P.PkWit) (a₁ a₂ Φ₁ Φ₂ : ℝ) : Prop where
  nonneg₁ : 0 ≤ a₁
  nonneg₂ : 0 ≤ a₂
  op₁ : ∀ a, (Neg.nsqV (w.Pr *ᵥ (P.tz • a)) : ℝ) + Neg.nsqV (w.Pu *ᵥ (P.tz • a)) ≤ a₁ * Neg.nsqV a
  op₂ : ∀ a, (Neg.nsqV (w.K *ᵥ (P.tz • a)) : ℝ) ≤ a₂ * Neg.nsqV a
  frob₁ : ∑ i, ∑ c, (Neg.nsq (P.tz * w.Pr i c) : ℝ) + ∑ i, ∑ c, (Neg.nsq (P.tz * w.Pu i c) : ℝ) ≤ Φ₁
  frob₂ : ∑ i, ∑ c, (Neg.nsq (P.tz * w.K i c) : ℝ) ≤ Φ₂

/-- Integer coordinates of the noise (w, r, e₀). -/
noncomputable def coordN (P : Params) :
    Noise P ≃+ (Idx P (Fin P.m) ⊕ Idx P (Fin P.n) ⊕ Idx P (Fin P.n) → ℤ) :=
  coordProd (coeffs P _) (coordProd (coeffs P _) (coeffs P _))

/-- Widths of the noise (w, r, e₀). -/
def widthN (P : Params) (sr sw : ℝ) : Idx P (Fin P.m) ⊕ Idx P (Fin P.n) ⊕ Idx P (Fin P.n) → ℝ :=
  Sum.elim (fun _ => sw) (Sum.elim (fun _ => sr) fun _ => sr)

variable (S : Suite)

/-- The suite's samplers are close to discrete Gaussians. The centre of β's Gaussian follows a law
`ctr` that does not depend on the slot values. -/
structure Samplers (sβ sr sw : ℝ) (ctr : PMF (Idx S.P S.P.Col → ℝ)) (εw εβ εr : ℝ≥0∞) : Prop where
  w : Close εw S.Dw (gaussOn (coeffs S.P _) fun _ => sw)
  β : ∀ μ, Close εβ (S.Dβ μ) (idealβ S.P sβ ctr μ)
  r : Close εr S.Dr (gaussOn (coeffs S.P _) fun _ => sr)
  e : Close εr S.De (gaussOn (coeffs S.P _) fun _ => sr)

/-- The proof's challenge gives two Bin_1 matrices, its mask two integer vectors, and what it
reveals is a function of the two masked projections modulo q. -/
structure ProjForm (X : S.cl.Sim) (J J' : Type) [Fintype J] [DecidableEq J] [Fintype J']
    [DecidableEq J'] where
  Ω : Type
  [fin : Fintype Ω]
  [ne : Nonempty Ω]
  e : Ω → ℤ
  bin : IsBin1 e
  R : X.Chal → Matrix J (Idx S.P (Row S.P)) ℤ
  R' : X.Chal → Matrix J' (Idx S.P (Fin S.P.m)) ℤ
  law : X.Dchal.map R = binMat e J _
  law' : X.Dchal.map R' = binMat e J' _
  y : S.cl.Mask → (J → ℤ) × (J' → ℤ)
  φ : ClSt S.H → S.P.FullKey → X.Chal → (J → ZMod S.P.q) → (J' → ZMod S.P.q) → X.Z
  proj : ∀ st K w m ρ, X.proj st K w m ρ = φ st K ρ
    (projQ (R ρ) (xiQ K st.h st.ct w) (y m).1) (projQ (R' ρ) (whQ K st.ct w) (y m).2)
attribute [instance] ProjForm.fin ProjForm.ne

/-- Two independent Gaussian masks. -/
noncomputable def idealMask (J J' : Type) [Fintype J] [Fintype J'] (sy sy' : ℝ) :
    PMF ((J → ℤ) × (J' → ℤ)) :=
  (dGaussVec (fun _ => sy) 0).bind fun y => (dGaussVec (fun _ => sy') 0).map (y, ·)

open Classical in
/-- `Suite.encCoins` with exact Gaussians for w, β, r and e₀. -/
noncomputable def idealCoins (sβ sr sw : ℝ) (ctr : PMF (Idx S.P S.P.Col → ℝ))
    (h : Fin S.P.e → S.P.F) (xs : S.P.Slot → Option S.P.F) : PMF (Option S.Enc) :=
  (gaussOn (coeffs S.P _) fun _ => sw).bind fun w =>
  if ∃ j, S.P.slots w j = 0 then PMF.pure none else
  ctr.bind fun δ => ((tagged h).gauss sβ δ (S.muOf xs (S.P.slots w))).bind fun x =>
  (gaussOn (coeffs S.P _) fun _ => sr).bind fun r =>
  (gaussOn (coeffs S.P _) fun _ => sr).bind fun e₀ =>
  S.Dmask.map fun m => some ⟨w, blocks h x, r, e₀, m⟩

variable {S}

theorem encCoins_close {sβ sr sw : ℝ} {ctr} {εw εβ εr : ℝ≥0∞}
    (hS : Samplers S sβ sr sw ctr εw εβ εr) (hβ : 0 < sβ) (h xs) :
    Close (εw + (εβ + (εr + εr))) (S.encCoins h xs) (idealCoins S sβ sr sw ctr h xs) := by
  refine hS.w.bind fun w => ?_
  split_ifs
  · exact Close.refl _ _
  · have := (hS.β fun b j => S.P.mult h b * S.muOf xs (S.P.slots w) j).bind fun β =>
      hS.r.bind fun r => hS.e.bind_same fun e₀ =>
        S.Dmask.map fun m => some (⟨w, β, r, e₀, m⟩ : S.Enc)
    simp only [idealβ, ← tagged_gauss h hβ, PMF.bind_bind, PMF.bind_map] at this
    exact this

end Sylvanite.Privacy
