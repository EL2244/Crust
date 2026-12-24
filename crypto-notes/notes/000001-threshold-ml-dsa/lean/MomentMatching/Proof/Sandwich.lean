import MomentMatching.Proof.Tails
import MomentMatching.Proof.Weights
/-! # The masked sum between two continuous weights -/

section
open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory
set_option linter.unusedSectionVars false
namespace MomentMatching.Proof
variable {ι G κ κ' : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ']

theorem distP_relabel (e : κ ≃ κ') (Ab : (ι → ℤ) →+ G) (σ : ι → ℝ) (ψ : Rule) (θ' : κ → (ι → ℤ) → ℝ → ℝ)
    (w : κ → G) (Cs : ι → ℤ) :
    lawP Ab σ ψ (fun i => θ' (e.symm i)) (fun i => w (e.symm i)) Cs = lawP Ab σ ψ θ' w Cs := by
  unfold lawP
  congr 1
  funext Z
  rw [← (Equiv.arrowCongr e (Equiv.refl (ι → ℤ))).tsum_eq]
  refine tsum_congr fun r => ?_
  have hs : ∑ i : κ', (Equiv.arrowCongr e (Equiv.refl (ι → ℤ)) r) i = ∑ k, r k := by
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
    exact Equiv.sum_comp e.symm r
  have ha : (∀ i : κ', Ab ((Equiv.arrowCongr e (Equiv.refl (ι → ℤ)) r) i) = w (e.symm i)) ↔
      ∀ k, Ab (r k) = w k := by
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
    exact ⟨fun h k => by simpa using h (e k), fun h i => h _⟩
  have hp : ∏ i : κ', DG σ 0 ((Equiv.arrowCongr e (Equiv.refl (ι → ℤ)) r) i) *
      ENNReal.ofReal (acc ψ (θ' (e.symm i)) ((Equiv.arrowCongr e (Equiv.refl (ι → ℤ)) r) i)) =
      ∏ k, DG σ 0 (r k) * ENNReal.ofReal (acc ψ (θ' k) (r k)) := by
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
    exact Equiv.prod_comp e.symm (fun k => DG σ 0 (r k) * ENNReal.ofReal (acc ψ (θ' k) (r k)))
  rw [hs, hp]
  simp only [ha]

theorem relHyp_relabel (e : κ ≃ κ') {Ab : (ι → ℤ) →+ G} {σ : ι → ℝ} {ϖ ε B η : ℝ} {ψ : Rule}
    {E : Env ψ.ψ η} {C : Matrix ι ι ℤ} {x : κ → ι → ℝ} {s : ι → ℤ} {o : ι → ℝ}
    {θ' : κ → (ι → ℤ) → ℝ → ℝ} (h : Premises Ab σ ϖ ε B η ψ E C x s o θ') :
    Premises Ab σ ϖ ε B η ψ E C (fun i => x (e.symm i)) s o (fun i => θ' (e.symm i)) where
  surj := h.surj
  σ0 := h.σ0
  ϖ0 := h.ϖ0
  ϖ1 := h.ϖ1
  ε0 := h.ε0
  ε1 := h.ε1
  good := h.good
  B0 := h.B0
  h2 := by rw [← Fintype.card_congr e]; exact h.h2
  p0 := h.p0
  d0 := h.d0
  cls := fun i => h.cls _
  sum := by rw [Equiv.sum_comp e.symm x]; exact h.sum
  near := fun i => h.near _

omit [DecidableEq κ] [DecidableEq κ'] in
theorem piCongrLeft_apply' {X : Type} [MeasurableSpace X] (e : κ ≃ κ') (g : κ → X) (i : κ') :
    MeasurableEquiv.piCongrLeft (fun _ : κ' => X) e g i = g (e.symm i) := by
  conv_lhs => rw [← e.apply_symm_apply i]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : κ' => X) e g (e.symm i)

omit [DecidableEq κ] [DecidableEq κ'] in
theorem Fg_relabel (e : κ ≃ κ') (a : κ → ι → ℝ) (f : ℝ → ℝ) (Y : ι → ℝ) :
    Fg (fun i => a (e.symm i)) (prodE f) Y = Fg a (prodE f) Y := by
  let Φ := MeasurableEquiv.prodCongr (MeasurableEquiv.piCongrLeft (fun _ : κ' => ι → ℝ) e)
    (MeasurableEquiv.piCongrLeft (fun _ : κ' => ℝ) e)
  have hΦ : MeasurePreserving Φ (cpl ι κ) (cpl ι κ') := by
    unfold cpl Hermite.γ
    exact (measurePreserving_piCongrLeft (fun _ : κ' => Measure.pi fun _ : ι => γ1) e).prod
      (measurePreserving_piCongrLeft (fun _ : κ' => γ1) e)
  have hc : (Fintype.card κ' : ℝ) = Fintype.card κ := by rw [Fintype.card_congr e]
  unfold Fg
  rw [← hΦ.lintegral_comp_emb Φ.measurableEmbedding]
  refine lintegral_congr fun p => ?_
  have hu : ∀ i : κ', uOf (fun i => a (e.symm i)) Y (Φ p).1 (Φ p).2 i = uOf a Y p.1 p.2 (e.symm i) := by
    intro i
    have h1 : (Φ p).1 = MeasurableEquiv.piCongrLeft (fun _ : κ' => ι → ℝ) e p.1 := rfl
    have h2 : (Φ p).2 = MeasurableEquiv.piCongrLeft (fun _ : κ' => ℝ) e p.2 := rfl
    have hs : ∀ k, ∑ j, p.1 (e.symm j) k = ∑ j, p.1 j k := fun k => Equiv.sum_comp e.symm (fun j => p.1 j k)
    simp only [uOf, h1, h2, piCongrLeft_apply', hc, hs]
  simp only [prodE, hu]
  exact Equiv.prod_comp e.symm (fun k => ENNReal.ofReal (f (uOf a Y p.1 p.2 k)))

end MomentMatching.Proof
end

section
open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory
namespace MomentMatching.Proof

theorem sand_of_fin (hF : SandwichFin) : Sandwich := by
  intro ι G κ _ _ _ _ _ _ Ab σ ϖ ε B η ψ E C x s o θ' w hRH hh W Pl Ql a Y Z hZ
  have h2 := hRH.h2
  set n := Fintype.card κ - 1 with hn_def
  have hn : Fintype.card κ = n + 1 := by omega
  let e : κ ≃ Fin (n + 1) := (Fintype.equivFin κ).trans (finCongr hn)
  have hW : ∑ i, (fun i => w (e.symm i)) i + Ab (C *ᵥ s) = W := by
    simp only [W]; rw [Equiv.sum_comp e.symm w]
  have hZ' : Ab Z = ∑ i, (fun i => w (e.symm i)) i + Ab (C *ᵥ s) := by rw [hW]; exact hZ
  obtain ⟨hq, hlo, hup⟩ := hF n ι G Ab σ ϖ ε B η ψ E C (fun i => x (e.symm i)) s o (fun i => θ' (e.symm i))
    (fun i => w (e.symm i)) (relHyp_relabel e hRH) Z hZ'
  have hhh : ((n + 1 : ℕ) : ℝ) = (hh : ℝ) := by simp only [hh]; rw [hn]
  have hP : lawP Ab σ ψ (fun i => θ' (e.symm i)) (fun i => w (e.symm i)) (C *ᵥ s) = Pl :=
    distP_relabel e Ab σ ψ θ' w (C *ᵥ s)
  have hFm : Fg (fun i => aOf σ (cR C (x (e.symm i))) B) (prodE (Rf B (pr ψ.ψ) E.ψm)) =
      Fg a (prodE (Rf B (pr ψ.ψ) E.ψm)) := funext fun Y => Fg_relabel e a _ Y
  have hFp : Fg (fun i => aOf σ (cR C (x (e.symm i))) B) (prodE (Rf B (pr ψ.ψ) E.ψp)) =
      Fg a (prodE (Rf B (pr ψ.ψ) E.ψp)) := funext fun Y => Fg_relabel e a _ Y
  have hl : l1 (n + 1) ε B ψ E = l1 hh ε B ψ E := by simp only [hh]; rw [hn]
  rw [hW, hhh] at hq
  rw [hW, hhh, hP, hFm, hl] at hlo
  rw [hW, hhh, hP, hFp, hl] at hup
  exact ⟨hq, hlo, hup⟩

end MomentMatching.Proof
end

section
set_option linter.unusedSectionVars false
open scoped ENNReal BigOperators
namespace MomentMatching.Proof

theorem sand_up {W T rY Sc N F K c1 c2 Bb I L : ℝ≥0∞} (hK0 : K ≠ 0) (hKt : K ≠ ⊤) (hc20 : c2 ≠ 0)
    (hc2t : c2 ≠ ⊤) (hI0 : I ≠ 0) (hIt : I ≠ ⊤) (hB0 : Bb ≠ 0) (hBt : Bb ≠ ⊤)
    (hW : W ≤ K * (c1 * (N * F))) (hT : K * c2 ≤ T) (hrY : rY = I * N) (hSc : Sc ≤ Bb * I)
    (hc : c1 * Bb ≤ L * c2) : W * T⁻¹ ≤ L * F * (rY * Sc⁻¹) := by
  have h1 : W * T⁻¹ ≤ K * (c1 * (N * F)) * (K * c2)⁻¹ := by gcongr
  have h2 : K * (c1 * (N * F)) * (K * c2)⁻¹ = c1 * c2⁻¹ * (N * F) := by
    rw [ENNReal.mul_inv (Or.inl hK0) (Or.inl hKt)]
    calc K * (c1 * (N * F)) * (K⁻¹ * c2⁻¹) = (K * K⁻¹) * (c1 * c2⁻¹ * (N * F)) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hK0 hKt, one_mul]
  have h3 : L * F * (I * N * (Bb * I)⁻¹) ≤ L * F * (rY * Sc⁻¹) := by rw [hrY]; gcongr
  have h4 : L * F * (I * N * (Bb * I)⁻¹) = L * Bb⁻¹ * (N * F) := by
    rw [ENNReal.mul_inv (Or.inl hB0) (Or.inl hBt)]
    calc L * F * (I * N * (Bb⁻¹ * I⁻¹)) = (I * I⁻¹) * (L * Bb⁻¹ * (N * F)) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hI0 hIt, one_mul]
  have h5 : c1 * c2⁻¹ ≤ L * Bb⁻¹ := by
    rw [ENNReal.mul_inv_le_iff hc20 hc2t]
    calc c1 = c1 * Bb * Bb⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel hB0 hBt, mul_one]
      _ ≤ L * c2 * Bb⁻¹ := by gcongr
      _ = L * Bb⁻¹ * c2 := by ring
  calc W * T⁻¹ ≤ c1 * c2⁻¹ * (N * F) := h1.trans (le_of_eq h2)
    _ ≤ L * Bb⁻¹ * (N * F) := by gcongr
    _ = L * F * (I * N * (Bb * I)⁻¹) := h4.symm
    _ ≤ _ := h3

theorem sand_down {W T rY Sc N F K c1 c2 Aa I L : ℝ≥0∞} (hK0 : K ≠ 0) (hKt : K ≠ ⊤) (hc20 : c2 ≠ 0)
    (hc2t : c2 ≠ ⊤) (hI0 : I ≠ 0) (hIt : I ≠ ⊤) (hA0 : Aa ≠ 0) (hAt : Aa ≠ ⊤) (hN0 : N ≠ 0) (hNt : N ≠ ⊤)
    (hW : K * (c1 * (N * F)) ≤ W) (hT : T ≤ K * c2) (hrY : rY = I * N) (hSc : Aa * I ≤ Sc)
    (hc : c2 ≤ L * c1 * Aa) : F ≤ L * (W * T⁻¹ / (rY * Sc⁻¹)) := by
  have h1 : K * (c1 * (N * F)) * (K * c2)⁻¹ ≤ W * T⁻¹ := by gcongr
  have h2 : K * (c1 * (N * F)) * (K * c2)⁻¹ = c1 * c2⁻¹ * (N * F) := by
    rw [ENNReal.mul_inv (Or.inl hK0) (Or.inl hKt)]
    calc K * (c1 * (N * F)) * (K⁻¹ * c2⁻¹) = (K * K⁻¹) * (c1 * c2⁻¹ * (N * F)) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hK0 hKt, one_mul]
  have h3 : rY * Sc⁻¹ ≤ I * N * (Aa * I)⁻¹ := by rw [hrY]; gcongr
  have h4 : I * N * (Aa * I)⁻¹ = N * Aa⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl hA0) (Or.inl hAt)]
    calc I * N * (Aa⁻¹ * I⁻¹) = (I * I⁻¹) * (N * Aa⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hI0 hIt, one_mul]
  have hNA0 : N * Aa⁻¹ ≠ 0 := mul_ne_zero hN0 (ENNReal.inv_ne_zero.2 hAt)
  have hNAt : N * Aa⁻¹ ≠ ⊤ := ENNReal.mul_ne_top hNt (ENNReal.inv_ne_top.2 hA0)
  have h5 : c1 * c2⁻¹ * (N * F) / (N * Aa⁻¹) ≤ W * T⁻¹ / (rY * Sc⁻¹) := by
    calc c1 * c2⁻¹ * (N * F) / (N * Aa⁻¹) ≤ W * T⁻¹ / (N * Aa⁻¹) :=
          ENNReal.div_le_div_right (h2 ▸ h1) _
      _ ≤ W * T⁻¹ / (rY * Sc⁻¹) := ENNReal.div_le_div_left (h3.trans (le_of_eq h4)) _
  have h6 : c1 * c2⁻¹ * (N * F) / (N * Aa⁻¹) = c1 * Aa * c2⁻¹ * F := by
    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hN0) (Or.inl hNt), inv_inv]
    calc c1 * c2⁻¹ * (N * F) * (N⁻¹ * Aa) = (N * N⁻¹) * (c1 * Aa * c2⁻¹ * F) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hN0 hNt, one_mul]
  have h7 : 1 ≤ L * (c1 * Aa * c2⁻¹) := by
    calc (1 : ℝ≥0∞) = c2 * c2⁻¹ := (ENNReal.mul_inv_cancel hc20 hc2t).symm
      _ ≤ L * c1 * Aa * c2⁻¹ := by gcongr
      _ = L * (c1 * Aa * c2⁻¹) := by ring
  calc F = 1 * F := (one_mul F).symm
    _ ≤ L * (c1 * Aa * c2⁻¹) * F := by gcongr
    _ = L * (c1 * Aa * c2⁻¹ * F) := by ring
    _ ≤ _ := by rw [← h6]; gcongr

end MomentMatching.Proof
end

section
set_option linter.unusedSectionVars false
open scoped ENNReal BigOperators Classical Matrix NNReal
open MeasureTheory ProbabilityTheory Matrix
namespace MomentMatching.Proof
section
variable {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G]

theorem Fw_le {σ v : ι → ℝ} (hσ : ∀ k, 0 < σ k) {B η : ℝ} {ψ : Rule} (E : Env ψ.ψ η) {n : ℕ}
    {θ' : Fin (n + 1) → (ι → ℤ) → ℝ → ℝ} {i : Fin (n + 1)} (hN : NearS σ v B η (θ' i)) (r : ι → ℤ) :
    Kd σ * fS σ v B (fun t => ENNReal.ofReal (E.ψm t)) (cv r) ≤ Fw σ ψ θ' i r ∧
      Fw σ ψ θ' i r ≤ Kd σ * fS σ v B (fun t => ENNReal.ofReal (E.ψp t)) (cv r) := by
  unfold Fw fS
  rw [DG_eq hσ]
  have hb := acc_bounds E hN r
  constructor
  · calc Kd σ * (ENNReal.ofReal (Discrete.Nd σ (cv r)) * kS σ v B (fun t => ENNReal.ofReal (E.ψm t)) (cv r))
        = ENNReal.ofReal (Discrete.Nd σ (cv r)) * Kd σ * kS σ v B (fun t => ENNReal.ofReal (E.ψm t)) (cv r) := by ring
      _ ≤ _ := by gcongr; exact hb.1
  · calc ENNReal.ofReal (Discrete.Nd σ (cv r)) * Kd σ * ENNReal.ofReal (acc ψ (θ' i) r)
        ≤ ENNReal.ofReal (Discrete.Nd σ (cv r)) * Kd σ * kS σ v B (fun t => ENNReal.ofReal (E.ψp t)) (cv r) := by
          gcongr; exact hb.2
      _ = _ := by ring

theorem cv_sub_sum {n : ℕ} (Z Cs : ι → ℤ) (p : Fin n → ι → ℤ) :
    cv (Z - Cs - ∑ j, p j) = (fun k => (Z k : ℝ) - Cs k) - ∑ j, cv (p j) := by
  funext k
  simp only [cv, Pi.sub_apply, Finset.sum_apply]
  push_cast; ring

theorem WPw_lat {n : ℕ} {Ab : (ι → ℤ) →+ G} {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) {B η : ℝ} {ψ : Rule}
    (E : Env ψ.ψ η) {θ' : Fin (n + 1) → (ι → ℤ) → ℝ → ℝ} (v : Fin (n + 1) → ι → ℝ)
    (hN : ∀ i, NearS σ (v i) B η (θ' i)) (w : Fin (n + 1) → G) (Cs Z : ι → ℤ)
    (hZ : Ab Z = ∑ i, w i + Ab Cs) :
    Kd σ ^ (n + 1) * Lat Ab n (fun j => fS σ (v j.castSucc) B (fun t => ENNReal.ofReal (E.ψm t)))
        (fun j => w j.castSucc) (fS σ (v (Fin.last n)) B (fun t => ENNReal.ofReal (E.ψm t)))
        (fun k => (Z k : ℝ) - Cs k) ≤ WPw Ab (Fw σ ψ θ') w Cs Z ∧
      WPw Ab (Fw σ ψ θ') w Cs Z ≤ Kd σ ^ (n + 1) *
        Lat Ab n (fun j => fS σ (v j.castSucc) B (fun t => ENNReal.ofReal (E.ψp t)))
          (fun j => w j.castSucc) (fS σ (v (Fin.last n)) B (fun t => ENNReal.ofReal (E.ψp t)))
          (fun k => (Z k : ℝ) - Cs k) := by
  rw [WPw_fin Ab _ w Cs Z hZ]
  unfold Lat
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  have key : ∀ (g : ℝ → ℝ≥0∞) (p : Fin n → ι → ℤ),
      Kd σ ^ (n + 1) * ((∏ j, fS σ (v j.castSucc) B g (cv (p j))) *
        fS σ (v (Fin.last n)) B g ((fun k => (Z k : ℝ) - Cs k) - ∑ j, cv (p j))) =
      (∏ j, (Kd σ * fS σ (v j.castSucc) B g (cv (p j)))) *
        (Kd σ * fS σ (v (Fin.last n)) B g (cv (Z - Cs - ∑ j, p j))) := by
    intro g p
    rw [cv_sub_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ]
    ring
  constructor
  · refine ENNReal.tsum_le_tsum fun p => ?_
    split_ifs with hp
    · rw [key]
      exact mul_le_mul' (Finset.prod_le_prod' fun j _ => (Fw_le hσ E (hN j.castSucc) (p j)).1)
        (Fw_le hσ E (hN (Fin.last n)) _).1
    · simp
  · refine ENNReal.tsum_le_tsum fun p => ?_
    split_ifs with hp
    · rw [key]
      exact mul_le_mul' (Finset.prod_le_prod' fun j _ => (Fw_le hσ E (hN j.castSucc) (p j)).2)
        (Fw_le hσ E (hN (Fin.last n)) _).2
    · simp

end
section
variable {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G]

theorem lat_con_g {n : ℕ} {Ab : (ι → ℤ) →+ G} {σ : ι → ℝ} {B ϖ ε : ℝ} (hA : Function.Surjective Ab)
    (hσ : ∀ k, 0 < σ k) (hϖ : 0 < ϖ) (hε : 0 ≤ ε) (hg : Theta.Good Ab (fun k => ϖ / √2 * σ k) ε) (hB : 0 < B)
    (v : Fin (n + 1) → ι → ℝ) (hv : ∀ i, nsq σ (v i) ≤ (1 - ϖ ^ 2) * B ^ 2) {g : ℝ → ℝ≥0∞} (hgm : Measurable g)
    (w : Fin n → G) (c : ι → ℝ) :
    ENNReal.ofReal ((1 - ε) / Fintype.card G) ^ n *
        Con n (fun j => fS σ (v j.castSucc) B g) (fS σ (v (Fin.last n)) B g) c ≤
      Lat Ab n (fun j => fS σ (v j.castSucc) B g) w (fS σ (v (Fin.last n)) B g) c ∧
    Lat Ab n (fun j => fS σ (v j.castSucc) B g) w (fS σ (v (Fin.last n)) B g) c ≤
      ENNReal.ofReal ((1 + ε) / Fintype.card G) ^ n *
        Con n (fun j => fS σ (v j.castSucc) B g) (fS σ (v (Fin.last n)) B g) c :=
  lat_con Ab n (fun j => measurable_fS σ _ B hgm) (measurable_fS σ _ B hgm) ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top (fun j c' => two_shape hA hσ hϖ hε hg hB (hv _) (hv _) hgm hgm (w j) c') c

theorem cR_sum {κ : Type} [Fintype κ] (C : Matrix ι ι ℤ) (x : κ → ι → ℝ) :
    ∑ i, cR C (x i) = cR C (∑ i, x i) := by
  unfold cR; rw [Matrix.mulVec_sum]

theorem cR_int (C : Matrix ι ι ℤ) (s : ι → ℤ) : cR C (fun k => (s k : ℝ)) = fun k => ((C *ᵥ s) k : ℝ) := by
  funext k
  simp [cR, mulVec, dotProduct]

theorem S_eq {κ : Type} [Fintype κ] (C : Matrix ι ι ℤ) (x : κ → ι → ℝ) (s : ι → ℤ) (o : ι → ℝ)
    (hsum : ∑ i, x i = fun k => (s k : ℝ) + o k) (Z : ι → ℤ) :
    (fun k => (Z k : ℝ) - ((C *ᵥ s) k : ℝ)) + ∑ i, cR C (x i) = fun k => (Z k : ℝ) + cR C o k := by
  rw [cR_sum, hsum]
  have : cR C (fun k => (s k : ℝ) + o k) = cR C (fun k => (s k : ℝ)) + cR C o := by
    unfold cR; rw [show (fun k => (s k : ℝ) + o k) = (fun k => (s k : ℝ)) + o from rfl, Matrix.mulVec_add]
  rw [this, cR_int]
  funext k
  simp only [Pi.add_apply]
  ring

theorem distQ_val {Ab : (ι → ℤ) →+ G} {σ : ι → ℝ} {hh : ℝ} (hA : Function.Surjective Ab) (hσ : ∀ k, 0 < σ k)
    (hh0 : 0 < hh) (co : ι → ℝ) (W : G) (Z : ι → ℤ) (hZ : Ab Z = W) :
    lawQ Ab σ hh co W Z = ENNReal.ofReal (rhoY σ hh co fun k => Z k) *
      (∑' z : ι → ℤ, if Ab z = W then ENNReal.ofReal (rhoY σ hh co fun k => z k) else 0)⁻¹ := by
  have h := distQ_sum hA hσ hh0 co W fun Z' => if Z' = Z then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, tsum_ite_eq] at h
  rw [h]
  congr 1
  rw [tsum_eq_single Z fun z hz => by simp [hz]]
  simp [hZ]

theorem rhoY_Nd {σ : ι → ℝ} {hh : ℝ} (hσ : ∀ k, 0 < σ k) (hh0 : 0 < hh) (co : ι → ℝ) (Z : ι → ℤ) :
    ENNReal.ofReal (rhoY σ hh co fun k => Z k) =
      ENNReal.ofReal (I0 σ hh) * ENNReal.ofReal (Discrete.Nd (fun k => √hh * σ k) fun k => (Z k : ℝ) + co k) := by
  have hs : ∀ k, 0 < √hh * σ k := fun k => mul_pos (Real.sqrt_pos.2 hh0) (hσ k)
  rw [rhoY_eq_phi hσ hh0, Nd_eq_phi hs, ← ENNReal.ofReal_mul (I0_pos hσ hh0).le]
  congr 3
  funext k
  simp

end

theorem e1r_mul {ε g : ℝ} (hε1 : ε < 1) (hg : 0 < g) : e1r ε * ((1 - ε) / g) = (1 + ε) / g := by
  have : (1 - ε) ≠ 0 := by linarith
  unfold e1r; field_simp

theorem const_up {g p ε D : ℝ} (hg : 0 < g) (hp : 0 < p) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hD : D < 1) (n : ℕ) :
    ENNReal.ofReal ((1 + ε) / g) ^ n * ENNReal.ofReal p ^ (n + 1) * ENNReal.ofReal ((1 + ε) / g) ≤
      ENNReal.ofReal (e1r ε ^ (n + 1) / (1 - D) ^ (n + 1)) *
        (ENNReal.ofReal ((1 - ε) / g) * ENNReal.ofReal (p * (1 - D))) ^ (n + 1) := by
  have h1 : 0 < 1 - ε := by linarith
  have h2 : 0 < 1 - D := by linarith
  have h3 : 0 < (1 + ε) / g := div_pos (by linarith) hg
  have h4 : 0 < (1 - ε) / g := div_pos h1 hg
  have h5 : 0 < e1r ε := by unfold e1r; exact div_pos (by linarith) h1
  rw [← ENNReal.ofReal_pow h3.le, ← ENNReal.ofReal_pow hp.le, ← ENNReal.ofReal_mul (pow_nonneg h3.le _),
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg h3.le _) (pow_nonneg hp.le _)),
    ← ENNReal.ofReal_mul h4.le, ← ENNReal.ofReal_pow (mul_nonneg h4.le (mul_nonneg hp.le h2.le)),
    ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg h5.le _) (pow_nonneg h2.le _))]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  have h2' : (1 - D) ^ (n + 1) ≠ 0 := (pow_pos h2 _).ne'
  have eR : e1r ε ^ (n + 1) / (1 - D) ^ (n + 1) * ((1 - ε) / g * (p * (1 - D))) ^ (n + 1) =
      (e1r ε * ((1 - ε) / g)) ^ (n + 1) * p ^ (n + 1) := by
    rw [mul_pow, mul_pow, mul_pow]
    field_simp
  rw [eR, e1r_mul hε1 hg, pow_succ]
  ring

theorem const_down {g p ε D : ℝ} (hg : 0 < g) (hp : 0 < p) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hD0 : 0 ≤ D)
    (hD : D < 1) (n : ℕ) :
    (ENNReal.ofReal ((1 + ε) / g) * ENNReal.ofReal (p * (1 + D))) ^ (n + 1) ≤
      ENNReal.ofReal (e1r ε ^ (n + 1) / (1 - D) ^ (n + 1)) *
        (ENNReal.ofReal ((1 - ε) / g) ^ n * ENNReal.ofReal p ^ (n + 1)) * ENNReal.ofReal ((1 - ε) / g) := by
  have h1 : 0 < 1 - ε := by linarith
  have h2 : 0 < 1 - D := by linarith
  have h3 : 0 < (1 + ε) / g := div_pos (by linarith) hg
  have h4 : 0 < (1 - ε) / g := div_pos h1 hg
  have h5 : 0 < e1r ε := by unfold e1r; exact div_pos (by linarith) h1
  have h6 : 0 ≤ p * (1 + D) := mul_nonneg hp.le (by linarith)
  rw [← ENNReal.ofReal_mul h3.le, ← ENNReal.ofReal_pow (mul_nonneg h3.le h6), ← ENNReal.ofReal_pow h4.le,
    ← ENNReal.ofReal_pow hp.le, ← ENNReal.ofReal_mul (pow_nonneg h4.le _),
    ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg h5.le _) (pow_nonneg h2.le _)),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (pow_nonneg h5.le _) (pow_nonneg h2.le _))
      (mul_nonneg (pow_nonneg h4.le _) (pow_nonneg hp.le _)))]
  refine ENNReal.ofReal_le_ofReal ?_
  have key : (1 + D) ^ (n + 1) * (1 - D) ^ (n + 1) ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hr : 0 < (1 - D) ^ (n + 1) := pow_pos h2 _
  set X : ℝ := ((1 + ε) / g) ^ (n + 1) * p ^ (n + 1) with hX
  have hX0 : 0 ≤ X := mul_nonneg (pow_nonneg h3.le _) (pow_nonneg hp.le _)
  have eL : ((1 + ε) / g * (p * (1 + D))) ^ (n + 1) = X * (1 + D) ^ (n + 1) := by
    rw [hX, mul_pow, mul_pow]; ring
  have eR : e1r ε ^ (n + 1) / (1 - D) ^ (n + 1) * (((1 - ε) / g) ^ n * p ^ (n + 1)) * ((1 - ε) / g) =
      X / (1 - D) ^ (n + 1) := by
    have e2 : e1r ε ^ (n + 1) / (1 - D) ^ (n + 1) * (((1 - ε) / g) ^ n * p ^ (n + 1)) * ((1 - ε) / g) =
        (e1r ε * ((1 - ε) / g)) ^ (n + 1) * p ^ (n + 1) / (1 - D) ^ (n + 1) := by
      rw [mul_pow, pow_succ ((1 - ε) / g)]; ring
    rw [e2, e1r_mul hε1 hg, hX]
  rw [eL, eR, le_div_iff₀ hr, mul_assoc]
  calc X * ((1 + D) ^ (n + 1) * (1 - D) ^ (n + 1)) ≤ X * 1 := by gcongr
    _ = X := mul_one X

theorem D0_nonneg (B : ℝ) (ψ : Rule) {η : ℝ} (E : Env ψ.ψ η) (hη : 0 ≤ η) (hp : 0 < pr ψ.ψ) : 0 ≤ D0 B ψ E := by
  unfold D0
  refine integral_nonneg fun u => ?_
  have h := env_le E hη (u - B)
  show 0 ≤ Rf B (pr ψ.ψ) E.ψp u - Rf B (pr ψ.ψ) E.ψm u
  unfold Rf
  have : E.ψm (u - B) * Real.exp (B * u - B ^ 2 / 2) ≤ E.ψp (u - B) * Real.exp (B * u - B ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right (h.2.1.trans h.2.2.1) (Real.exp_pos _).le
  have := div_le_div_of_nonneg_right this hp.le
  linarith

section
variable {n : ℕ} {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] {Ab : (ι → ℤ) →+ G} {σ : ι → ℝ}
  {ϖ ε B η : ℝ} {ψ : Rule} {E : Env ψ.ψ η} {C : Matrix ι ι ℤ} {x : Fin (n + 1) → ι → ℝ} {s : ι → ℤ} {o : ι → ℝ}
  {θ' : Fin (n + 1) → (ι → ℤ) → ℝ → ℝ}

theorem sand_fin (h : Premises Ab σ ϖ ε B η ψ E C x s o θ') (w : Fin (n + 1) → G) (Z : ι → ℤ)
    (hZ : Ab Z = ∑ i, w i + Ab (C *ᵥ s)) :
    lawQ Ab σ ((n + 1 : ℕ) : ℝ) (cR C o) (∑ i, w i + Ab (C *ᵥ s)) Z ≠ 0 ∧
      Fg (fun i => aOf σ (cR C (x i)) B) (prodE (Rf B (pr ψ.ψ) E.ψm)) (Yof σ ((n + 1 : ℕ) : ℝ) (cR C o) Z) ≤
        l1 (n + 1) ε B ψ E * (lawP Ab σ ψ θ' w (C *ᵥ s) Z /
          lawQ Ab σ ((n + 1 : ℕ) : ℝ) (cR C o) (∑ i, w i + Ab (C *ᵥ s)) Z) ∧
      lawP Ab σ ψ θ' w (C *ᵥ s) Z / lawQ Ab σ ((n + 1 : ℕ) : ℝ) (cR C o) (∑ i, w i + Ab (C *ᵥ s)) Z ≤
        l1 (n + 1) ε B ψ E *
          Fg (fun i => aOf σ (cR C (x i)) B) (prodE (Rf B (pr ψ.ψ) E.ψp)) (Yof σ ((n + 1 : ℕ) : ℝ) (cR C o) Z) := by
  have hp := h.p0
  have hη := h.eta
  have hε1 : ε < 1 := by linarith [h.ε1]
  have hD1 : D0 B ψ E < 1 := by linarith [h.d0]
  have hD0 := D0_nonneg B ψ E hη hp
  have hDb := D0_bounds B ψ E hη hp
  set hh : ℝ := ((n + 1 : ℕ) : ℝ) with hhd
  have hh0 : 0 < hh := by rw [hhd]; positivity
  have hh1 : 1 ≤ hh := by rw [hhd]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  set v : Fin (n + 1) → ι → ℝ := fun i => cR C (x i) with hvd
  set co := cR C o with hcod
  set W := ∑ i, w i + Ab (C *ᵥ s) with hWd
  set c : ι → ℝ := fun k => (Z k : ℝ) - ((C *ᵥ s) k : ℝ) with hcd
  have hS : c + ∑ i, v i = fun k => (Z k : ℝ) + co k := S_eq C x s o h.sum Z
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos_iff.2 ⟨0⟩
  set A := ENNReal.ofReal ((1 - ε) / Fintype.card G) with hAd
  set Bb := ENNReal.ofReal ((1 + ε) / Fintype.card G) with hBd
  set P := ENNReal.ofReal (pr ψ.ψ) with hPd
  set Nn := ENNReal.ofReal (Discrete.Nd (fun k => √hh * σ k) fun k => (Z k : ℝ) + co k) with hNd
  set I := ENNReal.ofReal (I0 σ hh) with hId
  set Sc := ∑' z : ι → ℤ, if Ab z = W then ENNReal.ofReal (rhoY σ hh co fun k => z k) else 0 with hScd
  set T := ∑' Z', WPw Ab (Fw σ ψ θ') w (C *ᵥ s) Z' with hTd
  set K := Kd σ ^ (n + 1) with hKd
  have hK0 : K ≠ 0 := pow_ne_zero _ (Kd_ne_zero h.σ0)
  have hKt : K ≠ ⊤ := ENNReal.pow_ne_top (Kd_ne_top h.σ0)
  have hA0 : A ≠ 0 := by rw [hAd]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact div_pos (by linarith) hG
  have hB0 : Bb ≠ 0 := by rw [hBd]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact div_pos (by linarith [h.ε0]) hG
  have hI0 : I ≠ 0 := by rw [hId]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact I0_pos h.σ0 hh0
  have hN0 : Nn ≠ 0 := by
    rw [hNd]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Nd_posS (fun k => mul_pos (Real.sqrt_pos.2 hh0) (h.σ0 k)) _
  have hpD : 0 < pr ψ.ψ * (1 - D0 B ψ E) := mul_pos hp (by linarith)
  have hcon : ∀ {g : ℝ → ℝ}, Measurable g → (∀ t, 0 ≤ g t) →
      Con n (fun j => fS σ (v j.castSucc) B (fun t => ENNReal.ofReal (g t)))
        (fS σ (v (Fin.last n)) B (fun t => ENNReal.ofReal (g t))) c =
      P ^ (n + 1) * (Nn * Fg (fun i => aOf σ (v i) B) (prodE (Rf B (pr ψ.ψ) g)) (Yof σ hh co Z)) := by
    intro g hm h0
    rw [con_eq h.σ0 h.B0 hp hm h0 v h.cls' c, hS]
    rfl
  have hm1 : ∀ t, 0 ≤ E.ψm t := fun t => (env_le E hη t).1
  have hp1 : ∀ t, 0 ≤ E.ψp t := fun t => ((env_le E hη t).1.trans (env_le E hη t).2.1).trans (env_le E hη t).2.2.1
  have hWl := WPw_lat h.σ0 E v h.near w (C *ᵥ s) Z hZ
  have hLm := lat_con_g h.surj h.σ0 h.ϖ0 h.ε0 h.good h.B0 v h.cls (g := fun t => ENNReal.ofReal (E.ψm t))
    (ENNReal.measurable_ofReal.comp E.mm) (fun j => w j.castSucc) c
  have hLp := lat_con_g h.surj h.σ0 h.ϖ0 h.ε0 h.good h.B0 v h.cls (g := fun t => ENNReal.ofReal (E.ψp t))
    (ENNReal.measurable_ofReal.comp E.mp) (fun j => w j.castSucc) c
  rw [hcon E.mm hm1] at hLm
  rw [hcon E.mp hp1] at hLp
  have hsig := fun i => signer_sum E h.surj h.σ0 h.ϖ0 h.ε0 h.good h.B0 (h.cls i) (h.near i) (w i)
  have hm01 : ∀ t, 0 ≤ E.ψm t ∧ E.ψm t ≤ 1 := fun t =>
    ⟨hm1 t, ((env_le E hη t).2.1.trans (env_le E hη t).2.2.1).trans (env_le E hη t).2.2.2⟩
  have hp01 : ∀ t, 0 ≤ E.ψp t ∧ E.ψp t ≤ 1 := fun t => ⟨hp1 t, (env_le E hη t).2.2.2⟩
  have hTe : T = ∏ i, ∑' z : ι → ℤ, if Ab z = w i then Fw σ ψ θ' i z else 0 := WPw_total Ab _ w _
  have hprod : ∀ c : ℝ≥0∞, ∏ _i : Fin (n + 1), c = c ^ (n + 1) := fun c => by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hTl : K * (A * ENNReal.ofReal (pr ψ.ψ * (1 - D0 B ψ E))) ^ (n + 1) ≤ T := by
    rw [hTe, hKd, ← mul_pow, ← hprod]
    refine Finset.prod_le_prod' fun i _ => le_trans ?_ (hsig i).1
    rw [lint_ofReal_eq E.mm hm01]
    gcongr
    exact hDb.1
  have hTu : T ≤ K * (Bb * ENNReal.ofReal (pr ψ.ψ * (1 + D0 B ψ E))) ^ (n + 1) := by
    rw [hTe, hKd, ← mul_pow, ← hprod]
    refine Finset.prod_le_prod' fun i _ => le_trans (hsig i).2 ?_
    rw [lint_ofReal_eq E.mp hp01]
    gcongr
    exact hDb.2
  have hQ : lawQ Ab σ hh co W Z = ENNReal.ofReal (rhoY σ hh co fun k => Z k) * Sc⁻¹ :=
    distQ_val h.surj h.σ0 hh0 co W Z hZ
  have hrY := rhoY_Nd h.σ0 hh0 co Z
  have hSc := cosetRho co W h.surj h.σ0 hh1 h.ϖ0 h.ϖ1 h.ε0 h.good
  have hP : lawP Ab σ ψ θ' w (C *ᵥ s) Z = WPw Ab (Fw σ ψ θ') w (C *ᵥ s) Z * T⁻¹ := distP_apply h w Z
  have hSct : Sc ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hSc.2
  set Fm := Fg (fun i => aOf σ (v i) B) (prodE (Rf B (pr ψ.ψ) E.ψm)) (Yof σ hh co Z) with hFm
  set Fp := Fg (fun i => aOf σ (v i) B) (prodE (Rf B (pr ψ.ψ) E.ψp)) (Yof σ hh co Z) with hFp
  set Lm := Lat Ab n (fun j => fS σ (v j.castSucc) B fun t => ENNReal.ofReal (E.ψm t)) (fun j => w j.castSucc)
    (fS σ (v (Fin.last n)) B fun t => ENNReal.ofReal (E.ψm t)) c with hLmd
  set Lp := Lat Ab n (fun j => fS σ (v j.castSucc) B fun t => ENNReal.ofReal (E.ψp t)) (fun j => w j.castSucc)
    (fS σ (v (Fin.last n)) B fun t => ENNReal.ofReal (E.ψp t)) c with hLpd
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ, hrY]
    exact mul_ne_zero (mul_ne_zero hI0 hN0) (ENNReal.inv_ne_zero.2 hSct)
  · rw [hP, hQ]
    refine sand_down (K := K) (c1 := A ^ n * P ^ (n + 1)) (c2 := (Bb * ENNReal.ofReal (pr ψ.ψ * (1 + D0 B ψ E))) ^ (n + 1))
      (Aa := A) (I := I) (N := Nn) hK0 hKt ?_ ?_ hI0 ENNReal.ofReal_ne_top hA0 ENNReal.ofReal_ne_top hN0
      ENNReal.ofReal_ne_top ?_ hTu hrY hSc.1 ?_
    · exact pow_ne_zero _ (mul_ne_zero hB0 (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; nlinarith))
    · exact ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    · calc K * (A ^ n * P ^ (n + 1) * (Nn * Fm)) = K * (A ^ n * (P ^ (n + 1) * (Nn * Fm))) := by ring
        _ ≤ K * Lm := by gcongr; exact hLm.1
        _ ≤ _ := hWl.1
    · exact const_down hG hp h.ε0 hε1 hD0 hD1 n
  · rw [hP, hQ]
    refine ENNReal.div_le_of_le_mul ?_
    refine sand_up (K := K) (c1 := Bb ^ n * P ^ (n + 1)) (c2 := (A * ENNReal.ofReal (pr ψ.ψ * (1 - D0 B ψ E))) ^ (n + 1))
      (Bb := Bb) (I := I) (N := Nn) hK0 hKt ?_ ?_ hI0 ENNReal.ofReal_ne_top hB0 ENNReal.ofReal_ne_top ?_ hTl hrY hSc.2 ?_
    · exact pow_ne_zero _ (mul_ne_zero hA0 (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hpD))
    · exact ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    · calc WPw Ab (Fw σ ψ θ') w (C *ᵥ s) Z ≤ K * Lp := hWl.2
        _ ≤ K * (Bb ^ n * (P ^ (n + 1) * (Nn * Fp))) := by gcongr; exact hLp.2
        _ = K * (Bb ^ n * P ^ (n + 1) * (Nn * Fp)) := by ring
    · exact const_up hG hp h.ε0 hε1 hD1 n

end
end MomentMatching.Proof
end

section
namespace MomentMatching.Proof

theorem sandFin_holds : SandwichFin := by
  intro n ι G _ _ _ _ Ab σ ϖ ε B η ψ E C x s o θ' w h Z hZ
  exact sand_fin h w Z hZ

end MomentMatching.Proof
end
