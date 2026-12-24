import Graupel.Statement.RejectionFit
import Graupel.Proof.GPlanMain
import Graupel.Proof.Lem.RejectionAbstract
/-! # The block as a source: chances given the hidden state

The earlier lemmas number the coordinates by pairs that share the residues behind their signs, and the residues from
-384. `back` carries a hidden state to that numbering. -/
noncomputable section
namespace Graupel.Rejection.Fit
open Classical Finset Function Common Matrix Graupel.Rejection.Abstract Graupel.Proof Graupel.Proof.Plan
open Mldsa.LawG Mldsa.LawG.VG
open Graupel.Proof.Run (Place)
set_option synthInstance.maxSize 2048

/-! ## Counting -/
section
variable {Ω X : Type} [Fintype Ω]
theorem prob_split [Fintype X] (H : Ω → Prop) (f : Ω → X) (E : X → Prop) :
    prob (fun ω => H ω ∧ E (f ω)) = ∑ x, prob (fun ω => H ω ∧ f ω = x) * if E x then 1 else 0 := by
  simp only [prob_eq, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  refine congrArg (· / _) (sum_congr rfl fun ω _ => ?_)
  rw [sum_eq_single (f ω) (fun x _ h => by simp [h.symm]) (by simp)]
  by_cases h : H ω <;> simp [h]
theorem chance_given [Nonempty Ω] {H : Ω → Prop} (h : prob H ≠ 0) (E : Ω → Prop) :
    (chance (given (unif Ω) H) E).toReal = prob (fun ω => H ω ∧ E ω) / prob H := by
  have ex : ∃ x ∈ {x | H x}, x ∈ (unif Ω).support := by
    by_contra no
    refine h ?_
    rw [prob_eq, sum_eq_zero fun ω _ => if_neg fun hω : H ω => no ⟨ω, hω, PMF.mem_support_uniformOfFintype ω⟩, zero_div]
  have e : chance (given (unif Ω) H) E = chance (unif Ω) (fun ω => H ω ∧ E ω) * (chance (unif Ω) H)⁻¹ := by
    simp only [chance, given, dif_pos ex, PMF.toOuterMeasure_apply]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun ω => ?_
    by_cases a : H ω <;> by_cases b : E ω <;> simp [Set.indicator, PMF.filter_apply, a, b]
  rw [e, chance_unif, chance_unif, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (prob_nonneg _),
    ENNReal.toReal_ofReal (prob_nonneg _), div_eq_mul_inv]
end

/-! ## The two numberings -/
def back : Hidden Coordinate ≃ Gate.Hidden Co :=
  ((co.symm.arrowCongr (.refl _)).prodCongr (co.symm.arrowCongr (.refl _))).trans (Lem.Abstract.renumber Co)
theorem maskPlace_eq (m) : maskPlace m = co (.inl m, true) := (co_mask m).symm
theorem maskPlace_inj : Injective maskPlace := fun _ _ h => maskSpot_inj (congrArg Prod.snd h)
theorem back_hidden (ω : Draw) : back (hidden ω) = (state ω).1 := by
  refine Prod.ext (funext fun i => ?_) rfl
  show extend maskPlace ω.2 (fun i => plus ω.1 i.1 i.2) (co i) = _
  by_cases h : ∃ m, maskPlace m = co i
  · obtain ⟨m, e⟩ := h
    obtain rfl : (.inl m, true) = i := co.injective ((maskPlace_eq m).symm.trans e)
    rw [← e, maskPlace_inj.extend_apply]; rfl
  · rw [extend_apply' _ _ _ h]
    rcases i with ⟨m | p, _ | _⟩
    exacts [rfl, absurd ⟨m, maskPlace_eq m⟩ h, rfl, rfl]
theorem card_coordinate : Fintype.card Coordinate = Fintype.card Co := (Fintype.card_congr co).symm

/-! ## The joint distribution of the state, the masks' signs and the noises -/
/-- The weight of a hidden state. -/
def weight (ξ : Hidden Coordinate) : ℝ := (Gate.source mixer signLaw).w (back ξ)
theorem weight_eq (ξ) : weight ξ = signLaw.φ (ξ.1 ∘ co) / Fintype.card (Hidden Coordinate) := by
  rw [weight, Lem.Abstract.w_renumber, Fintype.card_congr (back.trans (Lem.Abstract.renumber Co).symm)]; rfl
theorem weight_pos (ξ) : 0 < weight ξ := by
  have := (abs_le.1 (near.1 (ξ.1 ∘ co))).1
  rw [weight_eq]
  exact div_pos (by linarith) (Nat.cast_pos.2 Fintype.card_pos)
theorem joint (ξ) (m : Fin 7 → Mask.Mk × Fin P4) :
    prob (fun ω : Draw => hidden ω = ξ ∧ (state ω).2 = m) = weight ξ * ∏ k, extra k (back ξ) (m k) := by
  have h := weights (back ξ, m)
  rw [unif_map, ENNReal.ofReal_eq_ofReal_iff (show 0 ≤ weightOf _ from Plan.real.w_nonneg _) (prob_nonneg _)] at h
  refine Eq.trans (prob_congr fun ω => ?_) h.symm
  rw [Prod.ext_iff (x := state ω), ← back_hidden, back.apply_eq_iff_eq]
theorem joint_all (ξ) (F : Fin 7 → Mask.Mk × Fin P4 → Prop) :
    prob (fun ω : Draw => hidden ω = ξ ∧ ∀ k, F k ((state ω).2 k)) =
      weight ξ * ∏ k, ∑ x, extra k (back ξ) x * if F k x then 1 else 0 := by
  rw [prob_split _ (fun ω : Draw => (state ω).2) fun m => ∀ k, F k (m k), prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [joint, prod_mul_distrib, mul_assoc, Fintype.prod_boole]
  congr
theorem prob_hidden (ξ) : prob (fun ω : Draw => hidden ω = ξ) = weight ξ := by
  simpa [extra_sum] using joint_all ξ fun _ _ => True
theorem given_all {ξ} {E : PlainBlock → Prop} (F : Fin 7 → Mask.Mk × Fin P4 → Prop)
    (h : ∀ ω : Draw, hidden ω = ξ → (E (plain ω.1) ↔ ∀ k, F k ((state ω).2 k))) :
    chanceGiven ξ E = ∏ k, ∑ x, extra k (back ξ) x * if F k x then 1 else 0 := by
  have p := (weight_pos ξ).ne'
  rw [chanceGiven, chance_given (prob_hidden ξ ▸ p), prob_congr fun ω => and_congr_right (h ω), joint_all, prob_hidden,
    mul_div_cancel_left₀ _ p]
theorem given_one {ξ} {E : PlainBlock → Prop} (k : Fin 7) (F : Mask.Mk × Fin P4 → Prop)
    (h : ∀ ω : Draw, hidden ω = ξ → (E (plain ω.1) ↔ F ((state ω).2 k))) :
    chanceGiven ξ E = ∑ x, extra k (back ξ) x * if F x then 1 else 0 := by
  rw [given_all (fun j x => j = k → F x) fun ω e => (h ω e).trans ⟨fun a j hj => hj ▸ a, fun a => a k rfl⟩,
    prod_eq_single k (fun j _ hj => by simp [hj, extra_sum]) (by simp)]
  simp

/-! ## The masks and the noises -/
theorem given_mask (ξ k) (r : ℕ) : chanceGiven ξ (maskBits · k = r) =
    ∑ μ, Mask.κ (1 / 769 ^ 3) k (back ξ).1 μ * if indexOf μ = r then 1 else 0 := by
  rw [given_one k (fun x => indexOf x.1 = r) fun ω _ => by rw [← masks ω k]; rfl, Fintype.sum_prod_type]
  refine sum_congr rfl fun μ _ => ?_
  by_cases h : indexOf μ = r
  · simp only [Plan.extra, if_pos h, mul_one, ← mul_sum, headLaw_sum]
  · simp only [if_neg h, mul_zero, sum_const_zero]
theorem independent : Independent := fun ξ e r => by
  rw [given_all (fun k x => x.2 = e k ∧ indexOf x.1 = r k) fun ω _ => forall_congr' fun k => by rw [← masks ω k]; rfl]
  refine prod_congr rfl fun k _ => ?_
  rw [given_mask, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [sum_eq_single (e k) (fun x _ h => by simp [h]) (by simp)]
  simp only [Plan.extra, true_and]; ring
theorem maskNearUniform : MaskNearUniform := fun ξ k r hr => by
  have h := maskLaw_near k (back ξ).1 ⟨r, hr⟩
  have e : chanceGiven ξ (maskBits · k = r) = maskLaw k (back ξ).1 ⟨r, hr⟩ := by
    rw [given_mask, maskLaw]
    exact sum_congr rfl fun μ _ => congrArg _ (if_congr (by rw [Fin.ext_iff, lam_val]) rfl rfl)
  rw [e]
  rw [abs_le] at h ⊢
  constructor <;> norm_num at h ⊢ <;> linarith [h.1, h.2]

/-! ## The source -/
theorem density_eq (ε) : signDensity.φ ε = signLaw.φ (ε ∘ co) := by
  have h := prob_split (fun _ : Draw => True) hidden fun ξ => ξ.1 = ε
  simp only [true_and, prob_hidden, weight_eq, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, sum_ite_irrel,
    sum_const_zero, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul] at h
  show _ * ENNReal.toReal _ = _
  rw [unif_map, ENNReal.toReal_ofReal (prob_nonneg _), h, Fintype.card_prod (Coordinate → Bool),
    Fintype.card_fun (β := Bool), Fintype.card_bool]
  have : (Fintype.card (Coordinate → (ZP × ZP) × ZP × ZP) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  generalize Fintype.card (Coordinate → (ZP × ZP) × ZP × ZP) = a, Fintype.card Coordinate = n at this ⊢
  push_cast; field_simp
theorem average_comp {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    (f : (κ → Bool) → ℝ) : Abstract.average (fun ε : ι → Bool => f (ε ∘ e)) = Abstract.average f := by
  rw [Abstract.average, Abstract.average, Fintype.card_congr e, ← (e.symm.arrowCongr (.refl Bool)).sum_comp f]; rfl
theorem w_eq (ξ) : blockSource.w ξ = weight ξ := by rw [weight_eq, ← density_eq]; rfl
theorem block_eq : (unif Draw).map (fun ω => plain ω.1) = idealBlock := by
  have : (unif Draw).map Prod.fst = unif Residues := unif_fst
  rw [idealBlock, ← this, PMF.map_comp]; rfl
theorem isSource : IsSource := by
  refine ⟨⟨fun ε => by rw [density_eq]; exact near.1 _, le_of_eq_of_le ?_ near.2⟩, fun ξ => by rw [unif_map, prob_hidden, w_eq],
    block_eq⟩
  rw [← average_comp co]
  simp only [density_eq]
theorem mixes : Mixes := by
  refine ⟨⟨?_, fun a i => ?_⟩, fun t i => ?_⟩
  · have e : mixing = mixer.submatrix co.symm co.symm := by ext i j; simp [mixing, mixer]
    rw [e, transpose_submatrix, submatrix_mul_equiv, Plan.mixes.orth, submatrix_one_equiv]
  · simpa [mixer, mixing, card_coordinate] using Plan.mixes.flat (co.symm a) (co.symm i)
  · rw [mixed_sum, mul_sum, Int.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    show _ = _ * ((mix (point j) i.1 i.2 : ℝ) / _ * _)
    push_cast; field_simp
theorem x_eq (ξ i) : blockSource.x ξ (co i) = (Gate.source mixer signLaw).x (back ξ) i := by
  rw [Lem.Abstract.x_renumber, back, Equiv.trans_apply, Equiv.symm_apply_apply]
  show rho * (_ * ∑ j, mixing (co i) j * unmixed (ξ.2 j)) = rho * (_ * ∑ j, mixer i j * unmixed (ξ.2 (co j)))
  rw [← co.sum_comp]; rfl

/-! ## Places -/
theorem split_bij : Bijective split := (Fintype.bijective_iff_injective_and_card split).2 ⟨split_inj, by simp⟩
theorem mem_layout {k i} : i ∈ layout.I k ↔ ∃ p, co (slot k p) = i := by
  simp only [layout, mem_filter, mem_univ, true_and, slot, Equiv.apply_symm_apply]
  refine ⟨fun ⟨j, e⟩ => ?_, fun ⟨p, e⟩ => ⟨(split p).1, by rw [← e]⟩⟩
  obtain ⟨p, hp⟩ := split_bij.2 (j, i.2.2)
  exact ⟨p, by rw [hp, e]⟩
theorem placed_slot (k y p) : placed k y (co (slot k p)) =
    Sum.elim (fun i => rho * y.1 i / nonceWidth.1) (fun i => rho * y.2 i / nonceWidth.2) p := by
  rw [placed, slot, Equiv.apply_symm_apply, sum_eq_single_of_mem (split p).1 (by simp) fun j hj ne =>
    absurd (congrArg Prod.snd (place_inj (a₁ := (k, j)) (a₂ := (k, (split p).1)) (mem_filter.1 hj).2)) ne]
  rcases p with i | i
  · simp only [split, inUnits, Fin.addCases_left]
    exact congrArg (rho * y.1 · / nonceWidth.1) (finProdFinEquiv.apply_symm_apply i)
  · simp only [split, inUnits, Fin.addCases_right]
    exact congrArg (rho * y.2 · / nonceWidth.2) (finProdFinEquiv.apply_symm_apply i)
theorem placed_off {k y i} (h : i ∉ layout.I k) : placed k y i = 0 :=
  sum_eq_zero fun j e => absurd (mem_filter.2 ⟨mem_univ _, j, (mem_filter.1 e).2⟩) h
theorem width_eq : nonceWidth = (rho * scales.1, rho * scales.2) := by
  have := rho_pos.ne'
  have e : √(12531020 / 769 * 20480) = VU.σ * √20480 := by
    rw [Real.sqrt_mul (by norm_num)]; simp only [VU.σ, VU.V, Nat.cast_ofNat]
  simp only [nonceWidth, scales, grain, Plan.step, e]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> field_simp
  ring
theorem scales_pos : 0 < scales.1 ∧ 0 < scales.2 := by
  have := grain_pos
  simp only [scales, step_eq]; constructor <;> positivity
theorem x_slot (ω : Draw) (k p) : blockSource.x (hidden ω) (co (slot k p)) = grain * flat (nonce (plain ω.1) k) p := by
  rw [x_eq, back_hidden]
  exact ((splits slots).x_eq (state ω) k _ (mem_image_of_mem _ (mem_univ p))).symm.trans (Plan.nonces ω k p)
theorem nonces : Nonces := fun ω k => funext fun i => by
  by_cases h : i ∈ layout.I k
  · obtain ⟨p, rfl⟩ := mem_layout.1 h
    have := rho_pos.ne'; have := grain_pos.ne'
    have : Plan.step ≠ 0 := by norm_num [step_eq]
    rw [Abstract.restrict, if_pos h, x_slot, placed_slot, width_eq]
    rcases p with i | i <;> simp only [flat, Sum.elim_inl, Sum.elim_inr, scaledNonce, scales] <;> field_simp <;>
      rw [Plan.step] <;> field_simp
    ring
  · rw [Abstract.restrict, if_neg h, placed_off h]
theorem places : Places := by
  refine ⟨?_, place_inj, maskPlace_inj, fun m k h => ?_, headSpot_inj⟩
  · have p := ((Fintype.bijective_iff_injective_and_card position).2 ⟨position_inj, by simp [Site]⟩).comp_right (γ := ZP)
    refine (Bijective.of_comp_iff' (f := fun (g : Fin 3 → Spot → Fin 8 → ZP) (x : Fin 3 × Spot × Fin 8) => g x.1 x.2.1 x.2.2)
      ⟨fun g g' e => funext fun z => funext fun s => funext fun i => congrFun e (z, s, i),
        fun g => ⟨fun z s i => g (z, s, i), rfl⟩⟩ _).1 ?_
    convert p.comp flatten.bijective using 1
    exact funext fun φ => funext fun x => entry_eq φ x
  · obtain ⟨j, e⟩ := (mem_filter.1 h).2
    exact place_ne k m.1 j m.2.1 m.2.2 e
end Graupel.Rejection.Fit
