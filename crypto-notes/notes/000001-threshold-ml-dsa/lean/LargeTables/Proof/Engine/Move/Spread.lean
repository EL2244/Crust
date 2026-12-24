import LargeTables.Proof.Engine.Move.Slope

/-! # When x₀ spreads S -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
open scoped TensorProduct ENNReal
namespace Setting
variable {G : Setting} {ρ : G.Rg}
namespace Program
variable {P : G.Program} {v : G.Seen}
variable (P ρ v) in
/-- What the algebra reads of the rules and of the view. -/
structure Runs : Prop where
  inj : Injective G.nodeAt
  top : (P.blocks ρ).length ≤ G.top
  blocks : ∀ b ∈ P.blocks ρ, 1 ≤ b ∧ b ≤ 8
  laid : P.Laid ρ
  clear : ∀ i < (P.blocks ρ).length, ¬ Meets (G.kind ρ).node (v.coins (i + 1) ρ).2
theorem Runs.unitX (h : P.Runs ρ v) : IsUnit (P.top ρ v (P.atX ρ)) := P.coef_unit v h.blocks h.clear h.laid.1
theorem Runs.unitY (h : P.Runs ρ v) : IsUnit (P.top ρ v (P.atY ρ)) := P.coef_unit v h.blocks h.clear h.laid.2.1
theorem rowValue_aside (w : G.Slotted) {d : G.Slotted} (h : ∀ s, Aside (d s)) (hb : ∀ s t, d s ρ (.blind t) = 0) (z : G.Row ρ) :
    P.rowValue (w + d) z = P.rowValue w z := by simp only [rowValue, Pi.add_apply, P.row_aside (h _) _ z fun t _ _ => hb _ t]
theorem Slides.error (h : P.Runs ρ v) {w d : G.Slotted} (s : P.Slides w v ρ d) :
    P.error (w + d) v ρ (P.blocks ρ).length = P.error w v ρ (P.blocks ρ).length :=
  P.error_keep v h.blocks (by simp only [error_zero h.laid, rowValue_aside w s.aside.1 s.aside.2.1]) s.2 le_rfl
theorem slope_value (h : P.Runs ρ v) (w : G.Slotted) (u : G.Λ ρ) (o : (ρ : G.Rg) → G.σ → (G.kind ρ).Wide) (ξ : G.σ → (G.kind ρ).Wide) :
    P.slope ρ v w (fun _ => u ⊗ₜ 1) (o ρ) ξ = -(u * (P.top ρ v (P.atX ρ) * ∑ s, (G.kind ρ).T (ξ s * P.delta w v o ρ s))) := by
  have s := P.slides_slide v w h.inj h.top ξ
  have e := s.error h
  have z (a) := P.folded_Z_add v (w a) (P.slide ρ v w ξ a) (P.blocks ρ).length a (μ := P.rise ρ v w ξ) fun j hj m hm lt => by
    have := s.2 j hj m lt
    rw [P.trueLevel_aside v w s.aside.1 s.aside.2.1 s.aside.2.2, hm, slide_join] at this
    linear_combination -this
  have x (a) : (G.kind ρ).join (P.slide ρ v w ξ a ρ <| .x₀ ·) = ξ a := congrFun (P.slide_join v w ξ) a
  simp only [error_last, final, P.folded_Y_keep v w s.aside.1 s.aside.2.2] at e
  simp only [Pi.add_apply, z, P.folded_X_aside v (s.aside.1 _) (s.aside.2.1 _), x, add_mul, map_add, sum_add_distrib, sum_sub_distrib, smul_mul_assoc,
    map_smul, smul_eq_mul, ← mul_sum] at e
  simp only [slope, Kind.T_left, map_sub, Kind.T_eps_left, delta, final, mul_sub, sum_sub_distrib, mul_smul_comm, map_smul, smul_eq_mul, ← mul_sum,
    mul_comm (o ρ _), smul_mul_assoc]
  linear_combination u * e
theorem blind_split (w : G.Slotted) : blindAt w ρ = (fun _ => blindValue w ρ ⊗ₜ 1) + gamma w ρ := by funext s; simp [gamma]
theorem slope_gamma_mem (w : G.Slotted) (γ o ξ : G.σ → (G.kind ρ).Wide) : P.slope ρ v w γ o ξ ∈ spanOf ρ γ :=
  Ideal.sum_mem _ fun s _ => mul_comm (γ s) _ ▸ T_mem _ _ _
theorem slope_mem (h : P.Runs ρ v) (w : G.Slotted) (o : (ρ : G.Rg) → G.σ → (G.kind ρ).Wide) (ξ : G.σ → (G.kind ρ).Wide) :
    P.slope ρ v w (blindAt w ρ) (o ρ) ξ ∈ P.star w v o ρ := by
  rw [blind_split, slope_blind, slope_value h]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (neg_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun s _ => T_mem _ _ _)))))
    (Ideal.mem_sup_right (slope_gamma_mem _ _ _ _))
/-- All slopes lie under the generator, if it is none of them. -/
theorem under_of_stuck {w : G.Slotted} {β o : G.σ → (G.kind ρ).Wide} {I : Ideal (G.Λ ρ)} (mem : ∀ ξ, P.slope ρ v w β o ξ ∈ I)
    (h : ∀ ξ, P.slope ρ v w β o ξ ≠ gen I) (ξ : G.σ → (G.kind ρ).Wide) : (G.kind ρ).Under (gen I) (P.slope ρ v w β o ξ) := by
  refine Kind.under_of_not_mem (J := Ideal.span {P.slope ρ v w β o ξ}) ?_ (fun c => ?_) (Ideal.mem_span_singleton_self _)
  · rw [span_gen, Ideal.span_singleton_le_iff_mem]; exact mem ξ
  · obtain ⟨u, e⟩ := Ideal.mem_span_singleton'.1 c
    exact h (u • ξ) (by rw [slope_smul, e])
theorem slope_zero (w : G.Slotted) (β o : G.σ → (G.kind ρ).Wide) : P.slope ρ v w β o 0 = 0 := by simpa using P.slope_smul v w β o 0 0
/-- **The two cases.** -/
theorem stuck_cases (h : P.Runs ρ v) (w : G.Slotted) (o : (ρ : G.Rg) → G.σ → (G.kind ρ).Wide) (st : P.Stuck w v o ρ (P.star w v o ρ)) :
    spanOf ρ (gamma w ρ) ≤ spanOf ρ (P.delta w v o ρ) ∨ P.Stuck w v (P.trueOpen w v) ρ (spanOf ρ (gamma w ρ)) := by
  refine or_iff_not_imp_left.2 fun c => ?_
  have le := ((G.kind ρ).le_or_le _ _).resolve_left c
  rw [show P.star w v o ρ = spanOf ρ (gamma w ρ) from sup_eq_right.2 le, P.stuck_iff v w h.inj h.top] at st
  refine (P.stuck_iff v w h.inj h.top ..).2 fun ξ e => ?_
  have m : P.slope ρ v w (blindAt w ρ) (P.trueOpen w v ρ) ξ - P.slope ρ v w (blindAt w ρ) (o ρ) ξ ∈ spanOf ρ (P.delta w v o ρ) := by
    rw [slope_open]; exact Ideal.sum_mem _ fun s _ => T_mem (P.delta w v o ρ) s _
  obtain ⟨y, hy⟩ := Kind.under_of_not_mem (g := gen (spanOf ρ (gamma w ρ))) (by rwa [span_gen])
    (fun a => c (by rw [← span_gen (spanOf ρ (gamma w ρ)), Ideal.span_singleton_le_iff_mem]; exact a)) m
  obtain ⟨u, hu⟩ := (G.kind ρ).one_sub_unit y
  refine st ((u⁻¹ : (G.Λ ρ)ˣ).val • ξ) ?_
  rw [slope_smul, show P.slope ρ v w (blindAt w ρ) (o ρ) ξ = u * gen (spanOf ρ (gamma w ρ)) by rw [hu]; linear_combination e - hy, Units.inv_mul_cancel_left]
/-- **A uniform change of b.** -/
theorem blind_rare (h : P.Runs ρ v) (w : G.Slotted) (o : (ρ : G.Rg) → G.σ → (G.kind ρ).Wide) (w' : G.Λ ρ → G.Slotted)
    (hY : ∀ u s i, (P.folded ρ (w' u s) v i).Y = (P.folded ρ (w s) v i).Y) (hβ : ∀ u s, blindAt (w' u) ρ s = blindAt w ρ s + u ⊗ₜ 1)
    (hb : ∀ u, blindValue (w' u) ρ = blindValue w ρ + u) :
    mean (unif (G.Λ ρ)) (fun u => ind (spanOf ρ (gamma (w' u) ρ) ≤ spanOf ρ (P.delta (w' u) v o ρ) ∧ P.Stuck (w' u) v o ρ (P.star (w' u) v o ρ))) ≤
      1 / (residues (G.Λ ρ) : ℝ≥0∞) := by
  have eγ (u) : gamma (w' u) ρ = gamma w ρ := by funext s; simp [gamma, hβ, hb, TensorProduct.add_tmul]
  have eδ (u) : P.delta (w' u) v o ρ = P.delta w v o ρ := by funext s; simp only [delta, final, hY]
  simp only [star, eγ, eδ, P.stuck_iff v _ h.inj h.top]
  by_cases le : spanOf ρ (gamma w ρ) ≤ spanOf ρ (P.delta w v o ρ)
  swap
  · simp [le]
  rw [sup_eq_left.2 le]
  by_cases g0 : gen (spanOf ρ (P.delta w v o ρ)) = 0
  · exact (mean_le _ fun u _ => (ind_neg fun c => c.2 0 (by rw [slope_zero, g0])).le).trans zero_le'
  obtain ⟨s, x, hx⟩ := exists_not_under (gen_mem (spanOf ρ (P.delta w v o ρ))) g0
  obtain ⟨c, hc⟩ := h.unitX
  refine le_trans (mean_ind_mono _ fun u _ a => ?_) (Kind.under_rare (g := gen (spanOf ρ (P.delta w v o ρ)))
    (x₀ := P.slope ρ v w (blindAt w ρ) (o ρ) (Pi.single s x)) (x₁ := -(c * (G.kind ρ).T (x * P.delta w v o ρ s))) fun ⟨y, e⟩ =>
      hx ⟨-(c⁻¹ : (G.Λ ρ)ˣ) * y, by rw [← Units.inv_mul_cancel_left c ((G.kind ρ).T _), ← neg_neg (c * _ : G.Λ ρ), e]; ring⟩)
  have m (ξ) := slope_mem h (w' u) o ξ
  simp only [star, eγ, eδ, sup_eq_left.2 le] at m
  have := under_of_stuck m a.2 (Pi.single s x)
  rw [(P.slope_congr v (hY u)).2, show blindAt (w' u) ρ = blindAt w ρ + fun _ => u ⊗ₜ 1 from funext (hβ u), slope_blind, slope_value h,
    sum_eq_single s (fun s' _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp), Pi.single_eq_same, ← hc] at this
  rwa [mul_neg]
variable (P ρ v) in
/-- The factor of y₀ in the slope, for the true reply to Open. -/
def bend (γ : G.σ → (G.kind ρ).Wide) (s : G.σ) : (G.kind ρ).Wide := (P.top ρ v (P.atX ρ) * P.top ρ v (P.atY ρ)) • γ s -
  (∑ a, (G.kind ρ).T (γ a * (G.kind ρ).eps) * P.zsum ρ v (fun i m => ∑ n ∈ range ((P.blocks ρ).drop (i + 1)).prod,
    P.atNode ρ v (P.atX ρ) i m n * P.atNode ρ v (P.atY ρ) i m n) (P.blocks ρ).length a) ⊗ₜ 1
variable (P ρ v) in
/-- A slot at which this factor generates the ideal of γ. -/
def turn (γ : G.σ → (G.kind ρ).Wide) : G.σ := haveI : Nonempty G.σ := ⟨G.base⟩
  epsilon fun s => ∃ x, ¬ (G.kind ρ).Under (gen (spanOf ρ γ)) ((G.kind ρ).T (x * P.bend ρ v γ s))
theorem exists_lane (ρ : G.Rg) : Nonempty (G.kind ρ).Lane := by
  by_contra c
  have : IsEmpty (G.kind ρ).Lane := not_nonempty_iff.1 c
  have e : (1 : G.P ρ) = 0 := by rw [← (G.kind ρ).inn_one, Subsingleton.elim (1 : (G.kind ρ).Lane → G.V ρ) 0, map_zero]
  exact one_ne_zero (α := G.Λ ρ) (by rw [← map_one (algebraMap (G.P ρ) (G.Λ ρ)), e, map_zero])
theorem T_lane_gamma (w : G.Slotted) : (G.kind ρ).T ((G.kind ρ).right ((G.kind ρ).lane (exists_lane ρ).some) * gamma w ρ G.base) = 0 := by
  simp only [gamma, blindAt, blindValue, dif_pos (exists_lane ρ), Kind.join, mul_sub, mul_sum, Kind.right_mul_tmul, map_sub, map_sum, Kind.T_tmul,
    Ring.tr_lane, Ring.out_one, Pi.one_apply, one_smul, sub_self]
theorem gamma_le_bend (h : P.Runs ρ v) (w : G.Slotted) : spanOf ρ (gamma w ρ) ≤ spanOf ρ (P.bend ρ v (gamma w ρ)) := by
  obtain ⟨c, hc⟩ := h.unitX.mul h.unitY
  generalize e : (∑ a, (G.kind ρ).T (gamma w ρ a * (G.kind ρ).eps) * P.zsum ρ v (fun i m => ∑ n ∈ range ((P.blocks ρ).drop (i + 1)).prod,
    P.atNode ρ v (P.atX ρ) i m n * P.atNode ρ v (P.atY ρ) i m n) (P.blocks ρ).length a) = η
  have T (s x) : (G.kind ρ).T (x * P.bend ρ v (gamma w ρ) s) = c * (G.kind ρ).T (x * gamma w ρ s) - η * (G.kind ρ).T x := by
    rw [bend, e, ← hc, mul_sub, map_sub, mul_smul_comm, map_smul, mul_comm x (_ ⊗ₜ _), Kind.T_left, smul_eq_mul]
  have m : η ∈ spanOf ρ (P.bend ρ v (gamma w ρ)) := by
    have := T_mem (P.bend ρ v (gamma w ρ)) G.base ((G.kind ρ).right ((G.kind ρ).lane (exists_lane ρ).some))
    rw [T, T_lane_gamma, Kind.right, Kind.T_tmul, ← mul_one ((G.kind ρ).lane _), Ring.tr_lane, Ring.out_one] at this
    simpa using this
  refine spanOf_le.2 fun s x => (Ideal.unit_mul_mem_iff_mem _ c.isUnit).1 ?_
  rw [← sub_add_cancel (c * _ : G.Λ ρ) (η * (G.kind ρ).T x), ← T]
  exact Ideal.add_mem _ (T_mem _ _ _) (Ideal.mul_mem_right _ _ m)
/-- **A uniform change of y₀** along the slot turn. -/
theorem open_rare (h : P.Runs ρ v) (w : G.Slotted) (w' : G.Λ ρ → G.Slotted)
    (hY : ∀ u s i n, (P.folded ρ (w' u s) v i).Y n = (P.folded ρ (w s) v i).Y n +
      P.coef ρ v (P.atY ρ) i n • (if s = P.turn ρ v (gamma w ρ) then u ⊗ₜ 1 else 0 : (G.kind ρ).Wide))
    (hβ : ∀ u s t, w' u s ρ (.blind t) = w s ρ (.blind t)) :
    mean (unif (G.Λ ρ)) (fun u => ind (P.Stuck (w' u) v (P.trueOpen (w' u) v) ρ (spanOf ρ (gamma (w' u) ρ)))) ≤ 1 / (residues (G.Λ ρ) : ℝ≥0∞) := by
  have eγ (u) : gamma (w' u) ρ = gamma w ρ := by funext s; simp only [gamma, blindAt, blindValue, hβ]
  simp only [eγ, P.stuck_iff v _ h.inj h.top]
  by_cases g0 : gen (spanOf ρ (gamma w ρ)) = 0
  · exact (mean_le _ fun u _ => (ind_neg fun c => c 0 (by rw [slope_zero, g0])).le).trans zero_le'
  haveI : Nonempty G.σ := ⟨G.base⟩
  obtain ⟨x, hx⟩ : ∃ x, ¬ (G.kind ρ).Under (gen (spanOf ρ (gamma w ρ))) ((G.kind ρ).T (x * P.bend ρ v (gamma w ρ) (P.turn ρ v (gamma w ρ)))) :=
    epsilon_spec (exists_not_under (gamma_le_bend h w (gen_mem _)) g0)
  generalize P.turn ρ v (gamma w ρ) = s at hx hY
  refine le_trans (mean_ind_mono _ fun u _ a => ?_) (Kind.under_rare (x₀ := P.slope ρ v w (gamma w ρ) (P.trueOpen w v ρ) (Pi.single s x)) hx)
  have e (ξ) : P.slope ρ v (w' u) (blindAt (w' u) ρ) (P.trueOpen (w' u) v ρ) ξ = P.slope ρ v (w' u) (gamma w ρ) (P.trueOpen (w' u) v ρ) ξ := by
    rw [blind_split, slope_blind, slope_value h, eγ]; simp [delta, trueOpen]
  simp only [e] at a
  have := under_of_stuck (fun ξ => slope_gamma_mem _ _ _ ξ) a (Pi.single s x)
  convert this using 1
  have r : P.rise ρ v (w' u) (Pi.single s x) = P.rise ρ v w (Pi.single s x) + (u * (G.kind ρ).T x) • fun i m => ∑ n ∈ range ((P.blocks ρ).drop (i + 1)).prod,
      P.atNode ρ v (P.atX ρ) i m n * P.atNode ρ v (P.atY ρ) i m n := by
    funext i m
    simp only [rise, Pi.add_apply, Pi.smul_apply]
    rw [sum_eq_single s (fun s' _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp), sum_eq_single s (fun s' _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
    simp only [side, funext (hY u s i), fold_add, fold_smul, smul_add, sum_add_distrib, if_true, smul_smul, ← sum_smul, mul_add, map_add, Pi.single_eq_same,
      mul_smul_comm, map_smul, smul_eq_mul, atNode, mul_comm x (_ ⊗ₜ _), Kind.T_left]
    ring
  simp only [slope, r, zsum_add, zsum_smul, trueOpen, final, hY, TensorProduct.add_tmul, bend, mul_sub, map_sub, sum_sub_distrib, mul_add, add_mul, map_add,
    sum_add_distrib, mul_comm x (_ ⊗ₜ _), Kind.T_left]
  have a1 : ∑ a, (G.kind ρ).T (gamma w ρ a * (P.top ρ v (P.atY ρ) • (if a = s then u ⊗ₜ 1 else 0 : (G.kind ρ).Wide) *
      P.top ρ v (P.atX ρ) • (Pi.single s x : G.σ → (G.kind ρ).Wide) a)) = u * (G.kind ρ).T (x * (P.top ρ v (P.atX ρ) * P.top ρ v (P.atY ρ)) • gamma w ρ s) := by
    rw [sum_eq_single s (fun s' _ ne => by simp [ne]) (by simp), if_pos rfl, Pi.single_eq_same, ← Kind.T_left]
    simp only [Kind.smul_eq, ← Algebra.TensorProduct.tmul_mul_tmul _ _ (1 : G.P ρ) 1 |>.trans (by rw [one_mul])]
    congr 1; ring
  have a2 (z : G.σ → G.Λ ρ) : ∑ a, (G.kind ρ).T (gamma w ρ a * ((G.kind ρ).eps * (u * (G.kind ρ).T x * z a) ⊗ₜ 1)) =
      u * ((∑ a, (G.kind ρ).T (gamma w ρ a * (G.kind ρ).eps) * z a) * (G.kind ρ).T x) := by
    rw [sum_mul, mul_sum]
    exact sum_congr rfl fun a _ => by rw [← mul_assoc, mul_comm _ (_ ⊗ₜ _), Kind.T_left]; ring
  rw [a1, a2]; ring
end Program
end Setting
end LargeTables
