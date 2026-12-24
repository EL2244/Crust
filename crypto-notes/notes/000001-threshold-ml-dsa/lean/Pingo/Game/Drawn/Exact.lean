import Pingo.Game.Inner.Drawn
import Pingo.Squares.Main
import Pingo.Relation.Joins.Main

/-! # Pingo: the exact draws have the two facts that the step to the game on attempts reads -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function MeasureTheory
open Common Coin Relation JointTest JointTest.Proof
open scoped ENNReal
variable {r : Row} {tw : Twists} {A : Mat} {x : Part}

theorem fix_eq (r tw) : (exact r tw).fix =
    Scores.shift.bind fun u => (look fresh dirOf).map fun y => (leafOf y.1 u, LinearIsometryEquiv.refl _ _, y.2) := by
  rw [fresh, look_map _ (by fun_prop) reads_dir]
  refine congrArg Scores.shift.bind (funext fun u => ?_)
  rw [PMF.map_comp, ← PMF.bind_pure_comp]
  exact congrArg _ (funext fun y => congrArg PMF.pure (Prod.ext (funext fun z => by cases z <;> rfl) rfl))
theorem start_eq (r tw) : (exact r tw).start = (look fresh dirOf).map fun y => (y.1, LinearIsometryEquiv.refl _ _, y.2) := by
  refine ext_mean fun φ => ((mean_map ..).trans (congrArg (mean · _) (fix_eq r tw))).trans ?_
  refine ((mean_bind ..).trans (mean_congr _ fun u _ => mean_map ..)).trans 
    ((mean_const _ (mean (look fresh dirOf) fun y => φ (y.1, LinearIsometryEquiv.refl _ _, y.2))).trans (mean_map ..).symm)
theorem look_joined (μ : Measure (Glaze.Vec 257 × ℝ)) [IsProbabilityMeasure μ] (u σ : ℤ) :
    look (joined μ u σ) dirOf = (look μ dirOf).map fun r => (r.1, joined r.2 u σ) := by
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := μ) measurable_fst.aemeasurable).2 inferInstance
  refine (look_prod _ _ reads_dir').trans ?_
  rw [look_map μ measurable_fst reads_dir', PMF.map_comp]; rfl

/-- A run of the exact draws, from the direction and the radius in reals. -/
theorem mean_run (hr : Lasting.OnLine r) (hA : Smooths A) (hx : x.Passes r) (w u c) (F : Nonce × ℤ × (Fin 257 → ℤ) × ℤ → ℝ≥0∞) :
    mean ((exact r tw).run A x w u c) F = ∫⁻ z, mean (dirOf z) (fun a => mean (nonceOf r A x (tw.turn w) z) fun y =>
      mean (scoreOf r x c (tw.turn w) z) fun n => F (y, n, a, ⌊2 ^ 112 * z.2⌋)) ∂joined fresh u (tw.shift w) := by
  have N := reads_nonce hr hA hx (tw.turn w)
  have S := reads_score (r := r) (x := x) c (tw.turn w)
  have m₀ (y n a) : Measurable fun z : Glaze.Vec 257 × ℝ => F (y, n, a, ⌊2 ^ 112 * z.2⌋) :=
    (Measurable.of_discrete (f := fun ϱ : ℤ => F (y, n, a, ϱ))).comp (Int.measurable_floor.comp (by fun_prop))
  have m₁ (y a) := measurable_mean S (φ := fun z n => F (y, n, a, ⌊2 ^ 112 * z.2⌋)) fun n => m₀ y n a
  have m₂ (a) := measurable_mean N (φ := fun z y => mean (scoreOf r x c (tw.turn w) z) fun n => F (y, n, a, ⌊2 ^ 112 * z.2⌋))
    fun y => m₁ y a
  rw [← mean_look_lintegral _ reads_dir m₂, look_joined, mean_map]
  simp only [Draws.run, mean_bind', mean_pure']
  refine ((congrArg (mean · _) (start_eq r tw)).trans (mean_map ..)).trans (mean_congr _ fun s hs => ?_)
  haveI := look_prob _ reads_dir s hs
  rw [← mean_look_lintegral _ N fun y => m₁ y s.1]
  refine (mean_map (look (joined s.2 u (tw.shift w)) (nonceOf r A x (tw.turn w))) _ _).trans (mean_congr _ fun y hy => ?_)
  haveI := look_prob _ N y hy
  rw [← mean_look_lintegral _ S fun n => m₀ y.1 n s.1]
  refine (mean_map (look y.2 (scoreOf r x c (tw.turn w))) _ _).trans (mean_congr _ fun n hn => ?_)
  haveI := look_prob _ S n hn
  exact (mean_mix _ reads_radius _).trans (by simp only [radiusOf, mean_pure'])

/-- The radius lies in the shell of the rank. -/
def InShell (u σ : ℤ) (ϱ : ℝ) : Prop :=
  ϱ ∈ Set.Ioc (max 8 (Scores.edge 257 (Scores.shell (Scores.rank u σ)))) (Scores.reach 257 (Scores.shell (Scores.rank u σ)))
theorem fresh_unit : ∀ᵐ z ∂fresh, ‖z.1‖ = 1 :=
  (ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_const)).2 (Glaze.sphereLaw_ae_norm 257)
theorem joined_ae {μ : Measure (Glaze.Vec 257 × ℝ)} [IsProbabilityMeasure μ] (h : ∀ᵐ z ∂μ, ‖z.1‖ = 1) (u σ : ℤ) :
    ∀ᵐ z ∂joined μ u σ, ‖z.1‖ = 1 ∧ InShell u σ z.2 := by
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := μ) measurable_fst.aemeasurable).2 inferInstance
  have a : ∀ᵐ v ∂μ.map Prod.fst, ‖v‖ = 1 :=
    (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)).2 h
  have b : ∀ᵐ ϱ ∂radiusLaw (Scores.shell (Scores.rank u σ)), InShell u σ ϱ := ProbabilityTheory.ae_cond_mem measurableSet_Ioc
  exact Filter.Eventually.and (measurePreserving_fst.quasiMeasurePreserving.ae a) (measurePreserving_snd.quasiMeasurePreserving.ae b)

theorem exactDrawn_on : ∀ Γ : Family, Lasting.OnLine Γ.row → Γ.draws = exact Γ.row Γ.tw → Γ.tw.Fit → Γ.Drawn := by
  rintro ⟨r, places, tw, draws, X, deal, rules⟩ hr e fit
  obtain rfl : draws = exact r tw := e
  refine ⟨?_, fun A x w u c y n sums known hA hx hc void hu hk => ?_⟩
  · show (exact r tw).fix = _
    refine ext_mean fun φ => (congrArg (mean · φ) (fix_eq r tw)).trans ?_
    simp only [mean_bind', mean_pure']
    refine (mean_bind ..).trans (mean_congr _ fun u _ => (mean_map ..).trans ?_)
    exact ((congrArg (mean · fun a => φ (leafOf a.1 u, a.2)) (start_eq r tw)).trans (mean_map ..)).symm
  intro o
  let P : Relation.Public := ⟨c, tw.matrix w, tw.shift w, o⟩
  show mean ((exact r tw).run A x w u c) _ ≤ _ * mean ((exact r tw).run A x w u c) _
  rw [mean_run hr hA hx, mean_run hr hA hx, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono_ae ((joined_ae fresh_unit u (tw.shift w)).mono fun z hz => ?_)
  simp only [mean_const, ← mean_mul]
  rw [mean_comm]
  refine mean_mono _ fun y' _ => ?_
  rw [mean_comm]
  refine mean_mono _ fun n' hn => ?_
  by_cases q : y' = y ∧ n' = n
  swap
  · exact (mean_le _ fun a _ => (ind_mono fun h => q ⟨h.1, h.2.1⟩).trans_eq ind_false).trans zero_le
  obtain ⟨rfl, rfl⟩ := q
  let e : Squares.Exact := ⟨x.kappa, z.1, u, z.2, n', sums⟩
  have d : e.Drawn r P (tw.turn w) (Scores.reach 257) (x.party r P.c) := by
    refine ⟨⟨rfl, rfl, rfl⟩, (hr.honest_of hA hx hc).1.2.2.1, hz.1, ⟨le_trans ?_ hz.2.1.le, hz.2.2⟩,
      ((Scores.Proof.rounding _).2.1 _ hn).le, hu, (fit w).1, rfl⟩
    refine max_le_max le_rfl (le_of_eq ?_)
    show (if Scores.shell (Scores.rank u P.shift) = 0 then 0 else Scores.reach 257 (Scores.shell (Scores.rank u P.shift) - 1)) = _
    split_ifs with z
    · rw [z, Scores.Proof.edge_zero (by norm_num)]
    · rw [Scores.reach, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 z)]
  have := (Squares.completeExact r P e _ _ _ _ known hr.tuned Relation.quantiles.1 ((fit w).2 void) d hk).2
  rw [← mean_ind] at this
  simp only [true_and, and_self, ind_true, mul_one]
  exact this
theorem exactDrawn : ExactDrawn := fun Γ hr => exactDrawn_on Γ hr

theorem _root_.Pingo.Family.Proper.sound {Γ : Family} {C h deal} (p : Γ.Proper C h deal) : Γ.Sound C h deal :=
  ⟨p.row, p.few, exactDrawn Γ p.row p.draws p.twists, p.twists, p.deal, p.fits⟩
end Pingo.Game
