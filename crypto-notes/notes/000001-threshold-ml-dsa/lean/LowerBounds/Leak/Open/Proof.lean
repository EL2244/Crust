import LowerBounds.Leak.Open.Statement
import LowerBounds.Leak.Proof.Standard
/-! # The whole key from the messages: proofs -/
noncomputable section
namespace LowerBounds.Leak.Open
open Classical Finset Common
open scoped ENNReal NNReal
attribute [local irreducible] LowerBounds.Leak.Ball Common.Ball sampleInBall

theorem look_eq (A : Mat) (s y o : Pair) {c : Poly} {S B : ℕ} (hc : c ∈ Ball 49) (hs : size s.2 ≤ S) (hy : size y.2 ≤ B)
    (h : B + 49 * S ≤ (q - 1) / 2) : look A (image A s) (o, messages A s (y + o) c) = (c, y.2 + scale c s.2) := by
  have e : image A (y + o) + scale c (image A s) - A.app (modq ((y + o).1 + scale c s.1)) - modq o.2 =
      modq (y.2 + scale c s.2) := by
    simp only [Common.image, Prod.fst_add, Prod.snd_add, modq_add', Common.modq_scale, Common.app_add, Common.app_scale,
      Common.scale_add]
    abel
  simp only [look, messages, e]
  rw [centred_modq]
  have h4 := (size_scale_ball hc _).trans (Nat.mul_le_mul_left 49 hs)
  exact (size_add_le _ _).trans ((add_le_add hy h4).trans (h.trans (by norm_num)))

theorem key_holds : Key := by
  intro Q S B v St α P st ν y own A s hQ hv0 hν hA hs1 hs2 hB hv
  refine (MeasureTheory.measure_mono ?_).trans
    (averaging 6 49 Q S B v St α P st ν (fun a => (y a).2) s.2 (by norm_num) hQ hv0 hν hs2 hv)
  rintro L ⟨hne, hL⟩
  refine ⟨fun h => hne ?_, hL⟩
  have e : (view A s y own L).map (look A (image A s)) = shown (fun a => (y a).2) s.2 L := by
    rw [view, shown, List.map_map]
    exact List.map_congr_left fun p hp => look_eq A s _ _ (hL p hp).1 hs2 (hL p hp).2 hB
  simp only [recover, e, h]
  exact Prod.ext (wholeKey A s hA hs1) rfl

theorem mean_draw (σ1 σ2 : ℝ) (μ : PMF Pair) (g : Vec 6 ℤ → ℝ≥0∞) :
    mean ((gaussian σ1 σ2 μ).draw ()) (fun p => g p.1.1.2) = mean (each _ fun _ => gauss σ2) g := by
  simp only [gaussian, mean_bind, mean_map, mean_const]
  rw [Gauss.mean_gauss₂]
  simp only [mean_const]

set_option exponentiation.threshold 400 in
/-- The bound for a Gaussian hidden part, from a bound on the mean's error and one on the tail. -/
theorem closed (Q S B : ℕ) (σ1 σ2 : ℝ) (w : ℝ≥0) (μ : PMF Pair) (A : Mat) (s : Pair) (h0 : 0 < σ2) (hσ : σ2 ≤ w) (hQ0 : 0 < Q)
    (hQ : Q ≤ 2 ^ 40) (hA : Function.Injective A.app) (hs1 : size s.1 ≤ (q - 1) / 2) (hs2 : size s.2 ≤ S)
    (hB : B + 49 * S ≤ (q - 1) / 2) (h3 : ENNReal.ofReal (bound 6 49 Q ((w ^ 2 : ℝ≥0) : ℝ) S B) ≤ 1 / (16 : ℕ))
    (ht : 57 * (2 * (w : ℝ) ^ 2) ≤ ((B : ℝ) + 1) ^ 2) :
    ((gaussian σ1 σ2 μ).run ballLaw Q ()).toOuterMeasure
      {L | recover A (image A s) (view A s Prod.fst Prod.snd L) ≠ s} ≤ 1 / 15 := by
  set U := PMF.uniformOfFinset Common.Ball Ball_nonempty
  have hw : (0 : ℝ) < w := h0.trans_le hσ
  have hsq : σ2 ^ 2 ≤ (w : ℝ) ^ 2 := by gcongr
  have hN2 : (Q : ℝ≥0∞) ≤ 2 ^ 40 := by exact_mod_cast hQ
  have h1 := key_holds Q S B (w ^ 2) Unit _ (gaussian σ1 σ2 μ) () U Prod.fst Prod.snd A s hQ0
    (pow_pos (by exact_mod_cast hw) 2) fair_uniform hA hs1 hs2 hB fun _ i => by
      refine (mean_draw σ1 σ2 μ fun x => ENNReal.ofReal ((x i : ℝ) ^ 2)).le.trans ?_
      rw [Gauss.mean_each_coord (fun _ => gauss σ2) i fun x => ENNReal.ofReal ((x : ℝ) ^ 2), ← ENNReal.ofReal_coe_nnreal]
      exact (gauss_meanSq h0).trans (ENNReal.ofReal_le_ofReal (by push_cast; exact hsq))
  have h4 := run_exists_le (gaussian σ1 σ2 μ) U (fun r => B < size r.1.2) (δ := 1 / (2 ^ 60 : ℕ)) (fun _ => by
    rw [← mean_ind_set]
    refine (mean_draw σ1 σ2 μ fun x => Common.ind (B < size x)).le.trans ((Gauss.size_tail h0.ne' _).trans ?_)
    rw [neg_div]
    refine exp_small 57 0 _ (by norm_num) le_rfl ?_ (by norm_num)
    rw [le_div_iff₀ (by positivity)]; push_cast; linarith only [ht, hsq]) Q ()
  have h5 : ((gaussian σ1 σ2 μ).run U Q ()).toOuterMeasure
      {L | recover A (image A s) (view A s Prod.fst Prod.snd L) ≠ s} ≤ 1 / (16 : ℕ) + Q * (1 / (2 ^ 60 : ℕ)) := by
    rw [← PMF.toOuterMeasure_apply_inter_support]
    refine (MeasureTheory.measure_mono ?_).trans
      ((MeasureTheory.measure_union_le _ _).trans (add_le_add (h1.trans h3) h4))
    rintro L ⟨hne, hL⟩
    by_cases h : ∃ p ∈ L, B < size p.1.1.2
    · exact Or.inr h
    · refine Or.inl ⟨hne, fun p hp => ⟨?_, not_lt.1 fun x => h ⟨p, hp, x⟩⟩⟩
      have := (mem_of_mem_run _ _ _ _ L hL p hp).1
      rwa [PMF.mem_support_uniformOfFinset_iff, ← ball_49] at this
  have h6 : excess ((gaussian σ1 σ2 μ).run ballLaw Q ()) ((gaussian σ1 σ2 μ).run U Q ()) ≤ 2 ^ 40 * (1 / 2 ^ 400) := by
    refine (excess_run _ _ _ Q ()).trans ?_
    rw [excess_comm]
    exact mul_le_mul' hN2 excess_ballLaw
  refine (event_le_add_excess _ _ _).trans
    ((add_le_add (h5.trans (add_le_add le_rfl (mul_le_mul' hN2 le_rfl))) h6).trans ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul]
  norm_num

theorem key65_holds : Key65 := by
  intro Q σ1 σ2 μ A s h0 h hQ hA hs1 hs2
  rcases h with ⟨hσ, h1⟩ | ⟨hσ, h1⟩
  · have hN1 : (2 : ℝ) ^ 30 ≤ Q := by exact_mod_cast h1
    refine closed Q 128 (2 ^ 18) σ1 σ2 24500 μ A s h0 (by simpa using hσ) (by omega) hQ hA hs1 hs2 (by norm_num) ?_ (by norm_num)
    rw [bound, neg_div]
    refine exp_small 10 0.865 16 (by norm_num) (by norm_num) ?_ (by norm_num)
    rw [le_div_iff₀ (by positivity)]; push_cast; linarith
  · have hN1 : (2 : ℝ) ^ 26 ≤ Q := by exact_mod_cast h1
    refine closed Q 128 (2 ^ 16) σ1 σ2 5943 μ A s h0 (by simpa using hσ) (by omega) hQ hA hs1 hs2 (by norm_num) ?_ (by norm_num)
    rw [bound, neg_div]
    refine exp_small 10 0.865 16 (by norm_num) (by norm_num) ?_ (by norm_num)
    rw [le_div_iff₀ (by positivity)]; push_cast; linarith

end LowerBounds.Leak.Open
