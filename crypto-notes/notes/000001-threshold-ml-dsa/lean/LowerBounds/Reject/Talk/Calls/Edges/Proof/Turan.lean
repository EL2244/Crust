import LowerBounds.Reject.Talk.Calls.Edges.Statement
import LowerBounds.Reject.Talk.Calls.Proof.Bound
import LowerBounds.Reject.Talk.Calls.Proof.Numbers
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
/-! # Edges by Turán's theorem -/
namespace LowerBounds.Reject.Talk
open Real Finset
open LowerBounds.Reject.Gauss
open scoped ENNReal

/-- A graph on 17 points with no independent set above `r` has many edges. -/
theorem edges_ge (G : SimpleGraph (Fin 17)) (r m : ℕ) (h : ∀ I : Finset (Fin 17), G.IsIndepSet I → #I ≤ r)
    (hm : (17 ^ 2 - (17 % r) ^ 2) * (r - 1) / (2 * r) + (17 % r).choose 2 + m ≤ 136) : m ≤ G.edgeSet.ncard := by
  classical
  have cf : Gᶜ.CliqueFree (r + 1) := fun s hs => by
    rw [SimpleGraph.isNClique_compl] at hs
    have := h s hs.1; have := hs.2; omega
  have h1 := cf.card_edgeFinset_le
  simp only [Fintype.card_fin, SimpleGraph.turanNumber_eq] at h1
  have h2 : #G.edgeFinset + #Gᶜ.edgeFinset = 136 := by
    have := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin 17)
    rw [← card_union_of_disjoint (SimpleGraph.disjoint_edgeFinset.2 disjoint_compl_right)]
    refine Eq.trans (congrArg _ ?_) this
    ext e
    rw [mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
      ← Set.mem_union, ← SimpleGraph.edgeSet_sup, sup_compl_eq_top]
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- A graph on 17 points with few edges has an independent set of size `r + 1`. -/
theorem exists_indep (G : SimpleGraph (Fin 17)) (r m : ℕ) (h : ¬m ≤ G.edgeSet.ncard)
    (hm : (17 ^ 2 - (17 % r) ^ 2) * (r - 1) / (2 * r) + (17 % r).choose 2 + m ≤ 136) :
    ∃ I : Finset (Fin 17), #I = r + 1 ∧ G.IsIndepSet I := by
  by_contra hc
  refine h (edges_ge _ r m (fun I hI => ?_) hm)
  by_contra hlt
  obtain ⟨I', hI', e⟩ := exists_subset_card_eq (s := I) (n := r + 1) (by omega)
  exact hc ⟨I', e, hI.mono (by exact_mod_cast hI')⟩

variable {D Ω Msg C Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ] [Countable Msg] [Countable C]
  {P : Calls 17 11 256 1 D Ω Msg C Γ}

/-- Sets of size `a` inside `B` in which no pair meets hold the chance of a pass under 1/134. -/
theorem not_indep (hP : P.Ok) (h : Mldsa65 P.toSetting) (hk : P.KeyFree (1 / 2 ^ 64)) (hp : 1 / 134 ≤ P.pass)
    {a b : ℕ} {β s κ : ℝ} {I : D → Finset (Fin 17)} {B : Finset (Fin 17)} (hB : ∀ d, I d ⊆ B) (hb : #B = b)
    (ha : ∀ d, #(I d) = a) (hI : ∀ d, (P.meetAt d).IsIndepSet (I d))
    (hβ : ∀ I : Finset (Fin 17), #I = a → ∀ q, ∑ j ∈ I, P.share j q ≤ β) (h0 : 0 ≤ a / β)
    (hs : s ^ 2 ≤ 0.96465 * (a / β)) (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2) (hκ : κ ≤ level 7.96 * s * 0.020277)
    (hT : b * (0.007941 : ℝ) < 1)
    (hc : 1 * ((135 : ℕ) : ℝ) ≤ ((∑ i ∈ range 10, κ ^ i / i.factorial) * (1 - 0.007941)) ^ a * (1 - b * 0.007941)) :
    False := by
  subst hb
  have hL : P.Leaves fun d (_ : Fin 1) => I d := fun d x γ l k hpass => ⟨0, fun c i hi j hj a b => by
    by_contra hij
    exact hI d hi hj hij ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hij, .inl ⟨x, γ, l, k, c, hpass, a, b⟩⟩)⟩
  have hT' : #B * gain (1 / 2 ^ 64) 7.96 ≤ #B * 0.007941 := mul_le_mul_of_nonneg_left gain_mid (Nat.cast_nonneg _)
  have key : P.pass ≤ 1 / ((135 : ℕ) : ℝ≥0∞) := by
    refine (Calls.by_size (Calls.premises65 hP h hk (by norm_num) gain_mid (by norm_num) hκ0 hκ2) (fun d _ => hB d) hL
      (hT'.trans_lt hT) (fun d _ => ha d) (fun d _ => hβ _ (ha d)) (kappa_at (by norm_num) h0 hs hκ)).trans ?_
    rw [← ofReal_one_div (by norm_num : 0 < 135), Nat.cast_one, mul_one]
    exact ENNReal.ofReal_le_ofReal (count_at gain_mid (Nat.cast_nonneg _) hκ0 one_pos (by norm_num) (by norm_num) hT hc)
  have := hp.trans key
  rw [one_div, one_div, ENNReal.inv_le_inv] at this
  exact absurd (by exact_mod_cast this : 135 ≤ 134) (by omega)

theorem edges17_holds : Edges17 := by
  intro D Ω Msg C Γ _ _ _ _ _ P hP h hk hp
  refine ⟨fun he => ?_, ?_, ?_⟩ <;> by_contra hn
  · choose I ha hI using fun d => exists_indep (P.meetAt d) 7 13 (fun e => hn ⟨d, e⟩) (by decide)
    refine not_indep hP h hk hp (B := univ) (b := 17) (β := ((7 + 1 : ℕ) : ℝ) / 17) (s := 4.049574) (κ := 0.663621)
      (fun _ => subset_univ _) (by simp) ha hI (fun I e => e ▸ Calls.share_le_equal he I) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [level, sum_range_succ, Nat.factorial]
  · choose I ha hI using fun d => exists_indep (P.meetAt d) 10 7 (fun e => hn ⟨d, e⟩) (by decide)
    refine not_indep hP h hk hp (B := univ) (b := 17) (β := 1) (s := 3.2574) (κ := 0.5338)
      (fun _ => subset_univ _) (by simp) ha hI (fun I _ => Calls.share_le_one h.1 I) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [level, sum_range_succ, Nat.factorial]
  · obtain ⟨I, ha, hI⟩ := exists_indep P.meet 9 8 hn (by decide)
    refine not_indep hP h hk hp (I := fun _ => I) (B := I) (β := 1) (s := 3.105881) (κ := 0.50897)
      (fun _ => Subset.refl _) ha (fun _ => ha) (fun d i hi j hj e a => hI hi hj e (le_iSup P.meetAt d a))
      (fun I _ => Calls.share_le_one h.1 I) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [level, sum_range_succ, Nat.factorial]

end LowerBounds.Reject.Talk
