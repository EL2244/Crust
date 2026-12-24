import MoulinHelped.Release.Statement
/-! # Proofs for conditional release -/
noncomputable section
namespace MoulinHelped.Release.Proof
open Common Classical Finset
open scoped ENNReal
variable {K J I α : Type} [Field K] [Fintype K] [Fintype J] [Fintype I]

/-- What the proof keeps of an attempt: gap, value and the report with no error. -/
abbrev Kept (K J I : Type) := List (Option ((J → K) × (I → K) × K))
def toReal (Δ : J → K) (t : Kept K J I) : List (Option (K × (I → K))) := t.map (·.map fun y => (∑ j, Δ j * y.1 j - y.2.2, y.2.1))
def toSim (t : Kept K J I) : List (Option (K × Option (I → K))) := t.map (·.map fun y => (y.2.2, if y.1 = 0 then some y.2.1 else none))

theorem hit {x : J → K} (hx : x ≠ 0) (c : K) : mean (unif (J → K)) (fun Δ => ind (∑ j, Δ j * x j + c = 0)) = 1 / Fintype.card K := by
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 hx
  have same (b : K) : mean (unif (J → K)) (fun Δ => ind (∑ j, Δ j * x j + b = 0)) = mean (unif (J → K)) fun Δ => ind (∑ j, Δ j * x j + c = 0) := by
    rw [← mean_unif_equiv (Equiv.addRight (Pi.single j₀ ((c - b) / x j₀)))]
    refine mean_congr _ fun Δ _ => ind_congr ?_
    have hj' : x j₀ ≠ 0 := hj
    simp only [Equiv.coe_addRight, Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true,
      div_mul_cancel₀ _ hj', add_assoc, sub_add_cancel]
  have all : ∑ b : K, mean (unif (J → K)) (fun Δ => ind (∑ j, Δ j * x j + b = 0)) = 1 := by
    rw [← mean_sum]
    refine (mean_congr _ fun Δ _ => ?_).trans (mean_const _ 1)
    rw [sum_eq_single (-∑ j, Δ j * x j) (fun b _ hb => ind_neg fun h => hb (eq_neg_of_add_eq_zero_right h)) (by simp), ind_pos (add_neg_cancel _)]
  simp only [same, sum_const, card_univ, nsmul_eq_mul] at all
  rw [one_div]; exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact all)

theorem hides (z : I → K) {c : K} (hc : c ≠ 0) (g : (I → K) → ℝ≥0∞) :
    mean (unif (I → K)) (fun a => g fun i => z i + a i * c) = mean (unif (I → K)) g :=
  mean_unif_equiv (Equiv.piCongrRight fun i => (Equiv.mulRight₀ c hc).trans (Equiv.addLeft (z i))) g

theorem step (A : Prog (Ask K J I) Ans α) (g : α → ℝ≥0∞) (hg : ∀ a, g a ≤ 1) : ∀ n (t : Kept K J I), A.Calls Ask.isRelease n →
    mean (unif (J → K)) (fun Δ => mean (lawWith (real (unif K) Δ) A (toReal Δ t)) fun r => g r.1) ≤
      mean (lawWith sim A (toSim t)) (fun r => g r.1) + n / Fintype.card K := by
  induction A with
  | ret a => intro n t _; simp [lawWith, mean_pure, mean_const]
  | draw p k ih =>
    intro n t h
    simp only [lawWith, mean_bind]
    rw [mean_comm, ← mean_add_const]
    exact mean_mono _ fun b _ => ih b n t (h b)
  | ask y k ih =>
    intro n t h
    cases y with
    | check x e z =>
      simp only [lawWith, mean_bind, real, sim, mean_map]
      have e1 (Δ : J → K) : (mean (unif K) fun φ => mean (lawWith (real (unif K) Δ) (k (∑ j, Δ j * x j + e - φ)) (toReal Δ t ++ [some (φ, z)])) fun r => g r.1) =
          mean (unif K) fun o => mean (lawWith (real (unif K) Δ) (k o) (toReal Δ (t ++ [some (x, z, o - e)]))) fun r => g r.1 := by
        rw [← mean_unif_equiv (Equiv.subLeft (∑ j, Δ j * x j + e))]
        refine mean_congr _ fun o _ => ?_
        simp only [Equiv.subLeft_apply, sub_sub_cancel, toReal, List.map_append, List.map_cons, List.map_nil, Option.map_some]
        congr 6; ring
      simp only [e1]
      rw [mean_comm, ← mean_add_const]
      refine mean_mono _ fun o _ => (ih o n _ (by simpa [Ask.isRelease] using h.2 o)).trans (le_of_eq ?_)
      simp [toSim]
    | release m o' =>
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := h.1; simp [Ask.isRelease] at this; omega⟩
      have hk (u) : (k u).Calls Ask.isRelease n := by simpa [Ask.isRelease] using h.2 u
      have up : (n : ℝ≥0∞) / Fintype.card K + 1 / Fintype.card K = ((n + 1 : ℕ) : ℝ≥0∞) / Fintype.card K := by
        rw [← ENNReal.add_div]; simp
      have r1 (Δ : J → K) : (toReal Δ t)[m]?.join = t[m]?.join.map fun y => (∑ j, Δ j * y.1 j - y.2.2, y.2.1) := by
        simp only [toReal, List.getElem?_map]; cases t[m]? <;> simp
      have s1 : (toSim t)[m]?.join = t[m]?.join.map fun y => (y.2.2, if y.1 = 0 then some y.2.1 else none) := by
        simp only [toSim, List.getElem?_map]; cases t[m]? <;> simp
      have r2 (Δ : J → K) : (toReal Δ t).set m none = toReal Δ (t.set m none) := by simp [toReal, List.map_set]
      have s2 : (toSim t).set m none = toSim (t.set m none) := by simp [toSim, List.map_set]
      simp only [lawWith, mean_bind, real, sim, r1, s1]
      cases t[m]?.join with
      | none =>
        simp only [Option.map_none, mean_pure]
        exact (ih 0 n t (hk 0)).trans (add_le_add le_rfl (up ▸ le_self_add))
      | some y =>
        obtain ⟨x, z, c⟩ := y
        simp only [Option.map_some, mean_map, r2, s2]
        set F := fun (Δ : J → K) (u : I → K) => mean (lawWith (real (unif K) Δ) (k u) (toReal Δ (t.set m none))) fun r => g r.1 with hF
        have tail : mean (unif (J → K)) (fun Δ => mean (unif (I → K)) (F Δ)) ≤
            mean (unif (I → K)) (fun u => mean (lawWith sim (k u) (toSim (t.set m none))) fun r => g r.1) + n / Fintype.card K := by
          rw [mean_comm, ← mean_add_const]; exact mean_mono _ fun u _ => ih u n _ (hk u)
        by_cases hx : x = 0
        · subst hx
          by_cases ho : o' = c
          · subst ho
            simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_sub, neg_add_cancel, add_zero, if_true, Option.getD_some, mean_const]
            exact (ih z n _ (hk z)).trans (add_le_add le_rfl (up ▸ le_self_add))
          · simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_sub, if_neg ho]
            refine le_trans (le_of_eq (mean_congr _ fun Δ _ => hides z (fun e => ho (by linear_combination e)) (F Δ))) ?_
            exact tail.trans (add_le_add le_rfl (up ▸ le_self_add))
        · simp only [if_neg hx, Option.getD_none, ite_self]
          rw [← up, ← add_assoc, ← hit hx (o' - c)]
          refine le_trans ?_ (add_le_add tail le_rfl)
          rw [← mean_add]
          refine mean_mono _ fun Δ _ => ?_
          by_cases hc : ∑ j, Δ j * x j + (o' - c) = 0
          · rw [ind_pos hc]
            exact le_add_left (mean_le_one _ fun a => mean_le_one _ fun r => hg _)
          · exact (hides z (fun e => hc (by linear_combination e)) (F Δ)).le.trans le_self_add

theorem claim : Claim := fun K J I α _ _ _ _ A n S h => by
  have one := step A (fun a => ind (S a)) (fun _ => ind_le_one _) n [] h
  have two := step A (fun a => ind (¬ S a)) (fun _ => ind_le_one _) n [] h
  refine ⟨one, ?_⟩
  have hr : realChance (unif _) (unif _) A S + mean (unif (J → K)) (fun Δ => mean (lawWith (real (unif K) Δ) A []) fun r => ind (¬ S r.1)) = 1 := by
    rw [realChance, ← mean_add]
    exact (mean_congr _ fun Δ _ => mean_ind_add_not _ _).trans (mean_const _ 1)
  have hs : simChance A S + mean (lawWith sim A []) (fun r => ind (¬ S r.1)) = 1 := mean_ind_add_not _ _
  refine (ENNReal.add_le_add_iff_right (mean_ind_ne_top (lawWith sim A []) fun r => ¬ S r.1)).1 ?_
  rw [hs, ← hr, add_assoc, add_comm ((n : ℝ≥0∞) / _)]
  exact add_le_add le_rfl two

theorem apart : Apart := fun k K _ _ _ Z hZ d b => by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; simp [gap]⟩
  have hb : b = 1 := by
    by_contra hb
    have : algebraMap k K (b - 1) ≠ 0 := (map_ne_zero _).2 (sub_ne_zero.2 hb)
    refine hZ ⟨-d / (b - 1), ?_⟩
    rw [map_div₀, div_eq_iff this, map_neg, map_sub, map_one]
    unfold gap at h; linear_combination -h
  subst hb
  exact ⟨by simpa [gap] using h, rfl⟩

theorem cardK : Fintype.card MacField.K = Moulin.P ^ 4 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr MacField.coords.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
theorem cardKq : Fintype.card MacField.Kq = Common.q ^ 8 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr MacField.coordsq.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
theorem small {m e : ℕ} (h : 32 * 2 ^ e ≤ m) : ((32 : ℕ) : ℝ≥0∞) / m ≤ 1 / 2 ^ e := by
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_div, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness))]
  exact_mod_cast h
theorem atSize : AtSize := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    have b0 : MacField.basisK 0 = 1 := by simp [MacField.basisK]; exact pow_zero _
    have b1 : MacField.basisK 1 = AdjoinRoot.root _ := by simp [MacField.basisK]; exact pow_one _
    have e : y • MacField.basisK 0 = MacField.basisK 1 := by rw [b0, b1, ← hy, Algebra.algebraMap_eq_smul_one]
    have := congrArg (fun w => MacField.basisK.repr w 1) e
    simp at this
  · rw [cardK]; exact small (by norm_num [Moulin.P])
  · rw [cardKq]; exact small (by norm_num [Common.q])

theorem run_once (law : PMF (J → K)) (x : J → K) (e : K) (z : I → K) : realChance law (unif _) (once x e z) (· = z) =
    mean law fun Δ => mean (unif (I → K)) fun a => ind ((fun i => z i + a i * (∑ j, Δ j * x j + e)) = z) := by
  simp [realChance, once, lawWith, real, mean_bind, mean_map, mean_const]
theorem sim_once {x : J → K} (hx : x ≠ 0) (e : K) (z : I → K) : simChance (once x e z) (· = z) = 1 / Fintype.card (I → K) := by
  simp only [simChance, once, lawWith, sim, mean_bind, mean_map, mean_pure, if_neg hx, List.nil_append, List.getElem?_cons_zero, Option.join_some,
    Option.getD_none, ite_self, mean_const]
  rw [mean_ind_eq, unif_apply, one_div]
theorem opens {law : PMF (J → K)} {x : J → K} {e : K} (z : I → K) (h : ∀ Δ ∈ law.support, ∑ j, Δ j * x j + e = 0) :
    realChance law (unif _) (once x e z) (· = z) = 1 := by
  rw [run_once]
  refine (mean_congr _ fun Δ hΔ => ?_).trans (mean_const _ 1)
  simp [h Δ hΔ, ind_pos, mean_const]

theorem honest : Honest := fun K J I _ _ _ _ x z => ⟨opens z (by simp), fun hx => by
  have := (claim K J I _ (once x 0 z) 1 (· = z) (by simp [once, Prog.Calls, Ask.isRelease])).1
  rwa [sim_once hx, Nat.cast_one] at this⟩
theorem noFactor : NoFactor := fun K I _ _ _ z => opens z (by simp [gap])
theorem knownKey : KnownKey := fun K J I _ _ _ _ Δ x z => opens z (by simp)
theorem guessed {x : J → K} (hx : x ≠ 0) (e : K) (z : I → K) : 1 / Fintype.card K ≤ realChance (unif _) (unif _) (once x e z) (· = z) := by
  rw [run_once, ← hit hx e]
  refine mean_mono _ fun Δ _ => ?_
  by_cases h : ∑ j, Δ j * x j + e = 0
  · rw [h]; simp [ind_pos, mean_const]
  · rw [ind_neg h]; exact zero_le
theorem guess : Guess := fun _ _ _ _ _ _ _ _ e z hx => ⟨guessed hx e z, sim_once hx e z⟩
theorem oneMask : OneMask := fun K J I _ _ _ _ φ x z => by
  simp [realChance, lawWith, real, mean_map, mean_const, PMF.pure_map, ind_pos]
end MoulinHelped.Release.Proof
