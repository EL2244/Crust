import LowerBounds.Copies.Proof.SecretSets
/-! # Secret rules: proofs of the bounds on blocked batches -/
noncomputable section
namespace LowerBounds.Copies.Secret
open Finset Equiv Classical

variable {Ω S : Type} [Fintype Ω] {μ : Ω → ℝ} {ε : ℝ} {N f : ℕ}

theorem chance_eq (μ : Ω → ℝ) (A : Ω → Prop) : chance μ A = ∑ ω, if A ω then μ ω else 0 := by
  rw [chance, sum_filter]

theorem chance_nonneg (hμ : IsDist μ) (A : Ω → Prop) : 0 ≤ chance μ A := sum_nonneg fun ω _ => hμ.1 ω

theorem chance_mono (hμ : IsDist μ) {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : chance μ A ≤ chance μ B :=
  sum_le_sum_of_subset_of_nonneg (fun ω hω => by simpa using h ω (by simpa using hω)) fun ω _ _ => hμ.1 ω

theorem given_mem (hμ : IsDist μ) (state : Ω → S) (A : Ω → Prop) (ω : Ω) :
    0 ≤ given μ state A ω ∧ given μ state A ω ≤ 1 :=
  ⟨div_nonneg (chance_nonneg hμ _) (chance_nonneg hμ _),
    div_le_one_of_le₀ (chance_mono hμ fun _ h => h.1) (chance_nonneg hμ _)⟩

/-- The mean of the chance given the state is the chance. -/
theorem mean_given (hμ : IsDist μ) (state : Ω → S) (A : Ω → Prop) : ∑ ω, μ ω * given μ state A ω = chance μ A := by
  set Z : Ω → ℝ := fun ω => chance μ fun ω' => state ω' = state ω with hZ
  have e1 : ∀ ω, μ ω * given μ state A ω =
      ∑ ω', if A ω' then μ ω' / Z ω' * (if state ω = state ω' then μ ω else 0) else 0 := fun ω => by
    rw [given, chance_eq, sum_div, mul_sum]
    refine sum_congr rfl fun ω' _ => ?_
    by_cases h1 : state ω = state ω' <;> by_cases h2 : A ω'
    · simp only [h1, h2, and_self, if_true, hZ]; ring
    · simp [h2]
    · simp [h1, Ne.symm h1]
    · simp [h2]
  rw [sum_congr rfl fun ω _ => e1 ω, sum_comm, chance_eq]
  refine sum_congr rfl fun ω' _ => ?_
  by_cases h2 : A ω'
  · simp only [h2, if_true]
    rw [← mul_sum, ← chance_eq]
    by_cases h0 : Z ω' = 0
    · have : μ ω' ≤ Z ω' := single_le_sum (f := μ) (fun ω _ => hμ.1 ω) (by simp)
      have : μ ω' = 0 := le_antisymm (h0 ▸ this) (hμ.1 ω')
      simp [this]
    · exact div_mul_cancel₀ _ h0
  · simp [h2]

variable {rule : Ω → Rule (Fin N)} {state : List (Finset (Fin N)) → Ω → S}

theorem TiedOnAverage.nonneg (hμ : IsDist μ) (ht : TiedOnAverage μ rule state f ε) : 0 ≤ ε :=
  (sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (mul_nonneg (given_mem hμ _ _ ω).1 (given_mem hμ _ _ ω).1)).trans
    (ht [] ∅ ∅ (by simp))

/-- One batch: its history and the shape of its running set read only the places below `a`. -/
theorem stage_bound {a b : ℕ} (hb : 0 < b) (h : a + 2 * b ≤ N) (hμ : IsDist μ) (ht : TiedOnAverage μ rule state f ε)
    (hist : Perm (Fin N) → List (Finset (Fin N))) (V : Perm (Fin N) → Finset (Fin N) → Finset (Fin N))
    (same : ∀ σ σ', Agree a σ σ' → hist σ = hist σ' ∧ V σ = V σ')
    (meet : ∀ σ X X', (∀ x ∈ X, a ≤ σ x) → (∀ x ∈ X', a ≤ σ x) → #X = b → #X' = b → Disjoint X X' →
      #(V σ X ∩ V σ X') ≤ f) :
    (∑ σ, chance μ (Finishes rule (hist σ) (V σ (block a b σ)))) / N.factorial ≤
      b / (N - a) + (N - a - 2 * b + 1) * ε / 2 := by
  have := block_bound hb h hμ (fun σ ω X => given μ (state (hist σ)) (Finishes rule (hist σ) (V σ X)) ω)
    (fun _ _ _ => given_mem hμ _ _ _) (fun σ σ' hs => by rw [(same σ σ' hs).1, (same σ σ' hs).2])
    fun σ X X' h1 h2 h3 h4 h5 => ht _ _ _ (meet σ X X' h1 h2 h3 h4 h5)
  simpa only [mean_given hμ] using this

/-- The union bound over the batches. -/
theorem blocked_ge (hμ : IsDist μ) {j : ℕ} (R : Perm (Fin N) → ℕ → Finset (Fin N)) (U : ℕ → Perm (Fin N) → Finset (Fin N))
    (c : ℕ → ℝ) (hU : ∀ σ, ∀ i < j, (Ico i j).biUnion (R σ) ⊆ U i σ)
    (hc : ∀ i < j, (∑ σ, chance μ (Finishes rule ((List.range i).map (R σ)) (U i σ))) / N.factorial ≤ c i) :
    1 - ∑ i ∈ range j, c i ≤ blockedChance μ rule R j := by
  have one : ∀ σ, 1 ≤ chance μ (fun ω => Blocks (rule ω) (R σ) j) +
      ∑ i ∈ range j, chance μ (Finishes rule ((List.range i).map (R σ)) (U i σ)) := fun σ => by
    simp only [chance_eq]
    rw [sum_comm, ← sum_add_distrib, ← hμ.2]
    refine sum_le_sum fun ω _ => ?_
    have pos : ∀ i ∈ range j, 0 ≤ if Finishes rule ((List.range i).map (R σ)) (U i σ) ω then μ ω else 0 :=
      fun i _ => by split_ifs; exacts [hμ.1 ω, le_rfl]
    by_cases hb : Blocks (rule ω) (R σ) j
    · rw [if_pos hb]; linarith [sum_nonneg pos]
    · rw [if_neg hb, zero_add]
      obtain ⟨i, hi, E, hE, hsub⟩ : ∃ i < j, ∃ E ∈ rule ω ((List.range i).map (R σ)), E ⊆ (Ico i j).biUnion (R σ) := by
        simpa [Blocks] using hb
      refine le_trans ?_ (single_le_sum pos (mem_range.2 hi))
      rw [if_pos ⟨E, hE, hsub.trans (hU σ i hi)⟩]
  have all := sum_le_sum fun σ (_ : σ ∈ univ) => one σ
  have f0 : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  rw [sum_add_distrib, sum_comm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one] at all
  have := sum_le_sum fun i (hi : i ∈ range j) => hc i (mem_range.1 hi)
  rw [← sum_div, div_le_iff₀ f0] at this
  rw [blockedChance, le_div_iff₀ f0]
  linarith

theorem half_anti (g : ℕ) {k l : ℕ} (h : k ≤ l) : g / 2 ^ l ≤ g / 2 ^ k :=
  Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) h) (by positivity)

theorem mem_halving {j k : ℕ} {σ : Perm (Fin N)} {x : Fin N} :
    x ∈ halving f j σ k ↔ N - f - (N - f) / 2 ^ min (k + 1) j ≤ σ x := by simp [halving]

theorem boundedDelays : BoundedDelays := by
  intro N T f j hf hT hN hj g loss
  have gj : T - f ≤ g j := (Nat.le_div_iff_mul_le (by positivity)).2 (by rwa [mul_comm])
  have gle : ∀ k, g k ≤ N - f := fun k => Nat.div_le_self _ _
  have anti : ∀ {k l}, k ≤ l → g l ≤ g k := fun h => half_anti _ h
  have step : ∀ k, g (k + 1) = g k / 2 := fun k => by simp only [g]; rw [Nat.div_div_eq_div_mul, pow_succ]
  refine ⟨fun σ => ⟨fun k => ?_, fun k l h x hx => ?_⟩, ?_, fun Ω S _ μ rule state ε hμ ht => ?_⟩
  · have e : #(halving f j σ k) = N - (N - f - g (min (k + 1) j)) := by rw [← card_from σ]; rfl
    have := anti (min_le_right (k + 1) j)
    have := gle (min (k + 1) j)
    omega
  · rw [mem_halving] at hx ⊢
    have : g (min (l + 1) j) ≤ g (min (k + 1) j) := anti (by omega)
    exact le_trans (Nat.sub_le_sub_left this _) hx
  · have T0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    calc loss ≤ ∑ k ∈ range j, ((g k : ℝ) - g (k + 1)) / T := sum_le_sum fun k hk => by
            have h1 : (g (k + 1) : ℝ) ≤ g k := by exact_mod_cast anti k.le_succ
            have h2 : (T : ℝ) ≤ f + g k := by
              have := anti (mem_range.1 hk).le
              exact_mod_cast (by omega : T ≤ f + g k)
            exact div_le_div_of_nonneg_left (by linarith) T0 h2
      _ = ((g 0 : ℝ) - g j) / T := by rw [← sum_div, sum_range_sub' fun k => (g k : ℝ)]
      _ ≤ _ := by
            have : g 0 + T ≤ N + g j := by have := gle 0; omega
            have : (g 0 + T : ℝ) ≤ N + g j := by exact_mod_cast this
            exact div_le_div_of_nonneg_right (by linarith) T0.le
  · have ε0 := ht.nonneg hμ
    have main := blocked_ge (rule := rule) hμ (halving f j)
      (fun i σ => ({x | N - f - g i ≤ σ x} : Finset _) \ block (N - f - g i) (g i - g (i + 1)) σ)
      (fun i => ((g i : ℝ) - g (i + 1)) / (f + g i) + (f + 1) * ε / 2) (j := j) (fun σ i hi x hx => ?_) fun i hi => ?_
    · rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at main
      linarith
    · obtain ⟨k, hk, hx⟩ := mem_biUnion.1 hx
      rw [mem_halving] at hx
      have h1 : g (min (k + 1) j) ≤ g (i + 1) := anti (by have := mem_Ico.1 hk; omega)
      have h2 : g (i + 1) ≤ g i := anti i.le_succ
      have h3 := gle i
      have h4 : N - f - g (min (k + 1) j) ≤ σ x := hx
      simp only [mem_sdiff, mem_filter, mem_univ, true_and, mem_block]
      omega
    · have h1 := step i
      have h2 := anti (show i + 1 ≤ j from hi)
      have h3 := gle i
      refine (stage_bound (a := N - f - g i) (b := g i - g (i + 1)) (by omega) (by omega) hμ ht
        (fun σ => (List.range i).map (halving f j σ)) (fun σ X => ({x | N - f - g i ≤ σ x} : Finset _) \ X)
        (fun σ σ' hs => ⟨List.map_congr_left fun k hk => ?_, ?_⟩) fun σ X X' m1 m2 c1 c2 hd => ?_).trans ?_
      · ext x
        have : g i ≤ g (min (k + 1) j) := anti (by have := List.mem_range.1 hk; omega)
        have := hs x
        change _ ↔ _
        simp only [mem_halving]
        change N - f - g (min (k + 1) j) ≤ _ ↔ N - f - g (min (k + 1) j) ≤ _
        omega
      · ext X x
        have := hs x
        simp only [mem_sdiff, mem_filter, mem_univ, true_and]
        exact and_congr_left fun _ => by omega
      · rw [← sdiff_union_distrib, card_sdiff_of_subset, card_union_of_disjoint hd, card_from]
        · omega
        · intro x hx
          rcases mem_union.1 hx with h | h
          · simpa using m1 x h
          · simpa using m2 x h
      · have e1 : ((N - f - g i : ℕ) : ℝ) = N - f - g i := by rw [Nat.cast_sub h3, Nat.cast_sub (by omega)]
        have e2 : ((g i - g (i + 1) : ℕ) : ℝ) = g i - g (i + 1) := Nat.cast_sub (by omega)
        have e3 : (2 * g (i + 1) : ℝ) ≤ g i := by exact_mod_cast (by omega : 2 * g (i + 1) ≤ g i)
        rw [e1, e2, show (N : ℝ) - (N - f - g i) = f + g i by ring]
        nlinarith

theorem mem_unused {d j k : ℕ} {σ : Perm (Fin N)} {x : Fin N} : x ∈ unused f d j σ k ↔
    σ x < f ∨ f + min k (j - 1) * d ≤ σ x ∧ σ x < f + (min k (j - 1) + 1) * d := by simp [unused]

theorem unboundedDelays : UnboundedDelays := by
  intro N T f j hT hN hj loss
  obtain ⟨d, rfl⟩ : ∃ d, T = f + d := ⟨T - f, by omega⟩
  have d0 : 0 < d := by omega
  simp only [Nat.add_sub_cancel_left] at hj ⊢
  have first : ∀ σ : Perm (Fin N), #{x | (σ x : ℕ) < f} = f := fun σ => by
    rw [card_places σ (· < f)]
    have : {y ∈ range N | y < f} = range f := by ext y; simp; omega
    rw [this, card_range]
  refine ⟨fun σ k => ?_, fun Ω S _ μ rule state ε hμ ht => ?_⟩
  · have h1 : f + min k (j - 1) * d + d ≤ N := by
      rcases j with _ | j
      · simpa using hN
      · have : min k (j + 1 - 1) * d ≤ j * d := Nat.mul_le_mul_right d (by omega)
        have : 2 * (j + 1) * d = 2 * (j * d) + 2 * d := by ring
        omega
    have e : unused f d j σ k = ({x | (σ x : ℕ) < f} : Finset _) ∪ block (f + min k (j - 1) * d) d σ := by
      ext x; simp [mem_unused, mem_block, add_mul, add_assoc]
    rw [e, card_union_of_disjoint, first, card_block h1]
    rw [disjoint_left]
    intro x h2 h3
    have := (mem_filter.1 h2).2
    have := (mem_block.1 h3).1
    omega
  · have ε0 := ht.nonneg hμ
    have main := blocked_ge (rule := rule) hμ (unused f d j)
      (fun i σ => ({x | (σ x : ℕ) < f} : Finset _) ∪ block (f + i * d) ((j - i) * d) σ)
      (fun i => (j - i : ℝ) * d / (N - f - i * d) + (N - f) * ε / 2) (j := j) (fun σ i hi x hx => ?_) fun i hi => ?_
    · rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at main
      have : loss = ∑ i ∈ range j, (j - i : ℝ) * d / (N - f - i * d) := sum_congr rfl fun i _ => by push_cast; ring_nf
      linarith
    · obtain ⟨k, hk, hx⟩ := mem_biUnion.1 hx
      rw [mem_Ico] at hk
      rw [mem_unused, min_eq_left (by omega)] at hx
      have h1 : i * d ≤ k * d := Nat.mul_le_mul_right d hk.1
      have h2 : (k + 1) * d ≤ j * d := Nat.mul_le_mul_right d hk.2
      have h3 : (j - i) * d + i * d = j * d := by rw [← add_mul, Nat.sub_add_cancel hi.le]
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_block]
      omega
    · have h3 : (j - i) * d + i * d = j * d := by rw [← add_mul, Nat.sub_add_cancel hi.le]
      have h4 : 0 < (j - i) * d := Nat.mul_pos (by omega) d0
      have h5 : 2 * j * d = 2 * (j * d) := by ring
      refine (stage_bound (a := f + i * d) (b := (j - i) * d) h4 (by omega) hμ ht
        (fun σ => (List.range i).map (unused f d j σ)) (fun σ X => ({x | (σ x : ℕ) < f} : Finset _) ∪ X)
        (fun σ σ' hs => ⟨List.map_congr_left fun k hk => ?_, ?_⟩) fun σ X X' _ _ _ _ hd => ?_).trans ?_
      · ext x
        have hk := List.mem_range.1 hk
        have h6 : (k + 1) * d ≤ i * d := Nat.mul_le_mul_right d hk
        have := hs x
        simp only [mem_unused, min_eq_left (show k ≤ j - 1 by omega)]
        omega
      · ext X x
        have := hs x
        simp only [mem_union, mem_filter, mem_univ, true_and]
        exact or_congr_left (by omega)
      · rw [← union_inter_distrib_left, disjoint_iff_inter_eq_empty.1 hd, union_empty, first]
      · have e : (1 : ℝ) ≤ ((j - i) * d : ℕ) := by exact_mod_cast h4
        have e' : (0 : ℝ) ≤ (i * d : ℕ) := Nat.cast_nonneg _
        have e2 : (((j - i) * d : ℕ) : ℝ) = (j - i) * d := by rw [Nat.cast_mul, Nat.cast_sub hi.le]
        rw [e2] at e ⊢
        push_cast at e' ⊢
        rw [show (N : ℝ) - (f + i * d) = N - f - i * d by ring]
        nlinarith

theorem atBLS : AtBLS := by
  intro Ω S _ μ ε hμ hε
  refine ⟨fun rule state ht => ⟨?_, ?_⟩, fun rule state ht => ⟨?_, ?_⟩⟩
  · have := (boundedDelays 25 17 16 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2 Ω S μ rule state ε hμ ht
    norm_num [sum_range_succ] at this hε ⊢; linarith
  · have := (unboundedDelays 25 17 16 3 (by norm_num) (by norm_num) (by norm_num)).2 Ω S μ rule state ε hμ ht
    norm_num [sum_range_succ] at this hε ⊢; linarith
  · have := (boundedDelays 100 67 66 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2 Ω S μ rule state ε hμ ht
    norm_num [sum_range_succ] at this hε ⊢; linarith
  · have := (unboundedDelays 100 67 66 7 (by norm_num) (by norm_num) (by norm_num)).2 Ω S μ rule state ε hμ ht
    norm_num [sum_range_succ] at this hε ⊢; linarith
end LowerBounds.Copies.Secret
