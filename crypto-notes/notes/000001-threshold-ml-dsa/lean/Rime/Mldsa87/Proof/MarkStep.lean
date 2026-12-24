import Rime.Mldsa87.Proof.MarkPlan
noncomputable section
namespace Rime.Lemmas.OneRound.Mark
open Classical Finset Matrix
variable {E B O : Type} [Fintype E] [Fintype B] [Fintype O]

theorem turns_agree {T : Finset E} {Θ : Turn} {b b' : E → Bool} (h : turns T Θ b b' ≠ 0) {x : E} (hx : x ∉ T) :
    b x = b' x := by
  by_contra e
  exact h (prod_eq_zero (mem_univ x) (by simp [hx, e]))
theorem turns_mul (hT : Tens) (S S' : Finset E) (Θ Θ' : Turn) :
    turns S Θ * turns S' Θ' = tens fun x => (if x ∈ S then Θ else 1) * (if x ∈ S' then Θ' else 1) := (hT E _ _).1
theorem turns_union (hT : Tens) {S S' : Finset E} (h : Disjoint S S') (Θ : Turn) (u : (E → Bool) → ℂ) :
    turns S Θ *ᵥ (turns S' Θ *ᵥ u) = turns (S ∪ S') Θ *ᵥ u := by
  rw [mulVec_mulVec, turns_mul hT]
  refine congrArg (fun M => tens M *ᵥ u) (funext fun x => ?_)
  by_cases a : x ∈ S
  · simp [a, disjoint_left.1 h a]
  · by_cases c : x ∈ S' <;> simp [a, c]
theorem turns_cancel (hT : Tens) (S : Finset E) {Θ Θ' : Turn} (h : Θ * Θ' = 1) (u : (E → Bool) → ℂ) :
    turns S Θ *ᵥ (turns S Θ' *ᵥ u) = u := by
  rw [mulVec_mulVec, turns_mul hT]
  refine (congrArg (fun M => tens M *ᵥ u) (funext fun x => ?_)).trans ((hT E (fun _ => 1) fun _ => 1).2.2 u)
  by_cases a : x ∈ S <;> simp [a, h]
theorem turns_star (hT : Tens) (S : Finset E) (Θ : Turn) : (turns S Θ)ᴴ = turns S Θᴴ := by
  refine ((hT E (fun x => if x ∈ S then Θ else 1) fun _ => 1).2.1).trans (congrArg tens (funext fun x => ?_))
  by_cases a : x ∈ S <;> simp [a]

variable {T : B → Finset E} {κ : O → (E → Bool) → Matrix B B ℂ}
theorem act_turns (hκ : Local T κ) (S : B → Finset E) (hS : ∀ i i', T i = T i' → S i = S i')
    (hD : ∀ i, Disjoint (S i) (T i)) (Θ : Turn) (Φ : Joint B E) (o : O) :
    act (κ o) (fun i => turns (S i) Θ *ᵥ Φ i) = fun i => turns (S i) Θ *ᵥ act (κ o) Φ i := by
  funext i b
  simp only [act, mulVec, dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b' _ => sum_congr rfl fun i' _ => ?_
  by_cases h2 : turns (S i) Θ b b' = 0
  · by_cases h1 : κ o b i i' = 0
    · simp [h1, h2]
    · rw [← hS i i' (hκ.keeps o b i i' h1)]; simp [h2]
  · rw [← hκ.reads o b b' i i' fun x hx => turns_agree h2 (disjoint_right.1 (hD i) hx)]
    by_cases h1 : κ o b i i' = 0
    · simp [h1]
    · rw [← hS i i' (hκ.keeps o b i i' h1)]; ring
theorem weight_nonneg {Y : E → ℝ} (hY : ∀ x, 0 ≤ Y x) (b : E → Bool) : 0 ≤ ∏ x, if b x then Y x else 1 :=
  prod_nonneg fun x _ => by split_ifs; exacts [hY x, zero_le_one]
theorem wt_nonneg {Y : E → ℝ} (hY : ∀ x, 0 ≤ Y x) (u : (E → Bool) → ℂ) : 0 ≤ wt Y u :=
  sum_nonneg fun b _ => mul_nonneg (weight_nonneg hY b) (sq_nonneg _)
theorem act_wt (hκ : Local T κ) {Y : E → ℝ} (hY : ∀ x, 0 ≤ Y x) (Ψ : Joint B E) :
    ∑ o, ∑ i, wt Y (act (κ o) Ψ i) ≤ ∑ i, wt Y (Ψ i) := by
  unfold wt
  rw [sum_congr rfl fun o _ => sum_comm, sum_comm, sum_comm (f := fun i b => _ * ‖Ψ i b‖ ^ 2)]
  refine sum_le_sum fun b _ => ?_
  simp only [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hκ.norm b fun i => Ψ i b) (weight_nonneg hY b)

def stage (U : Finset E) (s : ℝ) (x : E) : ℝ := if x ∈ U then price s else 1
theorem size_eq (U : Finset E) (s : ℝ) (Φ : Joint B E) : size U s Φ = ∑ i, wt (stage U s) (Φ i) := rfl
omit [Fintype E] in
theorem stage_nonneg (U : Finset E) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (x : E) : 0 ≤ stage U s x := by
  unfold stage price
  split_ifs
  · exact sub_nonneg.2 (one_le_one_div h0 h1)
  · exact zero_le_one
omit [Fintype E] in
theorem one_le_stage (U : Finset E) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 2) (x : E) : 1 ≤ stage U s x := by
  unfold stage price
  split_ifs
  · have := one_div_le_one_div_of_le h0 h1
    norm_num at this ⊢
    linarith
  · exact le_rfl
theorem wt_turn (hW : Weighted) {Θ : Turn} {ε s δ : ℝ} (hε : 0 ≤ ε) (hM : Mild ε Θ) (hs : 0 < s) (hδ : 0 < δ)
    (h1 : s + δ ≤ 1) {U A : Finset E} (hA : A ⊆ U) {k : ℕ} (hk : #A ≤ k) (u : (E → Bool) → ℂ) :
    wt (stage U (s + δ)) (turns A Θ *ᵥ u) ≤ (1 + ε / δ) ^ k * wt (stage U s) u := by
  have κ1 : 1 ≤ 1 + ε / δ := le_add_of_nonneg_right (div_nonneg hε hδ.le)
  have n0 := stage_nonneg U hs (by linarith)
  refine (hW E A Θ (stage U s) (stage U (s + δ)) (1 + ε / δ) u (by linarith)
    (fun x => ⟨n0 x, stage_nonneg U (by linarith) h1 x⟩) (fun x hx => ?_) fun x _ => ?_).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ κ1 hk) (wt_nonneg n0 u))
  · have := hM s (s + δ) hs (by linarith) h1
    rw [add_sub_cancel_left] at this
    simpa only [stage, if_pos (hA hx)] using this
  · unfold stage price
    split_ifs
    · exact sub_le_sub_right (one_div_le_one_div_of_le hs (by linarith)) 1
    · exact le_rfl

theorem layer (hT : Tens) (hW : Weighted) : Layer := by
  intro B E O _ _ _ T κ k U Θ Θ' ε s δ Φ hε hM hM' hΘ hκ hk hs hδ h2
  have split (i : B) (u : (E → Bool) → ℂ) : turns U Θ *ᵥ u = turns (U \ T i) Θ *ᵥ (turns (U ∩ T i) Θ *ᵥ u) := by
    rw [turns_union hT (disjoint_sdiff_inter U (T i)), sdiff_union_inter]
  obtain ⟨Φ₁, h₁⟩ : ∃ Φ₁ : Joint B E, ∀ i, Φ₁ i = turns (U ∩ T i) Θ *ᵥ Φ i := ⟨_, fun _ => rfl⟩
  refine ⟨fun o i => turns (U ∩ T i) Θ' *ᵥ act (κ o) Φ₁ i, fun o => ?_, ?_⟩
  · have e : lift U Θ Φ = fun i => turns (U \ T i) Θ *ᵥ Φ₁ i := funext fun i => by rw [h₁]; exact split i _
    rw [e]
    refine (act_turns hκ (fun i => U \ T i) (fun i i' h => by rw [h]) (fun i => sdiff_disjoint) Θ Φ₁ o).trans ?_
    funext i
    exact ((split i _).trans (by rw [turns_cancel hT _ hΘ])).symm
  · have hk' (i : B) : #(U ∩ T i) ≤ k := (card_le_card inter_subset_right).trans (hk i)
    have κ0 : 0 ≤ (1 + ε / δ) ^ k := by positivity
    rw [show s + 2 * δ = s + δ + δ by ring]
    simp only [size_eq]
    calc ∑ o, ∑ i, wt (stage U (s + δ + δ)) (turns (U ∩ T i) Θ' *ᵥ act (κ o) Φ₁ i)
        ≤ ∑ o, ∑ i, (1 + ε / δ) ^ k * wt (stage U (s + δ)) (act (κ o) Φ₁ i) := sum_le_sum fun o _ => sum_le_sum fun i _ =>
          wt_turn hW hε hM' (by linarith) hδ (by linarith) inter_subset_left (hk' i) _
      _ = (1 + ε / δ) ^ k * ∑ o, ∑ i, wt (stage U (s + δ)) (act (κ o) Φ₁ i) := by simp only [mul_sum]
      _ ≤ (1 + ε / δ) ^ k * ∑ i, wt (stage U (s + δ)) (Φ₁ i) :=
          mul_le_mul_of_nonneg_left (act_wt hκ (stage_nonneg U (by linarith) (by linarith)) _) κ0
      _ ≤ (1 + ε / δ) ^ k * ∑ i, (1 + ε / δ) ^ k * wt (stage U s) (Φ i) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => by
            rw [h₁]; exact wt_turn hW hε hM hs hδ (by linarith) inter_subset_left (hk' i) _) κ0
      _ = (1 + ε / δ) ^ (2 * k) * ∑ i, wt (stage U s) (Φ i) := by rw [← mul_sum, ← mul_assoc, ← pow_add, two_mul]
theorem quiet (_hT : Tens) : Quiet := fun _ _ _ _ _ _ _ _ U Θ _ Φ hκ hD hs h1 =>
  ⟨fun o => act_turns hκ (fun _ => U) (fun _ _ _ => rfl) (fun i => (hD i).symm) Θ Φ o, act_wt hκ (stage_nonneg U hs h1) Φ⟩
theorem read (hT : Tens) (hW : Weighted) : Read := by
  intro B E O _ _ _ x κ U Θ ε s Φ hε hM hκ hx hs h2
  have apart : Disjoint (U.erase x) {x} := disjoint_singleton_right.2 (by simp)
  have split (u : (E → Bool) → ℂ) : turns U Θ *ᵥ u = turns (U.erase x) Θ *ᵥ (turns {x} Θ *ᵥ u) := by
    rw [turns_union hT apart, union_comm, ← insert_eq, insert_erase hx]
  have n0 (V : Finset E) := stage_nonneg V hs (by linarith)
  refine ⟨fun o => act (κ o) fun i => turns {x} Θ *ᵥ Φ i, fun o => ?_, ?_⟩
  · rw [show lift U Θ Φ = fun i => turns (U.erase x) Θ *ᵥ (turns {x} Θ *ᵥ Φ i) from funext fun i => split _]
    exact act_turns hκ (fun _ => U.erase x) (fun _ _ _ => rfl) (fun _ => apart) Θ _ o
  · simp only [size_eq]
    refine (act_wt hκ (n0 _) _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have gap : 0 < 1 / 2 - s := by linarith
    have := hW E {x} Θ (stage U s) (stage (U.erase x) s) (1 + ε / (1 / 2 - s)) (Φ i) (by positivity)
      (fun y => ⟨n0 _ y, n0 _ y⟩) (fun y hy => ?_) fun y hy => ?_
    · rwa [card_singleton, pow_one] at this
    · obtain rfl := mem_singleton.1 hy
      have l := hM s (1 / 2) hs h2 (by norm_num)
      rw [show price (1 / 2) = 1 by norm_num [price]] at l
      simpa only [stage, if_pos hx, if_neg (notMem_erase y U)] using l
    · simp [stage, mem_erase, notMem_singleton.1 hy]
theorem pair_eq (hT : Tens) {Θ Θ' : Turn} (h : Θ'ᴴ * Θ = 1) (U : Finset E) (v w : (E → Bool) → ℂ) :
    ∑ b, star ((turns U Θ' *ᵥ v) b) * (turns U Θ *ᵥ w) b = ∑ b, star (v b) * w b := by
  change star (turns U Θ' *ᵥ v) ⬝ᵥ (turns U Θ *ᵥ w) = star v ⬝ᵥ w
  rw [star_mulVec, ← dotProduct_mulVec, turns_star hT, turns_cancel hT U h]
theorem plain_le_size (U : Finset E) {s : ℝ} (hs : 0 < s) (h2 : s ≤ 1 / 2) (Φ : Joint B E) :
    ∑ y : B × (E → Bool), ‖Φ y.1 y.2‖ ^ 2 ≤ size U s Φ := by
  rw [Fintype.sum_prod_type, size_eq]
  refine sum_le_sum fun i _ => sum_le_sum fun b _ => le_mul_of_one_le_left (sq_nonneg _) ?_
  refine le_of_eq_of_le (prod_const_one (s := (univ : Finset E))).symm (prod_le_prod₀ (fun _ _ => zero_le_one) fun x _ => ?_)
  split_ifs
  exacts [one_le_stage U hs h2 x, le_rfl]
theorem leaf (hT : Tens) : Leaf := by
  intro B E _ _ U Θ Θ' s Φ Φ' hΘ hs h2
  rw [sum_comm]
  simp only [lift, pair_eq hT hΘ]
  rw [← Fintype.sum_prod_type' fun i b => star (Φ' i b) * Φ i b]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  exact (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul (Real.sqrt_le_sqrt (plain_le_size U hs h2 Φ'))
    (Real.sqrt_le_sqrt (plain_le_size U hs h2 Φ)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
theorem start : Start := by
  intro B E _ _ Θ ψ
  refine ⟨fun i b => ?_, fun s => sum_congr rfl fun i _ => ?_⟩
  · simp only [lift, mulVec, dotProduct, blank]
    rw [sum_eq_single fun _ => false]
    · simp [turns, tens]
    · intro b' _ h; simp [h]
    · simp
  · unfold wt
    rw [sum_eq_single fun _ => false]
    · simp [blank]
    · intro b' _ h; simp [blank, h]
    · simp
end Rime.Lemmas.OneRound.Mark
