import LowerBounds.Rounds.Statement.Fresh
import LowerBounds.Rounds.Proof.Level
/-! Programs on one row of the whole oracle, the omitted query there, and the search with the public key alone. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle
variable {L M W Y O : Type}

theorem run_onRow (μ : M) (H : M → W → Y) (R : W → Y) : ∀ P : Tree L (M × W) Y O,
    (onRow μ H P).run R = P.run (uncurry (update H μ R))
  | .ret _ => rfl
  | .ask l x k => by
    rw [onRow, Tree.run]
    split_ifs with h
    · rw [Tree.run, run_onRow μ H R]; simp [uncurry, h]
    · rw [run_onRow μ H R]; simp [uncurry, h]

theorem tr_onRow (μ : M) (H : M → W → Y) (R : W → Y) : ∀ P : Tree L (M × W) Y O,
    (onRow μ H P).tr R = ((P.tr (uncurry (update H μ R))).filter fun e => e.1.1 = μ).map fun e => (e.1.2, e.2)
  | .ret _ => rfl
  | .ask l x k => by
    rw [onRow, Tree.tr]
    split_ifs with h
    · rw [Tree.tr, tr_onRow μ H R]; simp [uncurry, h]
    · rw [tr_onRow μ H R]; simp [uncurry, h]

/-- A uniform message lies in a list of length at most `k` with chance at most `k` over the number of messages. -/
theorem avg_mem_le [Fintype M] (l : List M) {k : ℝ} (hl : l.length ≤ k) :
    avg (fun a : M => ind (a ∈ l)) ≤ k / Fintype.card M := by
  rw [← pr_eq, pr]
  refine div_le_div_of_nonneg_right (le_trans ?_ hl) (Nat.cast_nonneg _)
  refine Nat.cast_le.2 (le_trans (card_le_card fun a ha => ?_) (List.toFinset_card_le l))
  simpa using ha

theorem ind_le_add {p r s : Prop} (h : p → ¬s → r) : ind p ≤ ind r + ind s := by
  by_cases hp : p
  · by_cases hs : s
    · rw [ind_pos hp, ind_pos hs]; linarith [ind_nonneg (p := r)]
    · rw [ind_pos hp, ind_pos (h hp hs)]; linarith [ind_nonneg (p := s)]
  · rw [ind_neg hp]; exact add_nonneg ind_nonneg ind_nonneg

theorem fresh_omitted_proof : FreshOmitted := by
  intro Ω L M W Y C Z O _ _ _ _ _ _ _ fmt sig held hon P q Q hq hQ
  let X := M × Ω × M × (M → W → Y)
  let sw : W → X → X := fun w x =>
    (x.1, x.2.1, x.2.2.1, fun a b => uncurry x.2.2.2 (Equiv.swap (x.2.2.1, w) (x.1, w) (a, b)))
  have hsw : ∀ w, Involutive (sw w) := fun w x => by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    funext a b; simp [sw, uncurry]
  let out : ℕ → X → O := fun t x =>
    redirect hon (x.2.2.2 x.2.2.1) (x.2.2.2 x.1) t (onRow x.2.2.1 x.2.2.2 (P x.2.1 x.2.2.1))
  let Win : ℕ → W → X → Prop := fun t w x =>
    x.1 ≠ x.2.2.1 ∧ x.1 ∉ held (out t x) ∧ (fmt (out t x)).Lands (x.2.2.2 x.1) (sig (out t x)) w
  let seen : Ω × M × (M → W → Y) → List M := fun y =>
    y.2.1 :: (held ((P y.1 y.2.1).run (uncurry y.2.2)) ++ ((P y.1 y.2.1).tr (uncurry y.2.2)).map (·.1.1))
  let E : Ω × M × (M → W → Y) → Prop := fun x =>
    ∃ w, (fmt ((P x.1 x.2.1).run (uncurry x.2.2))).Lands (x.2.2 x.2.1) (sig ((P x.1 x.2.1).run (uncurry x.2.2))) w ∧
      ∀ l, hon l → ((x.2.1, w), l) ∉ (P x.1 x.2.1).tr (uncurry x.2.2)
  have key : ∀ x : X, E x.2 → ¬x.1 ∈ seen x.2 → ∃ t ∈ range (q + 1), ∃ w ∈ (univ : Finset W), Win t w (sw w x) := by
    rintro ⟨μ', ω, μ, H⟩ ⟨w, ⟨z, ho, hc⟩, hh⟩ hs
    simp only [seen, List.mem_cons, List.mem_append, List.mem_map, not_or, not_exists, not_and] at hs
    obtain ⟨hne, hheld, hrow⟩ := hs
    set H' : M → W → Y := fun a b => uncurry H (Equiv.swap (μ, w) (μ', w) (a, b)) with hH'
    have same := Tree.run_congr (uncurry H) (uncurry (update H' μ (H μ))) (P ω μ) fun e he => by
      obtain ⟨⟨a, b⟩, l⟩ := e
      by_cases ha : a = μ
      · simp [uncurry, ha]
      · have ha' : a ≠ μ' := hrow _ he
        simp only [uncurry, update_of_ne ha, hH']
        rw [Equiv.swap_apply_of_ne_of_ne (by simp [ha]) (by simp [ha'])]
    obtain ⟨t, ht, Ht⟩ := redirect_eq hon (H μ) w (onRow μ H' (P ω μ)) q (by
      rw [tr_onRow, ← same.2, List.countP_map, List.countP_filter]
      refine le_trans (le_of_eq ?_) (hq ω μ (uncurry H))
      congr 1; funext e; simp) (by
      intro l hl hm
      rw [tr_onRow, ← same.2] at hm
      obtain ⟨⟨⟨a, b⟩, l'⟩, h1, h2⟩ := List.mem_map.1 hm
      obtain ⟨h3, h4⟩ := List.mem_filter.1 h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      obtain rfl : a = μ := by simpa using h4
      exact hh _ hl h3)
    have hw : H' μ' w = H μ w := by simp [hH', uncurry]
    have e : out t (sw w (μ', ω, μ, H)) = (P ω μ).run (uncurry H) := by
      change redirect hon (H' μ) (H' μ') t (onRow μ H' (P ω μ)) = _
      rw [Ht _ _ (fun b hb => ?_) hw, run_onRow, ← same.1]
      simp only [hH', uncurry]
      rw [Equiv.swap_apply_of_ne_of_ne (by simp [hb]) (by simp [hb])]
    refine ⟨t, mem_range.2 (by omega), w, mem_univ _, hne, by rw [e]; exact hheld, z, ?_, ?_⟩
    · rw [e]; change _ = some (H' μ' w, z); rw [hw]; exact ho
    · rw [e]; change Format.commit _ (Format.chal _ (H' μ' w)) z = _; rw [hw]; exact hc
  calc pr E = avg fun x : X => ind (E x.2) := by rw [pr_eq, avg_prod (α := M)]; simp only [avg_const]
    _ ≤ avg fun x : X => ind (∃ t ∈ range (q + 1), ∃ w ∈ (univ : Finset W), Win t w (sw w x)) + ind (x.1 ∈ seen x.2) :=
        avg_mono fun x => ind_le_add (key x)
    _ ≤ _ := by
        rw [avg_add]
        refine add_le_add ?_ ?_
        · rw [← pr_eq]
          refine (pr_exists_le _ _).trans (sum_le_sum fun t _ => (pr_exists_le _ _).trans ?_)
          have : ∀ w, pr (fun x => Win t w (sw w x)) = avg fun x => ind (Win t w x) := fun w => by
            rw [pr_eq]; exact avg_bij (hsw w).bijective fun x => ind (Win t w x)
          simp only [this]
          rw [← avg_sum, pr_eq]
          refine avg_mono ?_
          rintro ⟨μ', ω, μ, H⟩
          exact sum_ind_le _ _ (fun w _ h => ⟨h.1, h.2.1, w, h.2.2⟩) fun w _ w' _ h h' => h.2.2.unique h'.2.2
        · rw [avg_prod, avg_comm]
          refine avg_le fun y => avg_mem_le (seen y) ?_
          have := hQ y.1 y.2.1 (uncurry y.2.2)
          have : (seen y).length ≤ 2 * Q + 1 := by
            simp only [seen, List.length_cons, List.length_append, List.length_map]; omega
          exact_mod_cast this

theorem key_only_proof : KeyOnly := by
  intro M W Y C Z _ _ _ _ F c z w n μ lo hi hμ hc hB win
  have hlo1 : lo ≤ 1 := (hB c).1.trans (by rw [pr_eq]; exact avg_le fun _ => ind_le_one)
  have main : 1 - (1 - lo) ^ n ≤ win := by
    have miss : (avg fun H : M → W → Y => ind (∀ i, F.chal (H (μ i) w) ≠ c)) ≤ (1 - lo) ^ n := by
      rw [avg_extend hμ]
      refine avg_le fun H => ?_
      simp only [hμ.extend_apply, ind_forall]
      rw [avg_pi_prod fun (_ : Fin n) (R : W → Y) => ind (F.chal (R w) ≠ c), prod_const, card_univ, Fintype.card_fin]
      refine pow_le_pow_left₀ (avg_nonneg fun _ => ind_nonneg) ?_ _
      rw [avg_eval w fun y => ind (F.chal y ≠ c)]
      simp only [ne_eq, ind_not, avg_sub, avg_const, ← pr_eq]
      linarith [(hB c).1]
    have : (avg fun _ : M → W → Y => (1 : ℝ)) ≤ win + avg fun H : M → W → Y => ind (∀ i, F.chal (H (μ i) w) ≠ c) := by
      simp only [win, pr_eq]
      rw [← avg_add]
      refine avg_mono fun H => ?_
      rw [← ind_true]
      refine ind_le_add fun _ h => ?_
      simp only [not_forall, not_not] at h
      obtain ⟨i, hi⟩ := h
      simp only [keyOnly, Tree.run_map, Tree.run_all, Tree.run]
      cases hf : (List.finRange n).find? fun i => decide (F.chal (uncurry H (μ i, w)) = c) with
      | none => exact absurd (decide_eq_true hi) (List.find?_eq_none.1 hf i (List.mem_finRange i))
      | some j =>
        have hj : F.chal (H (μ j) w) = c := by
          have := List.find?_some hf
          exact of_decide_eq_true this
        exact ⟨_, rfl, w, z, rfl, by rw [hj]; exact hc⟩
    rw [avg_const] at this
    linarith
  refine ⟨fun H => ?_, main, fun Q B hlo hn hnB => ?_⟩
  · simp [keyOnly, Tree.tr_map, Tree.tr_all, Tree.tr, List.length_flatten, List.map_ofFn, Function.comp_def]
  · have hnr : (n : ℝ) = 1000 * (Q + 1) := by exact_mod_cast hn
    have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have hnB' : 1000 * (n : ℝ) ≤ B := by exact_mod_cast hnB
    have hB0 : (0 : ℝ) < B := by linarith
    have h0 : 0 ≤ lo := by rw [hlo]; positivity
    have hx : B * lo = 0.999 := by rw [hlo]; field_simp
    -- (1 - lo)^n (1 + n lo) ≤ (1 - lo²)^n ≤ 1
    have bern : (1 - lo) ^ n * (1 + n * lo) ≤ 1 := by
      calc _ ≤ (1 - lo) ^ n * (1 + lo) ^ n :=
            mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n) (pow_nonneg (by linarith) n)
        _ = ((1 - lo) * (1 + lo)) ^ n := (mul_pow ..).symm
        _ ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
    have small : n * lo ≤ 0.001 := by nlinarith
    have hnlo : 0 ≤ n * lo := by positivity
    have hw : n * lo ≤ 1.001 * win := by
      have hw0 : 0 ≤ win := pr_nonneg _
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hw hB0.le]

end LowerBounds.Rounds
