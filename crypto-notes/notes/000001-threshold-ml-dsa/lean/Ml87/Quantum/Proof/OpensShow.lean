import Ml87.Quantum.Proof.OpensGain
-- A copy of `Quantum.Proof.OpensShow` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Slack at the children of acts, asks and classical calls -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Opened
open Classical Finset Function
variable {Y J K C B B' ι ρ : Type} [Fintype Y] [Fintype J] [Fintype K] [Nonempty K] [Fintype B] [Fintype B'] [Fintype ι]

/-- The identity if P holds, and else zero. -/
def one (P : Prop) : (B → ℂ) →ₗ[ℂ] (B → ℂ) := if P then LinearMap.id else 0
/-- All children in F at once: the vector goes to the place of the answer a. -/
def pick (F : Finset ρ) (a : ρ) : (B → ℂ) →ₗ[ℂ] (F × B → ℂ) :=
  LinearMap.pi fun i => if a = i.1 then LinearMap.proj i.2 else 0
theorem one_apply (P : Prop) (v : B → ℂ) : one P v = if P then v else 0 := by unfold one; split_ifs <;> rfl
theorem pick_apply (F : Finset ρ) (a : ρ) (v : B → ℂ) (r : F) (b : B) : pick F a v (r, b) = one (a = r) v b := by
  rw [one_apply]; unfold pick; rw [LinearMap.pi_apply]; split_ifs <;> rfl
theorem one_shrinks (P : Prop) : Shrinks (one P : (B → ℂ) →ₗ[ℂ] (B → ℂ)) := fun v => by
  rw [one_apply]; split_ifs
  · exact le_rfl
  · simpa using sum_nonneg fun b _ => sq_nonneg ‖v b‖
theorem pick_shrinks (F : Finset ρ) (a : ρ) : Shrinks (pick F a : (B → ℂ) →ₗ[ℂ] (F × B → ℂ)) := fun v => by
  rw [Fintype.sum_prod_type]
  simp only [pick_apply, one_apply]
  have h0 : 0 ≤ ∑ b, ‖v b‖ ^ 2 := sum_nonneg fun b _ => sq_nonneg _
  by_cases h : a ∈ F
  · rw [sum_eq_single ⟨a, h⟩ (fun r _ e => by rw [if_neg fun e' => e (Subtype.ext e'.symm)]; simp) (by simp)]
    simp
  · rw [sum_eq_zero fun r _ => by rw [if_neg fun e' : a = r => h (e' ▸ r.2)]; simp]
    exact h0
theorem E_sub (j : J) (f g : Vc J K Y B) : E j (f - g) = E j f - E j g := by
  funext w b; simp [E, sum_sub_distrib, sub_div]
variable {c : Ctx J K Y C} {Φ Φ' : Fam J K Y B}
theorem Split.sub (h : Split c Φ) (h' : Split c Φ') : Split c (Φ - Φ') := by
  refine ⟨fun T j hj => ?_, fun T j hj hs => by rw [Pi.sub_apply, h.2 T j hj hs, h'.2 T j hj hs, sub_zero]⟩
  rw [Pi.sub_apply, E_sub, h.1 T j hj, h'.1 T j hj]; split_ifs <;> simp
/-- A step that all parts of a product share. -/
theorem kids_of_agg {ok ok' : Finset J → Prop} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {Ψ Ψ' : Fam J K Y (ι × B')}
    (h : Agg ok ok' a Φ Φ' Ψ Ψ') : ∑ i, slack ok' b (res i Ψ) (res i Ψ') ≤ slack ok (b + a) Φ Φ' :=
  (kids ok' hb Ψ Ψ').trans (h.slack_le ha hb)
theorem agg_app {ok : Finset J → Prop} {O : Maps J K Y B B'} (h : ∀ w, Shrinks (O w)) :
    Agg ok ok 0 Φ Φ' (app O Φ) (app O Φ') :=
  (gain_app (β := fun _ => 0) (fun _ => le_rfl) h).agg le_rfl (by simp)

theorem res_stepR {j} {O : Maps J K Y B (ι × B')} {O' : Maps J K Y B B'} {i : ι} (h : app O' Φ = res i (app O Φ)) :
    res i (stepR c j O Φ) = stepR c j O' Φ := by
  unfold stepR; simp only [h]
  split_ifs
  · rfl
  · funext T w b; by_cases hT : j ∈ T <;> simp only [res, hT, if_true, if_false] <;> rfl
theorem res_stepI {j n} {O : Maps J K Y B (ι × B')} {O' : Maps J K Y B B'} {O₀ O₀'} {i : ι}
    (h : app O' Φ = res i (app O Φ)) (h₀ : app (fun _ => O₀') Φ = res i (app (fun _ => O₀) Φ)) :
    res i (stepI c j n O O₀ Φ) = stepI c j n O' O₀' Φ := by
  unfold stepI; simp only [h, h₀]
  split_ifs
  · rfl
  · funext T w b; by_cases hk : c.ok T <;> by_cases hT : j ∈ T <;> simp only [res, hT, hk, if_true, if_false] <;> rfl
theorem res_pick (F : Finset ρ) (a : (J → K) × Y → ρ) (r : F) (Φ : Fam J K Y B) :
    app (fun w => one (a w = r)) Φ = res r (app (fun w => pick F (a w)) Φ) := by
  funext T w b; exact (pick_apply ..).symm
/-- An answer that reads the key and the cell of j, and is a₀ unless the key is κ. -/
def Tests (c : Ctx J K Y C) (j : J) (κ : K) (a : (J → K) × Y → ρ) (a₀ : ρ) : Prop :=
  (∀ w, w.1 j ≠ κ → a w = a₀) ∧ ∀ w w', w.1 j = w'.1 j → c.cell w.2 j = c.cell w'.2 j → a w = a w'
theorem Tests.reads {j κ} {a : (J → K) × Y → ρ} {a₀} (h : Tests c j κ a a₀) {m : ρ → (B → ℂ) →ₗ[ℂ] (B' → ℂ)}
    (hm : ∀ r, Shrinks (m r)) : Reads c j 1 (fun w => m (a w)) (m a₀) :=
  ⟨fun _ => hm _, hm _, ⟨{κ}, by simp, fun w hw => congrArg m (h.1 w (by simpa using hw))⟩,
    fun w w' e e' => by simp only [h.2 w w' e e']⟩
theorem ask_sum (ad : Address) (hc : c.Ok) {j κ} {a : (J → K) × Y → ρ} {a₀} (ht : Tests c j κ a a₀) (h : Split c Φ)
    (h' : Good c Φ') {b : ℝ} (hb : 0 ≤ b) (F : Finset ρ) :
    ∑ r ∈ F, slack c.ok b (stepR c j (fun w => one (a w = r)) Φ) (stepI c j 1 (fun w => one (a w = r)) (one (a₀ = r)) Φ') ≤
      slack c.ok (b + bs K 1) Φ Φ' := by
  have g := (gain_step ad hc (ht.reads (m := pick F) (pick_shrinks F)) h h').agg (bs_nonneg 1)
    (by rw [sum_eq_single j (fun i _ e => by simp [e]) (by simp), if_pos rfl])
  refine le_of_eq_of_le ?_ (kids_of_agg (bs_nonneg 1) hb g)
  rw [← sum_coe_sort F]
  exact sum_congr rfl fun r _ => by rw [res_stepR (res_pick F a r Φ), res_stepI (res_pick F a r Φ') (res_pick F (fun _ => a₀) r Φ')]
theorem plain_sum {ok : Finset J → Prop} (a : (J → K) × Y → ρ) {b : ℝ} (hb : 0 ≤ b) (F : Finset ρ) :
    ∑ r ∈ F, slack ok b (app (fun w => one (a w = r)) Φ) (app (fun w => one (a w = r)) Φ') ≤ slack ok b Φ Φ' := by
  have g := kids_of_agg le_rfl hb (agg_app (ok := ok) (Φ := Φ) (Φ' := Φ') (O := fun w => pick F (a w)) fun _ => pick_shrinks F _)
  rw [add_zero] at g
  refine le_of_eq_of_le ?_ g
  rw [← sum_coe_sort F]
  exact sum_congr rfl fun r _ => by rw [res_pick F a r Φ, res_pick F a r Φ']

/-- The sets that differ in shown addresses alone are joined. -/
def merge (sh : Set J) (Φ : Fam J K Y B) : Fam J K Y B :=
  fun T' => ∑ T ∈ univ.filter fun T : Finset J => T.filter (· ∉ sh) = T', Φ T
theorem wn_merge (ot : Orth) (h : Split c Φ) (sh : Set J) {ω ω' : Finset J → ℝ}
    (hω : ∀ T, ω' (T.filter (· ∉ sh)) ≤ ω T) : wn ω' (merge sh Φ) ≤ wn ω Φ := by
  refine wn_le ?_
  simp only [merge, ot Y J K C B c Φ _ h, mul_sum]
  rw [← sum_fiberwise univ (fun T : Finset J => T.filter (· ∉ sh)) fun T => ω T * sq (Φ T)]
  exact sum_le_sum fun T' _ => sum_le_sum fun T hT =>
    mul_le_mul_of_nonneg_right ((mem_filter.1 hT).2 ▸ hω T) (sq_nonneg' _)
theorem show_sum (ot : Orth) (hc : c.Ok) (a : (J → K) × Y → ρ) (c' : ρ → Ctx J K Y C) (sh : Set J) (safe : Set J → Prop)
    (hs : c.shown ⊆ sh) (hk : ∀ Θ, safe Θ → c.safe Θ) (e : ∀ r, (c' r).shown = sh ∧ (c' r).safe = safe) (h : Split c Φ)
    (h' : Split c Φ') {b : ℝ} (hb : 0 ≤ b) (F : Finset ρ) :
    ∑ r ∈ F, slack (c' r).ok b (showR sh (a · = r) Φ) (showI (c' r) (a · = r) Φ') ≤ slack c.ok b Φ Φ' := by
  let ok : Finset J → Prop := fun T => safe (sh ∪ T)
  let M : Fam J K Y B := fun T => if ok T then merge sh Φ' T else 0
  have hM {ω : Finset J → ℝ} (hω : ∀ T, 0 ≤ ω T) : wn ω M ≤ wn ω (merge sh Φ') :=
    wn_le (sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (by
      by_cases k : ok T
      · simp [M, k]
      · simpa [M, k, sq] using sq_nonneg' (merge sh Φ' T)) (hω T))
  have cd (T : Finset J) : ((T.filter (· ∉ sh)).card : ℝ) ≤ T.card := by exact_mod_cast card_filter_le _ _
  have g : Agg c.ok ok 0 Φ Φ' (merge sh Φ) M := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [nn, fn_eq, spr_eq, zero_mul, add_zero, zero_pow two_ne_zero]
    · exact wn_merge ot h sh fun _ => le_rfl
    · exact (hM (ite_nonneg' _)).trans (wn_merge ot h' sh fun _ => le_rfl)
    · exact wn_merge ot h sh cd
    · exact (hM fun _ => Nat.cast_nonneg _).trans (wn_merge ot h' sh cd)
    · refine le_trans (wn_le (le_of_eq (sum_congr rfl fun T _ => ?_))) (wn_merge ot (h.sub h') sh
        (ω' := fun T => if ok T then 1 else 0) fun T => ?_)
      · by_cases k : ok T
        · simp [M, k, merge, sum_sub_distrib]
        · simp [k]
      · by_cases k : ok (T.filter (· ∉ sh))
        · have : c.ok T := hc.1 _ _ (fun j hj => by
            by_cases hj' : j ∈ sh
            · exact Or.inl hj'
            · exact hj.elim (fun x => absurd (hs x) hj') fun x => Or.inr (by simpa using ⟨x, hj'⟩)) (hk _ k)
          simp [k, this]
        · rw [if_neg k]; exact ite_nonneg' _ _
  have s1 := g.slack_le le_rfl hb
  rw [add_zero] at s1
  refine le_trans (le_of_eq (sum_congr rfl fun r _ => ?_)) ((plain_sum a hb F).trans s1)
  have eo : (c' r).ok = ok := by funext T; simp only [Ctx.ok, (e r).1, (e r).2, ok]
  have sr (Φ : Fam J K Y B) : showR sh (a · = r) Φ = app (fun w => one (a w = r)) (merge sh Φ) := by
    funext T w; simp only [showR, app, one_apply, merge, Finset.sum_apply]
  congr 1
  · exact sr Φ
  · funext T w; simp only [showI, eo, (e r).1, sr, app, M]
    by_cases k : ok T
    · simp only [if_pos k]; rfl
    · simp [if_neg k]
end Quantum.Opened
