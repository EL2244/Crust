import Glaze.Proof.Ring
import Glaze.Proof.Top
import Common.Tools.Law

/-! # The total at the last answer

One label gives one view. Each listed pair is true, since an honest member checks its own pair and the proof of each
cheater meets an honest verifier. The sum of the shares of the link then ties the hashed values to the true coin. -/
noncomputable section
namespace Glaze.Proof
open Finset Common Classical Glaze
open scoped ENNReal

theorem trueTotal : TrueTotal := by
  intro n f _ F Pool Content K Label _ s hf ⟨hC, ⟨ℓ, hrel⟩, hon, hdis, hsound, i₀, hi₀, hlink⟩ i hi hfit
  have same : ∀ j ∉ s.cheaters, s.view j = s.view i := fun j hj =>
    hdis j hj i hi ((hrel j hj).2.trans (hrel i hi).2.symm)
  have ent : ∀ j ∉ s.cheaters, s.entriesAt j = s.entriesAt i := fun j hj => by simp only [Scene.entriesAt, same j hj]
  have tos : ∀ j ∉ s.cheaters, s.tossAt j = s.tossAt i := fun j hj => by simp only [Scene.tossAt, same j hj]
  have pairs : ∀ j, ∃ θ, (j ∉ s.cheaters → θ = s.score j) ∧
      (j ∈ s.cheaters → s.relation (s.view i).pool (s.view i).content (s.view i).attempt j θ) ∧
      (s.view i).list j = (s.entriesAt i).pair (s.tossAt i) j θ := by
    intro j
    by_cases hj : j ∈ s.cheaters
    · have := (ring n f hf).2 s.cheaters hC j
      simp only [Unchecked, not_and, not_forall] at this
      obtain ⟨v, hv, hvC⟩ := this hj
      obtain ⟨θ, h1, h2⟩ := hsound v hvC j hj ((hrel v hvC).1.2.2.2 j hv)
      rw [ent v hvC, tos v hvC, same v hvC] at h2
      rw [same v hvC] at h1
      exact ⟨θ, fun h => absurd hj h, fun _ => h1, h2⟩
    · refine ⟨s.score j, fun _ => rfl, fun h => absurd h hj, ?_⟩
      rw [← same j hj, (hrel j hj).1.1, hon j hj, ent j hj, tos j hj]
  choose θ h1 h2 h3 using pairs
  have hsum : ∑ j, ((s.view i).list j).2 = (s.entriesAt i).link (s.tossAt i) := by
    rw [← ent i₀ hi₀, ← tos i₀ hi₀, ← hlink, ← same i₀ hi₀]
    exact (hrel i₀ hi₀).1.2.1
  have hcoin : ∑ j, (s.entriesAt i).hashedCoin j = (s.entriesAt i).coin := by
    by_contra hne
    refine hfit ⟨sub_ne_zero.2 hne, fun t => ?_⟩
    have := congrFun hsum t
    simp only [h3, Entries.pair, Entries.link, Finset.sum_apply, sum_add_distrib, ← mul_sum] at this
    simp only [Entries.off]
    linear_combination this
  refine ⟨same, θ, h1, h2, ?_, (hrel i hi).1.2.2.1⟩
  simp only [Scene.total, h3, Entries.pair, sum_add_distrib, hcoin]
  ring

section Chance
variable {F : Type} [Field F] [Fintype F]

/-- At most one toss fits given offsets. -/
lemma fits_le (d : Listed F) :
    mean (Common.unif (Fin 4 → F)) (fun toss => ind (Fits d toss)) ≤ ((Fintype.card F : ℝ≥0∞) ^ 4)⁻¹ := by
  have h := mean_unif_set (α := Fin 4 → F) {toss | Fits d toss} 1 (by
    rw [Nat.cast_one, Set.encard_le_one_iff]
    intro a b ha hb
    funext t
    exact mul_right_cancel₀ ha.1 (by linear_combination ha.2 t - hb.2 t))
  simpa [Fintype.card_fun] using h

lemma fits_list_le (x : List (Listed F)) :
    mean (Common.unif (Fin 4 → F)) (fun toss => ind (∃ d ∈ x, Fits d toss)) ≤
      x.length * ((Fintype.card F : ℝ≥0∞) ^ 4)⁻¹ := by
  induction x with
  | nil => simp [ind, mean]
  | cons d x ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (mean_ind_or_le _ _ _).trans (by rw [add_comm]; exact add_le_add ih (fits_le d))

lemma many_aux {α : Type} (A : Prog (List (Listed F)) (fun _ => Fin 4 → F) α) : ∀ (m : ℕ) (b : Prop), Attempts A m →
    mean (lawWith (tosses F) A b) (fun r => ind r.2) ≤ ind b + m * ((Fintype.card F : ℝ≥0∞) ^ 4)⁻¹ := by
  induction A with
  | ret a => intro m b _; exact (mean_pure _ _).le.trans le_self_add
  | draw p k ih => intro m b h; exact (mean_bind _ _ _).le.trans (mean_le _ fun c hc => ih c m b (h c hc))
  | ask x k ih =>
    intro m b h
    refine (mean_bind _ _ _).le.trans ((mean_mono _ fun r _ => ih r.1 (m - x.length) r.2 (h.2 r.1)).trans ?_)
    rw [mean_add_const, tosses, mean_map]
    refine (add_le_add_left ((mean_mono _ fun toss _ => ind_or_le _ _).trans (mean_add _ _ _).le) _).trans ?_
    have e : (m : ℝ≥0∞) = x.length + (m - x.length : ℕ) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' h.1]
    rw [e, add_mul, ← add_assoc]
    exact add_le_add_left (add_le_add (mean_le _ fun _ _ => le_rfl) (fits_list_le x)) _
end Chance

theorem manyPools : ManyPools := by
  intro F α _ _ A m h
  have := many_aux A m False h
  rw [← mean_ind_true, mean_map, div_eq_mul_inv]
  simpa [ind] using this

theorem trueTotalChance : TrueTotalChance := by
  intro n f _ F Pool Content K Label _ _ _ past later hf
  rw [← mean_ind_true, mean_bind]
  refine mean_le _ fun a _ => ?_
  rw [mean_bind]
  refine (mean_mono _ (g' := fun toss => ind (∃ k ∈ (univ : Finset K), Fits (a k).off toss)) fun toss _ => ?_).trans ?_
  · rw [mean_map]
    refine mean_le _ fun s _ => ind_mono ?_
    rintro ⟨hp, hc, i, hi, hno⟩
    obtain ⟨ℓ, hrel⟩ := hp.2.1
    have same : ∀ j ∉ s.cheaters, (s.view j).pool = (s.view i).pool := fun j hj => by
      rw [hp.2.2.2.1 j hj i hi ((hrel j hj).2.trans (hrel i hi).2.symm)]
    obtain ⟨he, ht⟩ := hc _ same
    by_contra hk
    refine hno (trueTotal n f F Pool Content K Label s hf hp i hi fun hfit => hk ⟨(s.view i).attempt, mem_univ _, ?_⟩)
    simpa only [Scene.entriesAt, Scene.tossAt, he, ht] using hfit
  · refine (mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ _ fun k _ => fits_le _).trans ?_)
    rw [card_univ, nsmul_eq_mul, div_eq_mul_inv]

theorem cheatersTotal : CheatersTotal := by
  intro n F _ C θ u B ε β lo hi ξ h
  choose! z ρ hz using fun j hj => (h j hj).2.2
  have r := fun j hj => relation B ε (β j) (ρ j) (lo j) (hi j) (ξ j) (u * z j) (h j hj).1 (h j hj).2.1
    (hz j hj).2.1 (hz j hj).2.2.1 (hz j hj).2.2.2
  refine ⟨∑ j ∈ C, z j, ?_, ?_, ?_⟩
  · push_cast; exact sum_congr rfl fun j hj => (hz j hj).1
  · push_cast; rw [mul_sum]; exact sum_le_sum fun j hj => (r j hj).1
  · push_cast; rw [mul_sum]; exact sum_le_sum fun j hj => (r j hj).2

end Glaze.Proof
