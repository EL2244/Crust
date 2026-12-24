import Ogive.Proof.Attempt.Streams
/-! # Three signers: the loop of trials ends -/
noncomputable section
namespace Ogive
open Classical Function Common Real
open Finset hiding image
open scoped ENNReal
open Rime (Challenge)
open Rime.Constants (Good ec)
open AllLive (Filter)
open AllLive.Proof (choose_filter choose_isSome)
open AllLive.Proof.Tab (mean_prod mean_head)

theorem good_numbers {φ b : ℝ} (h0 : 0.135495 ≤ φ) (h1 : φ ≤ 1) (hb : b ≤ 0.14 * φ) : 0.24 + (1 - φ) ^ 8 ≤ (1 - b) ^ 8 := by
  rcases le_total φ (1 / 2) with h | h
  · have a : (1 - φ) ^ 8 ≤ 0.864505 ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) _
    have c : (0.93 : ℝ) ^ 8 ≤ (1 - b) ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) _
    norm_num at a c ⊢; linarith
  · have a : (1 - φ) ^ 8 ≤ (1 / 2) ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) _
    have c : (0.86 : ℝ) ^ 8 ≤ (1 - b) ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) _
    norm_num at a c ⊢; linarith
section
variable {β : Type} [Fintype β] [Nonempty β]
theorem mean_none (E : β → Prop) : mean (unif (Fin 8 → β)) (fun o => ind (∀ j, ¬ E (o j))) =
    .ofReal ((1 - (mean (unif β) fun b => ind (E b)).toReal) ^ 8) := by
  have e := mean_ind_add_not (unif β) E
  have t := mean_ind_ne_top (unif β) E
  have n : mean (unif β) (fun b => ind ¬ E b) = .ofReal (1 - (mean (unif β) fun b => ind (E b)).toReal) := by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal t]
    exact ENNReal.eq_sub_of_add_eq t ((add_comm ..).trans e)
  have l : (mean (unif β) fun b => ind (E b)).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using mean_ind_le_one _ E)
  rw [ENNReal.ofReal_pow (by linarith), ← n]
  refine Eq.trans (mean_congr _ fun o _ => ?_) ((mean_prod fun (_ : Fin 8) b => ind ¬ E b).trans (by simp))
  by_cases h : ∀ j, ¬ E (o j)
  · rw [ind_pos h, prod_eq_one fun j _ => ind_pos (h j)]
  · obtain ⟨j, hj⟩ := not_forall.1 h
    rw [ind_neg h, prod_eq_zero (mem_univ j) (ind_neg hj)]
/-- If few admitted values are bad, eight draws often hold an admitted value and no bad one. -/
theorem good_pick (E B : β → Prop) (h0 : .ofReal 0.135495 ≤ mean (unif β) fun b => ind (E b))
    (hb : mean (unif β) (fun b => ind (E b ∧ B b)) ≤ .ofReal 0.14 * mean (unif β) fun b => ind (E b)) :
    .ofReal 0.24 ≤ mean (unif (Fin 8 → β)) fun o => ind ((∃ j, E (o j)) ∧ ∀ j, ¬ (E (o j) ∧ B (o j))) := by
  have t := mean_ind_ne_top (unif β) E
  have l : (mean (unif β) fun b => ind (E b)).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using mean_ind_le_one _ E)
  have a := ENNReal.toReal_mono t h0
  have b := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top t) hb
  rw [ENNReal.toReal_ofReal (by norm_num)] at a
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at b
  have n := ENNReal.ofReal_le_ofReal (good_numbers a l b)
  rw [ENNReal.ofReal_add (by norm_num) (by positivity), ← mean_none, ← mean_none] at n
  refine (ENNReal.add_le_add_iff_right (mean_ind_ne_top _ _)).1 (n.trans ?_)
  refine le_trans (mean_ind_mono _ fun o _ h => ?_) (mean_ind_or_le _ _ _)
  by_cases e : ∃ j, E (o j)
  exacts [.inl ⟨e, h⟩, .inr (not_exists.1 e)]
end
theorem trials_end {n : ℕ} (hn : 2 ^ 20 ≤ n) : (1 - 0.00192 / (8 * ec)) ^ n ≤ 1 / 2 ^ 201 := by
  have e1 := one_le_ec; have e2 := ec_tight
  have a : 0.0002 ≤ 0.00192 / (8 * ec) := by rw [le_div_iff₀ (by linarith)]; linarith
  have b : 0.00192 / (8 * ec) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have n' : (1048576 : ℝ) ≤ n := by exact_mod_cast (show 1048576 ≤ n from hn)
  calc _ ≤ exp (-0.0002) ^ n := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-0.0002)]) _
    _ ≤ exp ((201 : ℕ) * (-1)) := by rw [← exp_nat_mul]; exact exp_le_exp.2 (by push_cast; linarith)
    _ ≤ _ := by
      rw [exp_nat_mul, ← one_div_pow]
      refine pow_le_pow_left₀ (exp_pos _).le ?_ _
      rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)])

attribute [local irreducible] sampleInBall in
theorem Three.ends_of (sp : Three.Shapes) (st : Three.Streams) (w : Weights) : Three.Ends := by
  intro Γ κ δ F N A g r s k hA hg ck
  let E (o : Out) : Prop := Filter (Core.Table.at g o)
  let B (x : Three.Known Γ) (o : Out) : Prop := #(Three.hiddenSet k.1) = 1 ∧ κ.top < Three.knownCount A r k.1 x (Core.Table.at g o)
  set φ := mean (unif Out) fun o => ind (E o) with hφ
  let bad (x : Three.Known Γ) := mean (unif Out) fun o => ind (E o ∧ B x o)
  let Off (x : Three.Known Γ) : Prop := Three.Sound A k.1 x ∧ .ofReal 0.14 * φ ≤ bad x
  have φ0 : .ofReal 0.135495 ≤ φ := by
    unfold AllLive.Proof.Balanced at hg
    rwa [← mean_ind, ← mean_head] at hg
  have rate (x) (c) (h : ¬ (#(Three.hiddenSet k.1) = 1 ∧ κ.top < Three.knownCount A r k.1 x c)) :
      0.008 ≤ Γ.ρ.rate #(Three.hiddenSet k.1) (Three.knownCount A r k.1 x c) := by
    rcases (sp Γ k).2.1 with e | e
    · have one : #(Three.hiddenSet k.1) = 1 := by rw [e, card_singleton]
      rw [one]; exact F.rates.1.trans ((w _ 1).2.1 (not_lt.1 fun l => h ⟨one, l⟩))
    · have z : Three.knownCount A r k.1 x c = 0 := sum_eq_zero fun g hg =>
        absurd (mem_filter.1 (show g ∈ Three.hiddenSet k.1 from e ▸ mem_univ g)).2 (mem_filter.1 hg).2
      rw [z, e, card_univ, Fintype.card_fin]; exact F.rates.2
  refine ⟨fun x => if Off x then 0 else 0.00192, fun x => by dsimp only; split_ifs <;> norm_num, fun x off u h => ?_, ?_⟩
  · have sound : Three.Sound A k.1 x := by
      by_contra c
      refine h (le_antisymm (mean_le _ fun v _ => mean_le _ fun o _ => ?_) zero_le)
      cases Core.pickAt _ _ _ _ o <;> simp [Three.model, c]
    dsimp only
    split_ifs with c
    · simp
    have p := good_pick E (B x) φ0 (not_le.1 fun l => c ⟨sound, l⟩).le
    refine le_mean _ fun v _ => le_trans ?_ ((mul_le_mul_right p (.ofReal 0.008)).trans ((mean_mul ..).ge.trans (mean_mono _ fun o _ => ?_)))
    · rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    by_cases e : (∃ j, E (o j)) ∧ ∀ j, ¬ (E (o j) ∧ B x (o j))
    swap
    · rw [ind_neg e, mul_zero]; exact zero_le
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 ((choose_isSome (r := ⟨.stock, 0, 0, 0, 0, 0, Γ.ρ.hid, 0, 0, [], 0, []⟩)
      (t := image A s + image A ((Three.model Γ).rest r)) (X := Core.Sim.cellsAt (ρ := Γ.ρ) A ((Three.model Γ).sum A k x off v) u)
      (c := fun j => Core.Table.at g (o j))).2 e.1)
    have hp : Core.pickAt (ρ := Γ.ρ) (Three.model Γ).f g (image A s + image A ((Three.model Γ).rest r))
        (Core.Sim.cellsAt (ρ := Γ.ρ) A ((Three.model Γ).sum A k x off v) u) o = some ⟨take 48 (o j), Core.Table.at g (o j)⟩ :=
      congrArg (Option.map fun j => (⟨take 48 (o j), Core.Table.at g (o j)⟩ : Pick)) hj
    rw [ind_pos e, mul_one, hp]
    refine ENNReal.ofReal_le_ofReal (le_of_le_of_eq (rate x _ fun l => e.2 j ⟨choose_filter (c := fun j => Core.Table.at g (o j)) hj, l⟩) ?_)
    exact (if_pos sound).symm
  have φ1 : φ ≠ ⊤ := mean_ind_ne_top _ _
  have φ2 : φ ≠ 0 := ((ENNReal.ofReal_pos.2 (by norm_num)).trans_le φ0).ne'
  have total : mean (Three.model Γ).known (fun x => if Three.Sound A k.1 x then bad x else 0) ≤ φ * .ofReal (1.01 * (1 / 2 ^ 200)) := by
    refine le_trans (le_of_eq ?_) ((mean_mono (unif Out) (g := fun o => mean (Three.model Γ).known fun x =>
      if Three.Sound A k.1 x then ind (E o ∧ B x o) else 0) fun o _ => ?_).trans (mean_mul_const ..).le)
    · rw [mean_comm]
      refine mean_congr _ fun x _ => ?_
      split_ifs
      exacts [rfl, (mean_const ..).symm]
    by_cases e : E o ∧ #(Three.hiddenSet k.1) = 1
    · rw [ind_pos e.1, one_mul]
      refine le_trans (mean_mono _ fun x _ => ?_) (st Γ κ δ F N A r s k _ (fun n => ind (κ.top < n)) (1 / 2 ^ 200) hA ck e.2 e.1
        (fun n => (ind_le_one _).trans_eq (by rw [mul_one_div_cancel (by positivity), ENNReal.ofReal_one])) ?_)
      · split_ifs
        exacts [ind_mono fun h => h.2.2, le_rfl]
      · rw [mean_ind, ← ENNReal.ofReal_toReal (((mean_ind ..).symm.trans_ne (mean_ind_ne_top _ _)))]
        exact ENNReal.ofReal_le_ofReal F.tails.2
    · refine (mean_le _ fun x _ => ?_).trans zero_le
      split_ifs
      exacts [(ind_neg fun h => e ⟨h.1, h.2.1⟩).le, le_rfl]
  have off : mean (Three.model Γ).known (fun x => ind (Off x)) ≤ .ofReal (7.3 / 2 ^ 200) := by
    have m := (mul_le_mul_right (mean_ind_mono (Three.model Γ).known (E := Off) fun x _ h => by simpa [h.1] using h.2) _).trans
      ((markov _ (fun x => if Three.Sound A k.1 x then bad x else 0) (.ofReal 0.14 * φ)).trans total)
    rw [mul_comm (ENNReal.ofReal 0.14), mul_assoc, ENNReal.mul_le_mul_iff_right φ2 φ1] at m
    rw [← ENNReal.mul_le_mul_iff_right (a := .ofReal 0.14) (by simp; norm_num) ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by norm_num)]
    exact m.trans (ENNReal.ofReal_le_ofReal (by rw [mul_one_div, ← mul_div_assoc]; gcongr; norm_num))
  refine (mean_mono _ (g' := fun x => ind (Off x) + .ofReal (1 / 2 ^ 201)) fun x _ => ?_).trans ?_
  · beta_reduce
    split_ifs with c
    · rw [ind_pos c, zero_div, sub_zero, one_pow, ENNReal.ofReal_one]; exact le_self_add
    · exact (ENNReal.ofReal_le_ofReal (trials_end le_rfl)).trans le_add_self
  · refine (mean_add_const ..).trans_le ((add_le_add_left off _).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
end Ogive
