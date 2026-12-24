import Glaze.Committees.Proof.Attempt.Streams
/-! # Lemma 7: the loop of trials ends -/
noncomputable section
namespace Glaze.Committees
open Classical Function Common Real
open Ogive hiding good_numbers good_pick trials_end
open Finset hiding image
open scoped ENNReal
open Rime.Constants (Good ec)
open AllLive (Filter)
open AllLive.Proof (choose_filter choose_isSome Balanced)
open AllLive.Proof.Tab (mean_head)

theorem good_numbers {φ b : ℝ} (h0 : 0.135495 ≤ φ) (h1 : φ ≤ 1) (hb : b ≤ 0.14 * φ) : 0.29 + (1 - φ) ^ 8 ≤ (1 - b) ^ 8 := by
  have step {x y : ℝ} (hx : 1 - φ ≤ x) (hy : y ≤ 1 - b) (y0 : 0 ≤ y) (h : 0.29 + x ^ 8 ≤ y ^ 8) : 0.29 + (1 - φ) ^ 8 ≤ (1 - b) ^ 8 :=
    (add_le_add_right (pow_le_pow_left₀ (by linarith) hx 8) _).trans (h.trans (pow_le_pow_left₀ y0 hy 8))
  rcases le_total φ 0.3 with h | h
  · exact step (x := 0.864505) (y := 0.958) (by linarith) (by linarith) (by norm_num) (by norm_num)
  rcases le_total φ 0.5 with h' | h'
  · exact step (x := 0.7) (y := 0.93) (by linarith) (by linarith) (by norm_num) (by norm_num)
  · exact step (x := 0.5) (y := 0.86) (by linarith) (by linarith) (by norm_num) (by norm_num)
section
variable {β : Type} [Fintype β] [Nonempty β]
/-- If few admitted values are bad, eight draws often hold an admitted value and no bad one. -/
theorem good_pick (E B : β → Prop) (h0 : .ofReal 0.135495 ≤ mean (unif β) fun b => ind (E b))
    (hb : mean (unif β) (fun b => ind (E b ∧ B b)) ≤ .ofReal 0.14 * mean (unif β) fun b => ind (E b)) :
    .ofReal 0.29 ≤ mean (unif (Fin 8 → β)) fun o => ind ((∃ j, E (o j)) ∧ ∀ j, ¬ (E (o j) ∧ B (o j))) := by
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
theorem trials_end {n : ℕ} (hn : 2 ^ 20 ≤ n) : (1 - 0.00116 / (8 * ec)) ^ n ≤ 1 / 2 ^ 201 := by
  have e1 := one_le_ec; have e2 := ec_tight
  have a : 0.00014 ≤ 0.00116 / (8 * ec) := by rw [le_div_iff₀ (by linarith)]; linarith
  have b : 0.00116 / (8 * ec) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have n' : (1048576 : ℝ) ≤ n := by exact_mod_cast (show 1048576 ≤ n from hn)
  calc _ ≤ exp (-0.00014) ^ n := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-0.00014)]) _
    _ ≤ exp ((201 : ℕ) * (-log 2)) := by rw [← exp_nat_mul]; exact exp_le_exp.2 (by push_cast; linarith [log_two_lt_d9])
    _ = _ := by rw [exp_nat_mul, exp_neg, exp_log two_pos, one_div, inv_pow]

attribute [local irreducible] sampleInBall in
theorem ends {Γ : Setting} {τ δ} (F : Fit Γ.ρ τ) (N : Near Γ τ δ) {A g} (r s) (k : Three.Kind Γ) (hA : Good A) (hg : Balanced g)
    (ck : Three.Checked (update r Γ.u s)) : ∃ r₀ : Three.Known Γ → ℝ, (∀ x, 0 ≤ r₀ x ∧ r₀ x ≤ 1) ∧
    (∀ x off u, Core.passes (M := model Γ τ) A g r (image A s) k x off u ≠ 0 → .ofReal (r₀ x) ≤ Core.passes (M := model Γ τ) A g r (image A s) k x off u) ∧
    mean (coins Γ) (fun x => .ofReal ((1 - r₀ x / (8 * ec)) ^ 2 ^ 20)) ≤ .ofReal (1 / 2 ^ 197) := by
  let E (o : Out) : Prop := Filter (Core.Table.at g o)
  let B (x : Three.Known Γ) (o : Out) : Prop := #(Three.hiddenSet k.1) = 1 ∧ τ.top < Three.knownCount A r k.1 x (Core.Table.at g o)
  set φ := mean (unif Out) fun o => ind (E o) with hφ
  let bad (x : Three.Known Γ) := mean (unif Out) fun o => ind (E o ∧ B x o)
  let Off (x : Three.Known Γ) : Prop := Three.Sound A k.1 x ∧ .ofReal 0.14 * φ ≤ bad x
  have φ0 : .ofReal 0.135495 ≤ φ := by
    unfold AllLive.Proof.Balanced at hg
    rwa [← mean_ind, ← mean_head] at hg
  have rate (x) (c) (h : ¬ (#(Three.hiddenSet k.1) = 1 ∧ τ.top < Three.knownCount A r k.1 x c)) :
      0.004 ≤ Committees.rate Γ.ρ τ #(Three.hiddenSet k.1) (Three.knownCount A r k.1 x c) := by
    rcases (Three.shapes Γ k).2.1 with e | e
    · have one : #(Three.hiddenSet k.1) = 1 := by rw [e, card_singleton]
      rw [one]; exact F.rates.1.trans (rate_anti F.ranged (not_lt.1 fun l => h ⟨one, l⟩))
    · have z : Three.knownCount A r k.1 x c = 0 := sum_eq_zero fun g hg =>
        absurd (mem_filter.1 (show g ∈ Three.hiddenSet k.1 from e ▸ mem_univ g)).2 (mem_filter.1 hg).2
      rw [z, e, card_univ, Fintype.card_fin]; exact F.rates.2
  refine ⟨fun x => if Off x then 0 else 0.00116, fun x => by dsimp only; split_ifs <;> norm_num, fun x off u h => ?_, ?_⟩
  · have sound : Three.Sound A k.1 x := by
      by_contra c
      refine h (le_antisymm (mean_le _ fun v _ => mean_le _ fun o _ => ?_) zero_le)
      cases Core.pickAt _ _ _ _ o <;> simp [c]
    dsimp only
    split_ifs with c
    · simp
    have p := good_pick E (B x) φ0 (not_le.1 fun l => c ⟨sound, l⟩).le
    refine le_mean _ fun v _ => le_trans ?_ ((mul_le_mul_right p (.ofReal 0.004)).trans ((mean_mul ..).ge.trans (mean_mono _ fun o _ => ?_)))
    · rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    by_cases e : (∃ j, E (o j)) ∧ ∀ j, ¬ (E (o j) ∧ B x (o j))
    swap
    · rw [ind_neg e, mul_zero]; exact zero_le
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 ((choose_isSome (r := ⟨.stock, 0, 0, 0, 0, 0, Γ.ρ.hid, 0, 0, [], 0, []⟩)
      (t := image A s + image A ((model Γ τ).rest r)) (X := Core.Sim.cellsAt (ρ := Γ.ρ) A ((model Γ τ).sum A k x off v) u)
      (c := fun j => Core.Table.at g (o j))).2 e.1)
    have hp : Core.pickAt (ρ := Γ.ρ) (model Γ τ).f g (image A s + image A ((model Γ τ).rest r))
        (Core.Sim.cellsAt (ρ := Γ.ρ) A ((model Γ τ).sum A k x off v) u) o = some ⟨take 48 (o j), Core.Table.at g (o j)⟩ :=
      congrArg (Option.map fun j => (⟨take 48 (o j), Core.Table.at g (o j)⟩ : Pick)) hj
    rw [ind_pos e, mul_one, hp]
    refine ENNReal.ofReal_le_ofReal (le_of_le_of_eq (rate x _ fun l => e.2 j ⟨choose_filter (c := fun j => Core.Table.at g (o j)) hj, l⟩) ?_)
    exact (if_pos sound).symm
  have φ1 : φ ≠ ⊤ := mean_ind_ne_top _ _
  have φ2 : φ ≠ 0 := ((ENNReal.ofReal_pos.2 (by norm_num)).trans_le φ0).ne'
  have total : mean (coins Γ) (fun x => if Three.Sound A k.1 x then bad x else 0) ≤ φ * .ofReal (1.01 * (1 / 2 ^ 200)) := by
    refine le_trans (le_of_eq ?_) ((mean_mono (unif Out) (g := fun o => mean (coins Γ) fun x =>
      if Three.Sound A k.1 x then ind (E o ∧ B x o) else 0) fun o _ => ?_).trans (mean_mul_const ..).le)
    · rw [mean_comm]
      refine mean_congr _ fun x _ => ?_
      split_ifs
      exacts [rfl, (mean_const ..).symm]
    by_cases e : E o ∧ #(Three.hiddenSet k.1) = 1
    · rw [ind_pos e.1, one_mul]
      refine le_trans (mean_mono _ fun x _ => ?_) (streams F N r s k _ (fun n => ind (τ.top < n)) (1 / 2 ^ 200) hA ck e.2 e.1
        (fun n => (ind_le_one _).trans_eq (by rw [mul_one_div_cancel (by positivity), ENNReal.ofReal_one])) ?_)
      · split_ifs
        exacts [ind_mono fun h => h.2.2, le_rfl]
      · rw [mean_ind, ← ENNReal.ofReal_toReal (((mean_ind ..).symm.trans_ne (mean_ind_ne_top _ _)))]
        exact ENNReal.ofReal_le_ofReal F.tails.2
    · refine (mean_le _ fun x _ => ?_).trans zero_le
      split_ifs
      exacts [(ind_neg fun h => e ⟨h.1, h.2.1⟩).le, le_rfl]
  have off : mean (coins Γ) (fun x => ind (Off x)) ≤ .ofReal (7.3 / 2 ^ 200) := by
    have m := (mul_le_mul_right (mean_ind_mono (coins Γ) (E := Off) fun x _ h => by simpa [h.1] using h.2) _).trans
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
end Glaze.Committees
