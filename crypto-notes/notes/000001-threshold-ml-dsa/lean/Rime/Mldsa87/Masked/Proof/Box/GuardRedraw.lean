import Rime.Mldsa87.Masked.Proof.Box.GuardMix
import Rime.Mldsa87.Masked.Proof.Box.StartSpec
open Common.Hop Rime.Constants Rime.Mldsa87.MaskedForm.Constants
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Mix
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {α : Type}

theorem given_mul {p : PMF α} {E : α → Prop} {x : α} (hx : E x) : p x ≤ chance p E * given p E x := by
  by_cases h0 : p x = 0
  · rw [h0]; exact zero_le
  have h : ∃ x ∈ {x | E x}, x ∈ p.support := ⟨x, hx, h0⟩
  have e : chance p E = ∑' y, ({x | E x} : Set α).indicator p y := PMF.toOuterMeasure_apply ..
  have n0 : chance p E ≠ 0 := fun z => h0 (by
    have := ENNReal.tsum_eq_zero.1 (e ▸ z) x
    rwa [Set.indicator_of_mem (show x ∈ {x | E x} from hx)] at this)
  have n1 : chance p E ≠ ⊤ := e ▸ p.tsum_coe_indicator_ne_top _
  rw [given, dif_pos h, PMF.filter_apply, ← e, Set.indicator_of_mem (show x ∈ {x | E x} from hx), mul_comm (p x), ← mul_assoc,
    ENNReal.mul_inv_cancel n0 n1, one_mul]
theorem chance_le_one (p : PMF α) (E : α → Prop) : chance p E ≤ 1 := by
  rw [← avg_event]; exact (avg_mono _ fun r => by split_ifs <;> simp).trans (avg_const _ 1).le
theorem le_map {β : Type} (p : PMF α) (f : α → β) (x : α) : p x ≤ p.map f (f x) := by
  rw [PMF.map_apply]; exact le_trans (by simp) (ENNReal.le_tsum x)
theorem pure_at (a b : α) : (pure a : PMF α) b = if b = a then 1 else 0 := PMF.pure_apply a b
variable (G : Setting)
def Passes (E : Pair) : Prop := G.t < G.n ∨ G.redraw (scaled E)
theorem piece_split (l : List (Fin 64)) : ∃ w : Fin 64 → ℝ≥0∞, ∀ r E,
    pieceLaw G l (some (r, E)) = w r * if Passes G E then tryLaw G (some E) else 0 := by
  induction l with
  | nil => exact ⟨0, fun r E => by simp [pieceLaw, pure_at]⟩
  | cons a l ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨fun r => (if r = a then 1 else 0) + chance (tryLaw G) (∃ E ∈ ·, ¬ Passes G E) * w r, fun r E => ?_⟩
    rw [pieceLaw, PMF.bind_apply, add_mul, mul_assoc, ← hw, ← avg_event, mul_comm (Common.avg _ _), ← avg_mul]
    have one : (if r = a then (1 : ℝ≥0∞) else 0) * (if Passes G E then tryLaw G (some E) else 0) =
        Common.avg (tryLaw G) fun x => if x = some E ∧ r = a ∧ Passes G E then 1 else 0 := by
      rw [Common.avg, tsum_eq_single (some E) fun x hx => by simp [hx]]
      by_cases h : r = a <;> by_cases h' : Passes G E <;> simp [h, h']
    rw [one, ← avg_add]
    refine tsum_congr fun x => congrArg _ ?_
    rcases x with _ | E'
    · simp [pure_at]
    · by_cases h : Passes G E'
      · have h' : G.t < G.n ∨ G.redraw (scaled E') := h
        simp only [h', if_true, Option.mem_def, Option.some.injEq, exists_eq_left', h, not_true, if_false, mul_zero, add_zero]
        by_cases e : E' = E
        · subst e; by_cases e : r = a <;> simp [e, h, pure_at]
        · simp [e, Ne.symm e, pure_at]
      · have h' : ¬ (G.t < G.n ∨ G.redraw (scaled E')) := h
        have e : ¬ (E' = E ∧ r = a ∧ Passes G E) := fun ⟨a, _, c⟩ => h (a ▸ c)
        simp only [h', if_false, Option.mem_def, Option.some.injEq, exists_eq_left', h, not_false_eq_true, if_true, e, mul_one,
          zero_add]
theorem weight_le {w : Fin 64 → ℝ≥0∞} (hw : ∀ r E, pieceLaw G (List.finRange 64) (some (r, E)) =
    w r * if Passes G E then tryLaw G (some E) else 0) (r : Fin 64) :
    w r * chance (tryLaw G) (∃ E ∈ ·, Passes G E) ≤ count G r := by
  have e : chance (tryLaw G) (∃ E ∈ ·, Passes G E) = ∑' E, if Passes G E then tryLaw G (some E) else 0 := by
    rw [← avg_event, Common.avg, ← (Option.some_injective _).tsum_eq fun x hx => ?_]
    · exact tsum_congr fun E => by by_cases h : Passes G E <;> simp [h]
    · rcases x with _ | E
      · simp at hx
      · exact ⟨E, rfl⟩
  rw [e, ← ENNReal.tsum_mul_left, count, PMF.map_apply]
  refine le_trans (ENNReal.tsum_le_tsum fun E => ?_)
    (ENNReal.tsum_comp_le_tsum_of_injective (f := fun E => some (r, E)) (fun a b h => by simpa using h) _)
  rw [← hw, if_pos (by simp)]
  exact (given_mul (E := (·.isSome)) rfl).trans (mul_le_of_le_one_left zero_le (chance_le_one ..))
theorem try_le (E : Pair) : tryLaw G (some E) ≤
    chance (tryLaw G) (·.isSome) * G.dist.given E :=
  (given_mul (E := (·.isSome)) rfl).trans (mul_le_mul_right (le_map _ (·.getD 0) (some E)) _)
theorem piece_le (r : Fin 64) (E : Pair) : pieceLaw G (List.finRange 64) (some (r, E)) ≤
    .ofReal (1 / passRate G) * (count G r * G.dist.given E) := by
  obtain ⟨w, hw⟩ := piece_split G (List.finRange 64)
  have c := weight_le G hw r
  rw [hw]
  split_ifs with p
  swap
  · simp
  by_cases z : tryLaw G (some E) = 0
  · simp [z]
  refine (mul_le_mul_right (try_le G E) _).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  by_cases h : G.t < G.n ∨ ∀ x, G.redraw x
  · have e : (fun x : Option Pair => ∃ E ∈ x, Passes G E) = fun x => x.isSome = true :=
      funext fun x => by have := fun y => h.imp_right (· (scaled y)); cases x <;> simp [Passes, this]
    rw [e] at c
    rw [passRate, if_pos h]; simpa using c
  · have e : (fun x : Option Pair => ∃ E ∈ x, Passes G E) = fun x => ∃ E ∈ x, G.redraw (scaled E) = true :=
      funext fun x => by simp [Passes, (not_or.1 h).1]
    rw [e] at c
    rw [passRate, if_neg h]
    generalize hx : chance (tryLaw G) (fun x => ∃ E ∈ x, G.redraw (scaled E) = true) = x at c ⊢
    have x1 : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hx ▸ chance_le_one ..)
    by_cases x0 : x = 0
    · have : tryLaw G (some E) ≤ x := by
        rw [← hx, ← avg_event]
        exact le_trans (by simp [p.resolve_left (not_or.1 h).1]) (ENNReal.le_tsum (some E))
      exact (z (le_antisymm (x0 ▸ this) zero_le)).elim
    · rw [one_div, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos x0 x1), ENNReal.ofReal_toReal x1]
      refine (mul_le_of_le_one_right zero_le (chance_le_one ..)).trans ?_
      rw [← one_mul (w r), ← ENNReal.inv_mul_cancel x0 x1, mul_assoc, mul_comm x]
      exact mul_le_mul_right c _
theorem avg_piece (F : Option (Fin 64 × Pair) → ℝ≥0∞) (h : F none ≤ 0) : Common.avg (pieceLaw G (List.finRange 64)) F ≤
    .ofReal (1 / passRate G) * Common.avg (count G) fun r => Common.avg G.dist.given fun E => F (some (r, E)) := by
  rw [Common.avg, ← (Option.some_injective _).tsum_eq fun x hx => ?_, ENNReal.tsum_prod', Common.avg, ← ENNReal.tsum_mul_left]
  · refine ENNReal.tsum_le_tsum fun r => ?_
    rw [Common.avg, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun E => (mul_le_mul_left (piece_le G r E) _).trans (by simp only [mul_assoc, le_refl])
  · rcases x with _ | E
    · simp [le_antisymm h zero_le] at hx
    · exact ⟨E, rfl⟩
theorem passRate_nonneg : 0 ≤ 1 / passRate G := by
  unfold passRate; split_ifs
  · norm_num
  · exact one_div_nonneg.2 ENNReal.toReal_nonneg
theorem avg_pair {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (F : A × B → ℝ≥0∞) :
    Common.avg (unif (A × B)) F = Common.avg (unif A) fun a => Common.avg (unif B) fun b => F (a, b) := by
  unfold Common.avg
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (by simp) (by simp), mul_assoc]
theorem rare {φ : Figures} {t hidden dist widths} (H : φ.Common t hidden dist widths) {κ : Type}
    (μ : Key × Mat × Constants.Table → PMF κ) (E : κ → Prop)
    (e : ∀ x, ∀ k ∈ (μ x).support, E k → ¬ (φ.Good x.2.1 ∧ φ.Even x.2.2)) :
    chance ((unif _).bind μ) E ≤ .ofReal (φ.dA + φ.dE) := by
  rw [ENNReal.ofReal_add H.signs.1 H.signs.2.1, ← avg_event, avg_bind']
  refine le_trans ?_ (add_le_add H.good H.even)
  refine (avg_mono _ (f' := fun x => @ite _ (¬ φ.Good x.2.1) (propDecidable _) 1 0 +
    @ite _ (¬ φ.Even x.2.2) (propDecidable _) 1 0) fun x => ?_).trans ?_
  · refine (avg_le_avg fun k hk => ?_).trans (avg_const ..).le
    by_cases h : E k
    · have := e x k hk h
      by_cases a : φ.Good x.2.1 <;> by_cases b : φ.Even x.2.2 <;> simp_all
    · simp [h]
  · rw [avg_add, ← avg_event, ← avg_event]
    have a (f : Mat → ℝ≥0∞) : (Common.avg (unif (Key × Mat × Constants.Table)) fun x => f x.2.1) = Common.avg (unif Mat) f := by
      simp only [avg_pair, avg_const]
    have b (f : Constants.Table → ℝ≥0∞) : (Common.avg (unif (Key × Mat × Constants.Table)) fun x => f x.2.2) = Common.avg (unif Constants.Table) f := by
      simp only [avg_pair, avg_const]
    rw [← a, ← b]
theorem avg_start (exact : Bool) (F : Start → ℝ≥0∞) : Common.avg (startLaw G exact) F = Common.avg (unif (Key × Mat)) fun i =>
    Common.avg (unif Constants.Table) fun g => Common.avg (count G) fun r =>
      Common.avg (if exact then G.dist.exact else G.dist.given) fun s => F ⟨i.1, i.2, g, r, s⟩ := by
  have e : startLaw G exact = (unif (Key × Mat × Constants.Table)).bind fun x => (count G).bind fun r =>
      (if exact then G.dist.exact else G.dist.given).bind fun s =>
        .pure ⟨x.1, x.2.1, x.2.2, r, s⟩ := by cases exact <;> rfl
  simp only [e, avg_bind', avg_pure, avg_pair]
theorem rare_start {φ : Figures} {t hidden dist widths} (H : φ.Common t hidden dist widths) (exact : Bool) :
    chance (startLaw G exact) (fun k => ¬ (φ.Good k.A ∧ φ.Even k.g)) ≤ .ofReal (φ.dA + φ.dE) := by
  refine rare H _ _ fun x k hk e => ?_
  have : k.A = x.2.1 ∧ k.g = x.2.2 := by
    cases exact <;> simp only [bind, pure, Bool.false_eq_true, if_true, if_false, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hk <;>
      obtain ⟨r, -, s, -, rfl⟩ := hk <;> exact ⟨rfl, rfl⟩
  rwa [← this.1, ← this.2]
end Rime.Mldsa87.MaskedForm.Core.Mix
