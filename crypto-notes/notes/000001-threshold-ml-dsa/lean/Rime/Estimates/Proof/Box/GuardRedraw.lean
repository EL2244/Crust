import Rime.Estimates.Proof.Box.GuardMix
import Rime.Estimates.Proof.Box.One
open Common.Hop Rime.Constants
noncomputable section
namespace Rime.Estimates.Rest.Core.Mix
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
variable (G : Setting)
theorem try_le (E : Pair) : tryLaw G (some E) ≤
    chance (tryLaw G) (·.isSome) * G.dist.given E :=
  (given_mul (E := (·.isSome)) rfl).trans (mul_le_mul_right (le_map _ (·.getD 0) (some E)) _)
theorem avg_star (l : List (ℕ × ℕ)) (F : Option (List Pair × Pair) → ℝ≥0∞) (h : F none ≤ 0) :
    Common.avg (starLaw G l) F ≤ Common.avg (sampled G.dist l) fun x => F (some x) := by
  simp only [starLaw, sampled, avg_bind', avg_map']
  rw [Common.avg, ← (Option.some_injective _).tsum_eq fun x hx => ?_, Common.avg]
  · refine ENNReal.tsum_le_tsum fun E => ?_
    rw [avg_map']
    exact mul_le_mul_left ((try_le G E).trans (mul_le_of_le_one_left zero_le (chance_le_one ..))) _
  · rcases x with _ | E
    · exact (hx (mul_eq_zero_of_right _ ((avg_pure _ _).trans (le_antisymm h zero_le)))).elim
    · exact ⟨E, rfl⟩
theorem avg_pair {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (F : A × B → ℝ≥0∞) :
    Common.avg (unif (A × B)) F = Common.avg (unif A) fun a => Common.avg (unif B) fun b => F (a, b) := by
  unfold Common.avg
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (by simp) (by simp), mul_assoc]
theorem rare {φ : Figures} {t hidden widths} (H : φ.Common t hidden widths) {κ : Type}
    (μ : Key × Mat × Table → PMF κ) (E : κ → Prop)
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
    have a (f : Mat → ℝ≥0∞) : (Common.avg (unif (Key × Mat × Table)) fun x => f x.2.1) = Common.avg (unif Mat) f := by
      simp only [avg_pair, avg_const]
    have b (f : Table → ℝ≥0∞) : (Common.avg (unif (Key × Mat × Table)) fun x => f x.2.2) = Common.avg (unif Table) f := by
      simp only [avg_pair, avg_const]
    rw [← a, ← b]
variable (ρ : Row)
theorem startLaw_eq (exact : Bool) : startLaw ρ exact = (unif (Key × Mat × Table)).bind fun x =>
    (if exact then Piece.hinted ρ.dist ρ.family else sampled ρ.dist ρ.family).map fun s =>
      ⟨x.1, x.2.1, x.2.2, s.1, s.2⟩ := by cases exact <;> rfl
theorem avg_start (exact : Bool) (F : Start → ℝ≥0∞) : Common.avg (startLaw ρ exact) F = Common.avg (unif (Key × Mat)) fun i =>
    Common.avg (unif Table) fun g => Common.avg (if exact then Piece.hinted ρ.dist ρ.family else sampled ρ.dist ρ.family)
      fun s => F ⟨i.1, i.2, g, s.1, s.2⟩ := by
  simp only [startLaw_eq, avg_bind', avg_map', avg_pair]
theorem rare_start {φ : Figures} {t hidden widths} (H : φ.Common t hidden widths) (exact : Bool) :
    chance (startLaw ρ exact) (fun k => ¬ (φ.Good k.A ∧ φ.Even k.g)) ≤ .ofReal (φ.dA + φ.dE) := by
  rw [startLaw_eq]
  refine rare H _ _ fun x k hk e => ?_
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk
  exact e
end Rime.Estimates.Rest.Core.Mix
