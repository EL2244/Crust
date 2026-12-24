import Refine.MoulinMajorityFull.Proof.ClaimStopsGame
import Refine.MoulinMajorityFull.Proof.ClaimTransfer
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup}

theorem unif_card_le {Y : Type} [Fintype Y] [Nonempty Y] (E : Set Y) [Fintype E] (T : ℕ)
    (hT : Fintype.card E * 2 ^ T ≤ Fintype.card Y) :
    (PMF.uniformOfFintype Y).toOuterMeasure E ≤ .ofReal (1 / 2 ^ T) := by
  have C0 : Fintype.card Y ≠ 0 := Fintype.card_ne_zero
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  generalize Fintype.card E = a at hT ⊢
  generalize Fintype.card Y = C at hT C0 ⊢
  have key : (a : ℝ≥0∞) * 2 ^ T ≤ C := by exact_mod_cast hT
  have p0 : (2 : ℝ≥0∞) ^ T ≠ 0 := pow_ne_zero _ two_ne_zero
  have pt : (2 : ℝ≥0∞) ^ T ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have b0 : (C : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 C0
  have bt : (C : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have r : ENNReal.ofReal (1 / 2 ^ T) = 1 / 2 ^ T := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, one_div]
  refine le_of_le_of_eq ?_ r.symm
  generalize (2 : ℝ≥0∞) ^ T = U at p0 pt key ⊢
  refine (ENNReal.div_le_iff b0 bt).2 ?_
  calc (a : ℝ≥0∞) = (a : ℝ≥0∞) * U / U := (ENNReal.mul_div_cancel_right p0 pt).symm
    _ ≤ (C : ℝ≥0∞) / U := ENNReal.div_le_div_right key _
    _ = 1 / U * (C : ℝ≥0∞) := by rw [ENNReal.div_eq_inv_mul, one_div]

theorem window_zero (o : ℕ) (ho : o + 32 ≤ 2 ^ 25) :
    (PMF.uniformOfFintype MoulinMajority.Stream).toOuterMeasure {s | ∀ i < 32, nth s (o + i) = 0} ≤ .ofReal (1 / 2 ^ 256) := by
  set E := {s : MoulinMajority.Stream | ∀ i < 32, nth s (o + i) = 0}
  refine unif_card_le E 256 ?_
  let f : E × (Fin 32 → Fin 256) → MoulinMajority.Stream := fun p j =>
    if h : o ≤ j.val ∧ j.val < o + 32 then p.2 ⟨j.val - o, by omega⟩ else p.1.1 j
  have hf : Injective f := by
    rintro ⟨⟨s, hs⟩, a⟩ ⟨⟨s', hs'⟩, a'⟩ e
    have ea : a = a' := by
      funext i
      have := congrFun e ⟨o + i.val, by omega⟩
      simp only [f, show o ≤ o + i.val ∧ o + i.val < o + 32 from ⟨by omega, by omega⟩] at this
      simpa using this
    have es : s = s' := by
      funext j
      by_cases hj : o ≤ j.val ∧ j.val < o + 32
      · have z1 := hs (j.val - o) (by omega)
        have z2 := hs' (j.val - o) (by omega)
        have hlt : o + (j.val - o) < 2 ^ 25 := by omega
        simp only [nth, hlt, dif_pos] at z1 z2
        have ej : (⟨o + (j.val - o), hlt⟩ : Fin (2 ^ 25)) = j := Fin.ext (by simp; omega)
        rw [ej] at z1 z2
        rw [z1, z2]
      · have := congrFun e j
        simpa only [f, hj, dif_neg, not_false_eq_true] using this
    subst ea es
    rfl
  have c := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    show (256 : ℕ) ^ 32 = 2 ^ 256 from (show (256 : ℕ) ^ 32 = (2 ^ 8) ^ 32 from rfl).trans (pow_mul 2 8 32).symm] at c
  exact c

theorem blank_le : (PMF.uniformOfFintype MoulinMajority.Stream).toOuterMeasure {s | Blank s} ≤ .ofReal (2 / 2 ^ 255) := by
  have e : {s : MoulinMajority.Stream | Blank s} = {s | ∀ i < 32, nth s (0 + i) = 0} ∪ {s | ∀ i < 32, nth s (32 + i) = 0} := by
    ext s; simp only [Blank, Set.mem_union, Set.mem_ofPred_eq, zero_add]
  rw [e]
  refine (MeasureTheory.measure_union_le _ _).trans ?_
  refine (add_le_add (window_zero 0 (by norm_num)) (window_zero 32 (by norm_num))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem audit_eq : (PMF.uniformOfFintype MoulinMajority.Stream).toOuterMeasure {s | AuditSpent s} = .ofReal auditChance := by
  rw [auditChance, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one _ _))]
theorem spent_eq (m : ℕ) : (PMF.uniformOfFintype MoulinMajority.Stream).toOuterMeasure {s | Spends s m} = .ofReal (spentChance m) := by
  rw [spentChance, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one _ _))]
  rfl

theorem okH : (searchOn (G := G) rareH).Ok fun _ => ENNReal.ofReal ballChance := by
  intro _ x
  refine ⟨trivial, ?_⟩
  show (Point.dist x).toOuterMeasure (rareH x) ≤ _
  rcases x with (y | _ | _) | (_ | _ | _)
  · by_cases hy : y.length = 48
    · simp only [rareH, hy, if_true]
      rw [ballChance, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one _ _))]
      exact le_of_eq rfl
    · simp only [rareH, hy, if_false, MeasureTheory.measure_empty, zero_le]
  all_goals simp only [rareH, MeasureTheory.measure_empty, zero_le]

theorem okGP : (searchOn (G := G) rareGP).Ok fun _ =>
    ENNReal.ofReal (spentChance Moulin.P + spentChance q + 2 / 2 ^ 255 + auditChance) := by
  intro _ x
  refine ⟨trivial, ?_⟩
  show (Point.dist x).toOuterMeasure (rareGP x) ≤ _
  have n1 := spentChance_nonneg Moulin.P
  have n2 := spentChance_nonneg q
  have n3 := auditChance_nonneg
  have sum3 : ENNReal.ofReal (spentChance Moulin.P) + ENNReal.ofReal (spentChance q) + ENNReal.ofReal (2 / 2 ^ 255) +
      ENNReal.ofReal auditChance = ENNReal.ofReal (spentChance Moulin.P + spentChance q + 2 / 2 ^ 255 + auditChance) := by
    have n4 : (0 : ℝ) ≤ 2 / 2 ^ 255 := by positivity
    rw [ENNReal.ofReal_add (add_nonneg (add_nonneg n1 n2) n4) n3, ENNReal.ofReal_add (add_nonneg n1 n2) n4, ENNReal.ofReal_add n1 n2]
  rcases x with (_ | _ | _) | (_ | l | _)
  any_goals simp only [rareGP, MeasureTheory.measure_empty, zero_le]
  · show (PMF.uniformOfFintype MoulinMajority.Stream).toOuterMeasure _ ≤ _
    have sub : {s : MoulinMajority.Stream | l ≠ label "tie" ∧ (Spends s Moulin.P ∨ Spends s q ∨ (l = label "source" ∧ Blank s) ∨
        (l = label "audit" ∧ AuditSpent s))} ⊆ {s | Spends s Moulin.P} ∪ {s | Spends s q} ∪ {s | Blank s} ∪ {s | AuditSpent s} := by
      intro s hs; rcases hs.2 with h | h | h | h
      exacts [Or.inl (Or.inl (Or.inl h)), Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h.2), Or.inr h.2]
    refine (MeasureTheory.measure_mono sub).trans ((MeasureTheory.measure_union_le _ _).trans ?_)
    refine (add_le_add ((MeasureTheory.measure_union_le _ _).trans (add_le_add (MeasureTheory.measure_union_le _ _) blank_le))
      (le_of_eq audit_eq)).trans ?_
    rw [spent_eq, spent_eq, sum3]
  · show (PMF.uniformOfFintype MoulinMajority.Stream).toOuterMeasure _ ≤ _
    refine (MeasureTheory.measure_union_le {s : MoulinMajority.Stream | Spends s Moulin.P} {s | Spends s q}).trans ?_
    rw [spent_eq, spent_eq, ← sum3]
    exact le_self_add.trans le_self_add
end Refine.MoulinMajorityFull
