import Moulin.Proof.Chain.TopJoin
import MoulinMajority.Proof.Reduction.Plan
noncomputable section
namespace MoulinMajority.Reduction
open Moulin.Proof Moulin.Proof.Chain MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Finset Function Shared.Games Common
open Common (Gains Sends)
open Common.Hop (Tools)
open Common.Hop (chance_nonneg)

theorem core_le (guards : Guards) (dithers : Dithers) (tilts : Tilts) (sets : Sets) (swaps : Swaps) (ends : Ends)
    {C L} (hG : TheoremG L) (hM : Mixes) (B : Inner) (v : Gains) (hv : v.Bounds Ask.isOra B) :
    (core C .real false).chance B ≤ coreBound C L v (34 * C.opens + 6) B := by
  have s0 : 0 ≤ L.s0 := zero_le_one.trans hG.1
  have s1 : 0 ≤ L.σ := zero_le_one.trans hG.2.1
  have a := near_le (chance_nonneg _ _) (sets C B v hv)
    ((swaps C B).trans (mul_le_mul_of_nonneg_left (ends C B) (pow_nonneg swapped_nonneg _)))
  have b := (tilts C L B hG hM).trans (add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (chance_nonneg _ _) a (by norm_num)) (by positivity)) le_rfl)
  have c := (dithers C B).trans (mul_le_mul_of_nonneg_left b (pow_nonneg dithered_nonneg _))
  exact (guards C B).trans (by rw [add_comm]; exact add_le_add le_rfl c)

theorem bound_of (T : Tools) (splits : Splits) (tests : Tests) (moves : Moves) (plants : Plants) (guards : Guards)
    (dithers : Dithers) (tilts : Tilts) (sets : Sets) (swaps : Swaps) (ends : Ends) (profiles : Profiles) :
    Bound := by
  intro C L a hG hM h1 h2 B v M hv hs
  refine (splits C B).trans (sum_le_sum fun κ _ => ?_)
  obtain ⟨one', core', core0, -, -⟩ := profiles C
  obtain ⟨⟨ans, r1⟩, w1, m1⟩ := one' κ
  obtain ⟨ans', r2⟩ := core'
  have p1 := T.passes _ _ _ _ _ _ _ _ (oneKey C κ) _ _ id (T.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r1).1
  have p2 := T.passes _ _ _ _ _ _ _ _ (keyFree C) _ _ (max · 1) (T.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r2).1
  have o1 := (T.owns _ _ _ _ _ _ _ _ (oneKey C κ) _ _ B M hs).1 _ _ (steps_below w1)
  have o1' := (T.owns _ _ _ _ _ _ _ _ (oneKey C κ) _ _ B M hs).1 _ _ m1
  have s1 := p1.2.1 B _ o1'
  have v1 := p1.1 ⟨[]⟩ B v _ o1 hv
  have o2 := (T.owns _ _ _ _ _ _ _ _ (keyFree C) _ _ _ _ s1).1 _ _ (steps_below core0)
  have v2 := p2.1 ⟨(0, 0, none)⟩ _ _ _ o2 v1
  have c := (plants C _).trans (core_le guards dithers tilts sets swaps ends hG hM _ _ v2)
  have e : coreBound C L ((v.under id (34 * (M + 2))).under (max · 1) (0 * (1 * (M + 2) + 2))) (34 * C.opens + 6)
      ((keyFree C).run ((oneKey C κ).run B)) = coreBound C L v (34 * (C.opens + M) + 74) ((keyFree C).run ((oneKey C κ).run B)) := by
    simp only [coreBound, Gains.under, id, max_self, zero_mul, mul_zero, add_zero, one_mul]
    rw [show 34 * C.opens + 6 + 34 * (M + 2) = 34 * (C.opens + M) + 74 by ring]
  have θ : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  exact (tests C _).trans ((moves C _ a h1 h2).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (chance_nonneg _ _) (c.trans e.le) θ) (Real.rpow_nonneg (psibar_nonneg a) _))))
theorem counted_of (T : Tools) (b : Bound) : Counted := fun C L a hG hM h1 h2 B n M hn hs =>
  b C L a hG hM h1 h2 B _ M ((T.meets _ _ _ _ Call.isOra).1 B n hn) hs
theorem quantum_of (T : Tools) (b : Bound) : Quantum := fun C L a hG hM h1 h2 B n d h M hn hs =>
  b C L a hG hM h1 h2 _ _ M ((T.meets _ _ _ _ Call.isOra).2 B n d h hn) hs
theorem host : OraclesForwarded := fun _ _ _ => rfl
end MoulinMajority.Reduction
