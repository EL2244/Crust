import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgCurve
import MoulinUnaided.Proof.Box.AlgRead
import MoulinUnaided.Proof.Box.KeyCheck
import MoulinUnaided.Whole.KeyTests
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common Polynomial
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {O : Table} {s : State G}

theorem keyAt_eq (ok : G.Ok) {key : StoredShare} (many : Many G key) {k : Pair} (rg : InRange k) {r tk}
    (c : OnCurve key.home (whole r k tk) (s.sh key)) : s.keyAt key = k := by
  have e : ∑ j ∈ G.on key.home \ G.C, weight Fp (G.on key.home \ G.C) j • s.sh key j = whole r k tk := funext fun p => by
    obtain ⟨f, d, z, h⟩ := c p
    have two := (ok.2 key.home).2.1
    have deg : f.natDegree < #(G.on key.home \ G.C) := by
      by_cases e : f = 0
      · rw [e, natDegree_zero]; exact lt_of_lt_of_le (by omega) many
      · exact ((natDegree_lt_iff_degree_lt e).2 d).trans_le many
    rw [Finset.sum_apply, ← z, ← sum_weight ((node_injOn (wide_zmod Moulin.P (by norm_num)) ok key.home).mono
      (coe_subset.2 sdiff_subset)) f deg]
    exact sum_congr rfl fun j hj => by rw [h j hj]; rfl
  have v : (whole r k tk).v.s = modP k := Alg.s_of ..
  simp only [State.keyAt, e, v]
  exact reads.2.2 k rg
theorem true_le {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    PMF.pure (decide p) true ≤ PMF.pure (decide q) true := by
  by_cases a : p
  · simp [a, h a]
  · simp [a]
theorem inside : Inside := fun G O s ok => by
  constructor
  · simp only [brokenAt, broken, fixed_bind, fixed_matrices, PMF.pure_bind, fixed_pure]
    refine true_le fun h => by_contra fun n => ?_
    replace n := fun of => not_not.1 (not_exists.1 n of)
    rcases h with ⟨x, hx, fair, ⟨j, hj, no⟩ | ⟨many, no⟩⟩ | ⟨x, hx, y, hy, e, fx, fy, mx, my, ne⟩
    · obtain ⟨k, w⟩ := n x.1.of; exact no ((w x hx rfl fair).1 j hj)
    · obtain ⟨k, w⟩ := n x.1.of
      have w := w x hx rfl fair
      obtain ⟨tk, c⟩ := w.2.2.2.2.1
      exact no (keyAt_eq ok many w.2.1 c ▸ w)
    · obtain ⟨k, w⟩ := n x.1.of
      have a := w x hx rfl fx; have b := w y hy e.symm fy
      obtain ⟨_, c⟩ := a.2.2.2.2.1; obtain ⟨_, c'⟩ := b.2.2.2.2.1
      exact ne ((keyAt_eq ok mx a.2.1 c).trans (keyAt_eq ok my b.2.1 c').symm)
  · simp only [unfitAt, unfit, fixed_bind, fixed_matrices, PMF.pure_bind, fixed_pure]
    refine true_le fun h => by_contra fun n => ?_
    replace n := fun of => (not_or.1 (not_exists.1 n of)).imp_right not_not.1
    rcases h with ⟨x, hx, y, hy, e, ne⟩ | ⟨x, hx, fair, many, no⟩ | ⟨x, hx, y, hy, e, fx, fy, mx, my, ne⟩
    · exact (n x.1.of).1 ⟨x, hx, y, hy, rfl, e.symm, ne⟩
    · obtain ⟨k, w⟩ := (n x.1.of).2
      have w := w x hx rfl fair
      obtain ⟨tk, c⟩ := w.2.2.2
      exact no (keyAt_eq ok many w.1 c ▸ w)
    · obtain ⟨k, w⟩ := (n x.1.of).2
      have a := w x hx rfl fx; have b := w y hy e.symm fy
      obtain ⟨_, c⟩ := a.2.2.2; obtain ⟨_, c'⟩ := b.2.2.2
      exact ne ((keyAt_eq ok mx a.1 c).trans (keyAt_eq ok my b.1 c').symm)
end MoulinUnaided.Box
