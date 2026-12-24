import Refine.MoulinMajorityFull.Proof.CircuitCalls
import Refine.MoulinMajorityFull.Proof.ProgramIs
open Moulin
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Moulin.Proof

theorem Prog.Is.revalue {c : program.Program} {m : Prog} {n : ℕ} {f g : (ℕ → Fp) → ℕ → Fp}
    (h : Prog.Is c (m.node n f false).2) (e : m.follows = false → ∀ v, ∀ i < n, g (m.path v) i = f (m.path v) i) :
    Prog.Is c (m.node n g false).2 := by
  have old (ys) (w : ℕ) (hw : w < m.wires) : (m.node n g false).2.val ys w = (m.node n f false).2.val ys w := by
    simp only [Prog.node, if_neg (show ¬ (m.wires ≤ w ∧ w < m.wires + n) by omega)]
  refine { h with nodes := ⟨fun x hx => ?_, h.nodes.2⟩, points := fun d => ⟨(h.points d).1, fun w hw => ?_⟩ }
  · obtain ⟨a, b, r, k⟩ := h.nodes.1 x hx
    have top : x.out.val + x.len.val ≤ m.wires := by
      by_contra q
      have := (h.nodes.2.2 (x.out.val + x.len.val - 1)).2 ⟨x, hx, by omega, by omega⟩
      have r' : x.out.val + x.len.val ≤ m.wires + n := r
      simp only [Prog.node, if_pos (show m.wires ≤ x.out.val + x.len.val - 1 ∧ x.out.val + x.len.val - 1 < m.wires + n by omega)] at this
      cases this
    refine ⟨a, b, r, ?_⟩
    rcases k with ⟨k1, k2, k3, k4, k5⟩ | ⟨k1, k2, l, k3, k4, k5⟩ | ⟨k1, k2, z, p, v, k3, k4, k5, k6, k7, k8⟩
    · refine .inl ⟨k1, k2, k3, k4, fun ys => ?_⟩
      rw [old ys _ (by omega), k5 ys]
      exact congrArg _ (List.map_congr_left fun z hz => congrArg (_ * ·) (old ys _ (lt_of_lt_of_le (k4 z hz).1 (by omega))).symm)
    · refine .inr (.inl ⟨k1, k2, l, k3, k4, fun ys i hi => ?_⟩)
      rw [old ys _ (by omega), k5 ys i hi]
      exact congrArg _ (List.map_congr_left fun z hz =>
        congrArg (_ * ·) (old ys _ (lt_of_lt_of_le ((k4 z hz).2.1 i hi) (by omega))).symm)
    · refine .inr (.inr ⟨k1, k2, z, p, v, k3, k4, k5, k6, k7, fun ys i hi => ?_⟩)
      rw [old ys _ (by omega), k8 ys i hi]
      exact Prog.apply_congr _ (fun j hj => (old ys _ (lt_of_lt_of_le (k7 j hj) (by omega))).symm) hi
  · obtain ⟨a, b, r⟩ := (h.points d).2 w hw
    refine ⟨a, fun q v => (b q v).trans ?_, r⟩
    show (if _ then _ else _) = if _ then _ else _
    split_ifs with u
    · exact (e d v _ (by omega)).symm
    · rfl
theorem Prog.Is.relane {c : program.Program} {m : Prog} {l : List (Wv × By)} {n : ℕ} {g : (ℕ → Fp) → ℕ → Fp}
    (h : Prog.Is c (m.lanes l).2) (hn : (l.headD (⟨0, 0, 0, 0⟩, .one)).1.len = n)
    (hr : ∀ z ∈ l, (∀ n, z.2.reads n = none) ∧ ¬ m.Waits z.1)
    (e : m.follows = false → ∀ v, ∀ i < n, g (m.path v) i =
      (l.map fun z => z.2.lane m.kept (m.path v) i * m.val (m.path v) (z.1.get m.lists i)).sum) :
    Prog.Is c (m.node n g false).2 := by
  subst hn
  unfold Prog.lanes at h
  dsimp only at h
  rw [List.any_eq_false.2 fun z hz => by simp [(hr z hz).1, (hr z hz).2]] at h
  exact h.revalue e
end Refine.MoulinMajorityFull
