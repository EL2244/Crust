import OracleKit.ClassicClosed
import OracleKit.ClassicBad
import OracleKit.Examples
/-! The list of queries in the small runs. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y] (a b : X)

theorem ket_ne {W : Type} (w₀ w : W) : ket w₀ w ≠ 0 ↔ w = w₀ := by simp [ket]
theorem nm_ket {W : Type} [Fintype W] (w₀ : W) : nm (ket w₀) ^ 2 = 1 := by simpa [wt, nm_sq] using wt_ket (fun _ => True) w₀
/-- A Close after a query at the point meets the list, and a Close before it does not. -/
theorem list_eval : (askEarly a : One X Y).Classic ∧ (askEarly a : One X Y).betaList = 1 ∧
    (askClosed a : One X Y).Classic ∧ (askClosed a : One X Y).betaList = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [askEarly, askClosed, Prog.Classic, Prog.All, Prog.betaList, Prog.sumL, Log.next, Op.seq, askAt, callAt,
    wt_const, Cfg.next, Op.kraus, start_eq, query_ket, cut_ket, Fits, wid_one, Op.Hits, ket_ne, nm_ket, nm_zero]
/-- Two queries put a collision of whole values into the list with probability 1/|Y|. -/
theorem two_collide (ne : a ≠ b) (H' : X → Y) : (askTwo a b : Prog X Y Unit _ 2 2).Classic ∧
    (askTwo a b : Prog X Y Unit _ 2 2).badList H' (fun _ => Collide id fun _ _ => True) = 1 / Fintype.card Y := by
  have w2 : wid ![some a, some b] = 2 := by
    rw [wid, filter_true_of_mem fun j _ => by fin_cases j <;> simp]; simp
  have co : ∀ (H : X → Y) (A : Finset X), (∀ x, x ∈ A ↔ x = a ∨ x = b) →
      (Collide id (fun _ _ => True) (listed A H) ↔ H a = H b) := fun H A k => by
    refine ⟨fun ⟨x, x', y, y', n, _, e, e', d⟩ => ?_, fun e => ⟨a, b, H a, H b, ne, trivial, by simp [listed, k], by simp [listed, k], e⟩⟩
    simp only [listed, k, ite_eq_iff, Option.some.injEq, reduceCtorEq, and_false, or_false, id] at e e' d
    obtain ⟨rfl | rfl, rfl⟩ := e <;> obtain ⟨rfl | rfl, rfl⟩ := e' <;> simp_all
  refine ⟨by simp [askTwo, Prog.Classic, Prog.All, Op.seq], ?_⟩
  have two : 𝔼 H : X → Y, (if H a = H b then 1 else 0 : ℝ) = 1 / Fintype.card Y := by
    rw [← merge_mean {a}]
    simp [merge, ne.symm, coord_eq]
  rw [← two]
  refine expect_congr rfl fun H _ => ?_
  simp [askTwo, Prog.sumL, Log.next, Op.seq, wt_const, Cfg.next, Op.kraus, start_eq, query_ket, cut_ket, Fits, w2, Op.Hits,
    ket_ne, nm_ket, nm_zero, apply_ite nm]
  rw [co H _ fun x => by simp [Fin.exists_fin_two, eq_comm]]
  simp [cut_zero, nm_zero]

end OracleKit
