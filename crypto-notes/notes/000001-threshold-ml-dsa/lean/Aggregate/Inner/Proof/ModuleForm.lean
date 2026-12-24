import Aggregate.Inner.Proof.Verifier.Errors
import Aggregate.Inner.Statement.ModuleForm
import Aggregate.Outer.Proof.ClaimFold.Stack
import Aggregate.Outer.Proof.MessageClaim.Top

/-! # The table of errors and the fold: proofs -/


namespace Aggregate.Rounds
open Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.ClaimFold Aggregate.Iop.MessageClaim

theorem lines_meet : [pins8, pins10, pins12].all (fun P => (lines P (2 ^ 256)).all fun x => decide (x ≤ 1 / 2 ^ 218)) =
    true := by decide +kernel

theorem errors : Errors :=
  ⟨fun P hP => ⟨(lines_ok P hP).1, fun x hx => of_decide_eq_true
    (List.all_eq_true.1 (List.all_eq_true.1 lines_meet P hP) x hx)⟩, by decide +kernel⟩

theorem joins : Joins := by
  intro E _ _ _ MU M Cz ln k mu sl cut key tab L S hk hln hCz hM hkey hS g P v fold true'
  have hk4 : k ≤ 4 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  have six := fun c (hc : c < k) => message_claim E MU M Cz ln k mu sl cut key tab c (L c) hk4 hc hln hCz hM hkey
  have held : ∀ j : Fin (6 * k), Held (zOf MU M Cz) (P j) := fun j =>
    (six (j / 6) (by have := j.isLt; omega)).2.2 (j % 6) (Nat.mod_lt _ (by norm_num))
  refine ⟨fun hfalse hq => ?_, fun htrue => ?_⟩
  · have bad : ∃ j : Fin (6 * k), ¬ Holds g (P j, v j) := by
      by_contra hn
      refine hfalse fun c hc => ⟨(six c hc).1.1 ?_, fun i hi => ((six c hc).2.1 i hi).1 ?_⟩
      · simpa only [P, v, show (6 * c + 5) / 6 = c by omega, show (6 * c + 5) % 6 = 5 by omega] using
          not_not.1 (not_exists.1 hn ⟨6 * c + 5, by omega⟩)
      · simpa only [P, v, show (6 * c + i) / 6 = c by omega, show (6 * c + i) % 6 = i by omega] using
          not_not.1 (not_exists.1 hn ⟨6 * c + i, by omega⟩)
    refine ((many_many E MU M Cz (6 * k) key (mtEntries ln k tab) S P v hCz hM hS held).2 bad).2 hq ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
    omega
  · have hg : extension (fun y => g fun x => ClaimFold.bit (y x)) = g := by
      funext x
      simp only [g, table]
      rw [extension_add, ← entrySum_eq_extension, ← entrySum_eq_extension]
    rw [← hg]
    refine many_complete E _ (6 * k) _ S _ _ _ _ (shape_order S hS) held fun j => ?_
    have hc : j.val / 6 < k := by have := j.isLt; omega
    rw [hg]
    by_cases h5 : j.val % 6 < 5
    · exact ((six _ hc).2.1 _ h5).2 ((htrue _ hc).2 _ h5)
    · simp only [P, v, show j.val % 6 = 5 by omega]
      exact (six _ hc).1.2 (htrue _ hc).1

end Aggregate.Rounds
