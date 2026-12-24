import Witnesses.PrunedChain
import DigestLedgerStamps.OneCellStamp
/-! A chain of the validator that reads stamps: eleven empty blocks, then one cell under a stamp of its own, with raw paths. -/
set_option linter.deprecated false
namespace Link.Witness
open TowerField Leaf ClearedLeafRows
theorem empty_blocks : ∀ n < 1000, ∃ s q l, PReach C 5 s q l (zl = Z) False ∧ s.ctx = List.replicate n (rootOf [], 0) ∧ s.filed = [] ∧
    s.leaves = [] ∧ s.fees = 0 ∧ ∀ a, q a = (List.range n).foldl (fun x t => x.close t) { root := zl }
  | 0, _ => ⟨_, _, _, .init, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | n+1, h => by
    obtain ⟨s, q, l, r, e0, e1, e2, e3, e4⟩ := empty_blocks n (by omega)
    have len : s.ctx.length = n := by simp [e0]
    have k := PReach.close [] 0 [] 0 0 r ⟨by omega, by simp, by simp, Nat.le_refl _, by simp, by rw [e3]; simp [C, env], Nat.zero_le _,
      by simp, by simp [e2, CLed.mints, mintQ]⟩
    exact ⟨_, _, _, k, by simp only [capply, e0, List.replicate_succ']; rfl, e1, by simp [capply, e2, CLed.mints, mintQ], rfl,
      fun a => by rw [List.range_succ, List.foldl_append, ← e4 a, len]; rfl⟩
theorem td_ne : ev C.G ("td", Z.l ++ Z.l) ≠ Z := by fast_hash; decide +kernel
theorem stamp_chain : ∃ s q l B M, PReach C 5 s q l B M ∧ ¬ B ∧ ¬ M ∧ s.filed.length = 2 := by
  obtain ⟨s, q, l, r, e0, e1, -, -, e4⟩ := empty_blocks 11 (by omega)
  have e5 : ∀ a, q a = early 0 := fun a => (e4 a).trans rfl
  have c : s.c (sp 0 0 (rootOf [])).tx.h = (rootOf [], 0) := by rw [CLed.c, e0]; rfl
  have nf : key 0 ≠ Z ∧ key 1 ≠ Z ∧ key 0 ≠ key 1 := by decide +kernel
  have x : ∀ y, y ≠ Z → X C.G 5 (85 - 5) zl y u00 := fun y h => ⟨Nat.zero_le _, rfl, h.symm, h.symm, h.symm⟩
  have kp : ∀ a, (zl, 0, (sp 0 0 (rootOf [])).tx.h) ∈ (q a).kept := fun a => by rw [e5]; exact .tail _ (.head _)
  have a := cells_q (c := 5) kp _ _ ((sp_ok (i := 0) (h := 0) (rt := rootOf []) (by omega) (by omega)).cells 0 rfl)
  obtain ⟨o1, o2, o3⟩ := one_cell (C := C) (c := 5) (q := q) (u0 := u00) (u1 := u00) (Spec.stmt_eq (s := sp 0 0 (rootOf [])) 0 rfl).symm
    ⟨a.1, a.2.1, ⟨kp _, x _ nf.1⟩, ⟨kp _, x _ nf.2.1⟩, trivial⟩
  have k := PReach.tx (sp 0 0 (rootOf [])).tx _ _ _ r o1
    ⟨nofun, rfl, by simp [e0], by simp [e0, sp, Spec.tx],
      by rw [c]; exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl⟩, by rw [c]; exact o2⟩
    ⟨List.nodup_cons.2 ⟨fun m => nf.2.2 (List.mem_singleton.1 m), List.nodup_singleton _⟩,
      List.forall_mem_cons.2 ⟨⟨nf.1, by rw [e5]; exact List.not_mem_nil⟩, List.forall_mem_singleton.2 ⟨nf.2.1, by rw [e5]; exact List.not_mem_nil⟩⟩⟩
  refine ⟨_, _, _, _, _, k, not_or.2 ⟨zl_ne, ?_⟩, not_or.2 ⟨id, fun z => td_ne (o3 z)⟩, by simp only [capply, e1]; rfl⟩
  rintro (⟨_, ⟨⟩, -⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | z | z | ⟨⟨⟩⟩) <;> exact no_coll_empty _ z
end Link.Witness
#print axioms Link.Witness.stamp_chain
