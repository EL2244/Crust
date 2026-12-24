import LedgerRules.DevicePress
/-! What consent bounds beside the payments: fee cap, vbal, surplus, life; and the spent value is what the pages add up to. -/
namespace LedgerRules.ChainCircuits.DevicePress
open List
variable {W : Type} [DecidableEq W] {o : Ops W} {A : Tab W} {d : Nat} {sd : W} {R : Reads W}
theorem limits {one sole tab ys gs c en ln own F x r M} (on : ∀ B ∈ tab, ∀ k, B.par.off k = false)
    (h : pressK o A d sd R one sole tab ys gs c en ln own F x = some r) (u : consents M r.2 = true) : ∃ B ∈ tab.find? (·.par.branch == F.q.hd.branch),
    sumV (F.q.acts true) = ((F.pays o B.par).map (·.2)).sum + (F.tail o B.par).1 + M.out ∧
    (F.tl = none → ∀ f ∈ F.q.fee, (F.tail o B.par).1 - (f.2.2.1.toNat - f.2.2.2.toNat) ≤ M.cap) ∧ ((∀ s ∈ r.1.1.2.2.2.2.2, s.2 ≤ M.tip) ∧ F.q.hd.lane = M.lane ∧ F.q.lo = M.seat) ∧
    (F.q.hd.till ≠ 0 ∧ F.q.hd.till.toNat ≤ M.till ∨ ∃ c ∈ F.q.cells, c.x1.toNat ≤ M.last) := by
  obtain ⟨B, a, _, p, _, _, e⟩ := pressK_iff.1 h
  have m := mem_of_find?_eq_some a
  have k := fun y q => all_eq_true.1 (Bool.and_eq_true_iff.1 u).2 y (e ▸ mem_append_right _ q)
  have v := Bool.and_eq_true_iff.1 (k _ (mem_append_right _ (.head _)))
  obtain ⟨_, ⟨_, _, s, _⟩, _⟩ := Safe.pressF_inv (on B m) p
  have n := all_eq_true.1 (Option.ite_none_right_eq_some.1 s).1 (.dNet, _) (mem_append_right _ (by simp only [FReq.cks, mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or, true_and]; exact .inl rfl))
  rw [on B m, Bool.false_or] at n
  refine ⟨B, a, (beq_iff_eq.1 n).trans (congrArg (_ + ·) (beq_iff_eq.1 v.1)), fun t f q => ?_, ⟨fun s q => ?_, beq_iff_eq.1 (Bool.and_eq_true_iff.1 v.2).2,
    Option.some.inj (beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (k _ (mem_append_right _ (.tail _ (.tail _ (.head _)))))).2).1)⟩, ?_⟩
  · have := k _ (mem_append_left _ (mem_map_of_mem (mem_append_left _ (Option.mem_toList.2 q))))
    simpa [t] using this
  · have := (Bool.and_eq_true_iff.1 v.2).1; rw [Option.mem_def.1 q] at this; simpa using this
  · refine (Bool.or_eq_true_iff.1 (k _ (mem_append_right _ (.tail _ (.head _))))).imp (fun z => ?_) fun z => ?_
    · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at z; exact ⟨fun g => z.1 (by rw [g]; rfl), z.2⟩
    · obtain ⟨y, a, b⟩ := any_eq_true.1 z
      obtain ⟨c, g, rfl⟩ := mem_map.1 (min?_mem (Option.mem_toList.1 a)); exact ⟨c, g, of_decide_eq_true b⟩
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.limits
