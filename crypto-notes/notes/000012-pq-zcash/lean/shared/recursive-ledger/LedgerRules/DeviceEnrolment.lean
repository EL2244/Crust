import LedgerRules.DeviceEndTheorem
/-! Cards that the device hands out are enrolments (the list I of dev_words). -/
namespace LedgerRules.ChainCircuits.DevicePress
open List LedgerRules.ChainCircuits.SingleDevice TransparentLane Safe
variable {nt : Prim} {c : Cf W4 Bytes} {KL occ} {seed : Nat} {o : Ops W4} {A T' : Table W4}
theorem enr_of {br a s y} (h : SingleDevice.device nt o T' KL c occ seed br a = some (s, .card y)) (p : T'.rows <+: A.rows) (sm : Small y.1) :
    ∃ e : Enr W4, e.Ok o A KL ∧ (e.T, e.sd, e.c, e.en) = (T', acctSeed nt seed, y.1, y.2) ∧ (∀ i, a = .one i → e.a = .inl i) ∧ ∀ R z, a = .join R z → e.a = .inr R := by
  obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.1 h
  cases a <;> simp only [Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false,
    Option.ite_none_right_eq_some, Ans.card.injEq] at h
  all_goals obtain ⟨_, u, _, rfl⟩ := h; exact ⟨⟨T', _, _, br, _, _, _, _⟩, ⟨p, u, sm⟩, rfl, by intro _ e; cases e <;> rfl, by intro _ _ e; cases e <;> rfl⟩
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.enr_of
