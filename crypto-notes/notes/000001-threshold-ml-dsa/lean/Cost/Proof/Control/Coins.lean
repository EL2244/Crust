import Cost.Statement.Coins
noncomputable section
namespace Cost.Controls
open Classical Common Val
theorem coins : Coins := fun O j u => ⟨rfl, by
  cases j with
  | zero =>
    refine ⟨u.snd.nat, .inl rfl, rfl, ?_⟩
    show u.snd.nat.size ≤ u.snd.size
    cases u.snd <;> simp [Val.nat, Val.size]
  | succ j =>
    have cast (m n : ℕ) [Nonempty (Fin m)] (e : n + 1 = m) :
        (unif (Fin m)).map (fun x => num x.val) = (unif (Fin (n + 1))).map fun x => num x.val := by subst e; rfl
    have e : 2 ^ u.snd.nat - 1 + 1 = 2 ^ u.snd.nat := Nat.sub_add_cancel Nat.one_le_two_pow
    exact ⟨_, .inr e, cast _ _ e, Nat.size_le.2 (e ▸ Nat.lt_succ_self _)⟩⟩
theorem operands : Operands := fun x y => ⟨fun o a b => by
    cases o <;> simp only [Op.run, Val.nat, Val.size, ne_eq, not_true] at a b ⊢ <;> nlinarith [Nat.zero_le (x.size * y.size)],
  fun o h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp only [Op.run, Val.nat] <;> nlinarith⟩
end Cost.Controls
