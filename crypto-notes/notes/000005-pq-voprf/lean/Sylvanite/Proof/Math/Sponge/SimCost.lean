import Sylvanite.Proof.Math.Sponge.Hat
/-! The simulator's cost. -/
open ENNReal
namespace Sylvanite.Sponge
open Final PMF
variable {M R C α : Type} (S : Sponge M R C)

variable [DecidableEq M] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] [DecidableEq R]
  [DecidableEq C] {l : ℕ}

omit [DecidableEq M] in
/-- The simulator asks the oracle at most once per call. -/
theorem sim_qbound (q) (t : Tab R C) : (S.sim l q t).QBound 1 := by
  rcases q with x | y <;> simp only [sim] <;> split
  · exact .pure ..
  · exact (Comp.Cost.coin _ _).map _
  · refine Comp.Cost.bind (m := 0) ?_ fun _ => .sample _ _ _ fun _ => .pure ..
    rcases S.unpad _ with _ | m
    exacts [.coin _ _, .ask m]
  · exact .pure ..
  · exact (Comp.Cost.coin _ _).map _

omit [DecidableEq M] in
/-- Each call adds at most one pair and one node, whatever the oracle answers. -/
theorem sim_size {σ : Type} (h : M → σ → PMF (R × σ)) (q) (t : Tab R C) (s : σ) :
    ∀ o ∈ ((S.sim l q t).run h s).support,
      o.1.2.pairs.length ≤ t.pairs.length + 1 ∧ o.1.2.nodes.length ≤ t.nodes.length + 1 := by
  rcases q with x | y <;> simp only [sim] <;> split <;>
    simp only [Comp.pure_def, Comp.run_pure, Comp.run_map, Comp.run_bind, support_pure, support_map,
      support_bind, Set.mem_singleton_iff, Set.mem_image, Set.mem_iUnion]
  · rintro _ rfl; simp
  · rintro _ ⟨_, -, rfl⟩; simp
  · rintro _ ⟨_, -, _, -, rfl⟩; simp
  · rintro _ rfl; simp
  · rintro _ ⟨_, -, rfl⟩; simp

omit [DecidableEq M] in
/-- The message that it asks for has at most `l` blocks. -/
theorem sim_short (q) (t : Tab R C) : (S.sim l q t).Cost (fun m => S.long l (.inr m)) 0 := by
  rcases q with x | y <;> simp only [sim] <;> split
  · exact .pure ..
  · exact (Comp.Cost.coin _ _).map _
  · rename_i n _ hn
    refine Comp.Cost.bind (m := 0) (n := 0) ?_ fun _ => .sample _ _ _ fun _ => .pure ..
    rcases e : S.unpad _ with _ | m
    · exact .coin _ _
    · have := List.find?_some hn
      have := (of_decide_eq_true this).2
      exact (Comp.Cost.ask m).mono (by simp [long, (S.unpad_iff _ _).1 e]; omega)
  · exact .pure ..
  · exact (Comp.Cost.coin _ _).map _

omit [DecidableEq M] in
/-- A call keeps the paths in its table within `l` blocks. -/
theorem sim_depth {σ : Type} (h : M → σ → PMF (R × σ)) (q) (t : Tab R C) (s : σ)
    (ht : ∀ n ∈ t.nodes, n.path.length ≤ l) :
    ∀ o ∈ ((S.sim l q t).run h s).support, ∀ n ∈ o.1.2.nodes, n.path.length ≤ l := by
  rcases q with x | y <;> simp only [sim] <;> split <;>
    simp only [Comp.pure_def, Comp.run_pure, Comp.run_map, Comp.run_bind, support_pure, support_map,
      support_bind, Set.mem_singleton_iff, Set.mem_image, Set.mem_iUnion]
  · rintro _ rfl; exact ht
  · rintro _ ⟨_, -, rfl⟩; exact ht
  · rename_i n _ hn
    have := List.find?_some hn
    have := (of_decide_eq_true this).2
    rintro _ ⟨_, -, _, -, rfl⟩
    exact List.forall_mem_cons.2 ⟨by simp; omega, ht⟩
  · rintro _ rfl; exact ht
  · rintro _ ⟨_, -, rfl⟩; exact ht

end Sylvanite.Sponge
