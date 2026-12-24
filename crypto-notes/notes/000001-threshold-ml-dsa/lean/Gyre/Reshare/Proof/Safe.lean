import Gyre.Engine.Proof.Safe
import Gyre.Reshare.Proof.Change
import Gyre.Engine.Proof.Run
/-! # A share is stored only by key generation, and only after its lock -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {S α : Type}

/-- A member stores only in key generation, after its lock. -/
theorem store_locked (Γ : Suite) (H E) (ω : Coins p) (s : State p) (sid j V) {v note k o rho t s1}
    (h : (node Γ H E ω s sid j V).1 = .show v note k) (hs : k o = .store rho t s1) :
    (∃ c, sid.1.kind = .keygen c) ∧ (node Γ H E ω s sid j V).2 = true := by
  unfold node at h ⊢
  split at h
  · rename_i D hd V
    generalize (sid.1.name.bind (s.stored j)).getD 0 = a at h ⊢
    generalize (tape sid.1.com D fun i => pointsOf ω sid hd i j) = τ at h ⊢
    generalize size sid D = n at h ⊢
    rcases hk : sid.1.kind with c | ⟨name, w, B⟩ | ⟨old, new⟩ <;> rw [hk] at h
    · refine ⟨⟨c, rfl⟩, ?_⟩
      have : (program Γ H E n a τ (.keygen c)).Safe (· = true) false := by
        unfold program; dsimp only; split
        · exact safe_keygen (S := Fq) _ _
        · trivial
      have := this.run V
      rw [h] at this
      exact (this o).1 ⟨_, _, _, hs⟩
    · have : (program Γ H E n a τ (.sign name w B)).Safe (fun _ => False) false := by
        unfold program; dsimp only; split
        · exact safe_sign (S := Fq) _ _ _ _ _ _ _ _
        · trivial
      have := this.run V
      rw [h] at this
      exact ((this o).1 ⟨_, _, _, hs⟩).elim
    · have : (program Γ H E n a τ (.reshare old new)).Safe (fun _ => False) false := by
        unfold program; dsimp only; split <;> trivial
      have := this.run V
      rw [h] at this
      exact ((this o).1 ⟨_, _, _, hs⟩).elim
  · cases h
/-- The places of a resharing's program. -/
theorem reshare_run {S : Type} (v : List S) (V : View p) :
    let c := (Plan.echo (.lock (.echo (.tell v .stop))) : Plan S).run V
    V = [] ∧ c.1.front.1 = 2 ∧ c.2 = false ∨ V = [.echoed] ∧ c.1.front.1 = 2 ∧ c.2 = true ∨
      V = [.echoed, .echoed] ∧ c = (.tell v .stop, true) ∨ c.1 = .stop := by
  rcases V with _ | ⟨a, V⟩
  · exact .inl ⟨rfl, rfl, rfl⟩
  cases a
  case echoed =>
    rcases V with _ | ⟨a, V⟩
    · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
    cases a
    case echoed =>
      rcases V with _ | ⟨a, V⟩
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · refine .inr (.inr (.inr ?_))
        cases a <;> simp [Plan.run_cons, Plan.after_eq, Plan.pre, Plan.settle, Plan.stop_run]
    all_goals refine .inr (.inr (.inr ?_)); simp [Plan.run_cons, Plan.after_eq, Plan.pre, Plan.settle, Plan.stop_run]
  all_goals refine .inr (.inr (.inr ?_)); simp [Plan.run_cons, Plan.after_eq, Plan.pre, Plan.settle, Plan.stop_run]
/-- A member of a resharing shows nothing, and it sends its shares only after the lock. -/
theorem reshare_node (Γ : Suite) (H E) (ω : Coins p) (s : State p) (sid : Sid p) (j V) {old new} (hk : sid.1.kind = .reshare old new) :
    (node Γ H E ω s sid j V).1.front.1 ≠ 3 ∧ ((node Γ H E ω s sid j V).1.front.1 = 4 → (node Γ H E ω s sid j V).2 = true) := by
  unfold node
  split
  · rename_i D hd V
    rw [hk]
    unfold program
    dsimp only
    split
    · rcases reshare_run (p := p) _ V with h | h | h | h
      · rw [h.2.1]; simp
      · rw [h.2.1]; simp
      · rw [h.2]; simp [Plan.front]
      · rw [h]; simp [Plan.front]
    · rw [Plan.stop_run]; simp [Plan.front]
  · simp [Plan.front]
end Gyre.Reshare
