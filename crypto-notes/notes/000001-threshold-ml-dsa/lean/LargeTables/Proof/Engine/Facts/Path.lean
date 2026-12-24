import LargeTables.Proof.Engine.Peeks

/-! Paths of a program that peeks: a result and a log that some draws and answers reach. -/
noncomputable section
namespace LargeTables.Peeks
open Common Classical
variable {Q : Type} {R : Q → Type} {α β σ : Type}

/-- Some path from the log τ ends with the result a and the log τ'. -/
def Path (D : Prog Q R α) (τ : Log R) (a : α) (τ' : Log R) : Prop := ¬ Ends (fun r' τ'' => ¬ (r' = a ∧ τ'' = τ')) D τ
theorem path_ret {a b : α} {τ τ' : Log R} : Path (.ret a) τ b τ' ↔ a = b ∧ τ = τ' := by simp [Path, Ends]
theorem path_pure {a b : α} {τ τ' : Log R} : Path (pure a : Prog Q R α) τ b τ' ↔ a = b ∧ τ = τ' := path_ret
theorem path_draw {γ : Type} {p : PMF γ} {k : γ → Prog Q R α} {b τ τ'} : Path (.draw p k) τ b τ' ↔ ∃ c ∈ p.support, Path (k c) τ b τ' := by
  simp only [Path, Ends, not_forall, exists_prop]
theorem path_ask {q : Q} {k : R q → Prog Q R α} {b τ τ'} : Path (.ask q k) τ b τ' ↔ ∃ r, Path (k r) (τ ++ [⟨q, r⟩]) b τ' := by
  simp only [Path, Ends, not_forall]
theorem path_bind {D : Prog Q R α} {f : α → Prog Q R β} {b τ τ'} : Path (D >>= f) τ b τ' ↔ ∃ a τ₁, Path D τ a τ₁ ∧ Path (f a) τ₁ b τ' := by
  change Path (D.bind f) τ b τ' ↔ _
  induction D generalizing τ with
  | ret a => simp [Prog.bind, path_ret]
  | draw p k ih =>
    simp only [Prog.bind, path_draw, ih]
    exact ⟨fun ⟨c, h, a, t, x, y⟩ => ⟨a, t, ⟨c, h, x⟩, y⟩, fun ⟨a, t, ⟨c, h, x⟩, y⟩ => ⟨c, h, a, t, x, y⟩⟩
  | ask q k ih =>
    simp only [Prog.bind, path_ask, ih]
    exact ⟨fun ⟨c, a, t, x, y⟩ => ⟨a, t, ⟨c, x⟩, y⟩, fun ⟨a, t, ⟨c, x⟩, y⟩ => ⟨c, a, t, x, y⟩⟩
theorem path_map {D : Prog Q R α} {f : α → β} {b τ τ'} : Path (f <$> D) τ b τ' ↔ ∃ a, Path D τ a τ' ∧ f a = b := by
  change Path (D >>= fun a => pure (f a)) τ b τ' ↔ _
  simp only [path_bind, path_pure]
  exact ⟨fun ⟨a, _, x, y, z⟩ => ⟨a, z ▸ x, y⟩, fun ⟨a, x, y⟩ => ⟨a, _, x, y, rfl⟩⟩
theorem path_sample {p : PMF α} {b} {τ τ' : Log R} : Path (sample p : Prog Q R α) τ b τ' ↔ b ∈ p.support ∧ τ = τ' := by
  simp only [sample, path_draw, path_ret]
  exact ⟨fun ⟨_, h, x, y⟩ => ⟨x ▸ h, y⟩, fun ⟨h, y⟩ => ⟨_, h, rfl, y⟩⟩
theorem path_call {q : Q} {b : R q} {τ τ' : Log R} : Path (call q : Prog Q R (R q)) τ b τ' ↔ τ' = τ ++ [⟨q, b⟩] := by
  simp only [call, path_ask, path_ret]
  exact ⟨fun ⟨_, x, y⟩ => x ▸ y.symm, fun h => ⟨_, rfl, h.symm⟩⟩
theorem ends_iff {I : α → Log R → Prop} {D : Prog Q R α} {τ} : Ends I D τ ↔ ∀ a τ', Path D τ a τ' → I a τ' := by
  induction D generalizing τ with
  | ret a => simp [Ends, path_ret]
  | draw p k ih =>
    simp only [Ends, ih, path_draw]
    exact ⟨fun h a t ⟨c, x, y⟩ => h c x a t y, fun h c x a t y => h a t ⟨c, x, y⟩⟩
  | ask q k ih =>
    simp only [Ends, ih, path_ask]
    exact ⟨fun h a t ⟨c, y⟩ => h c a t y, fun h c a t y => h a t ⟨c, y⟩⟩
/-- A path only adds to the log. -/
theorem Path.prefix {D : Prog Q R α} {τ a τ'} (h : Path D τ a τ') : τ <+: τ' := by
  induction D generalizing τ with
  | ret b => exact (path_ret.1 h).2 ▸ List.prefix_rfl
  | draw p k ih => obtain ⟨c, -, h⟩ := path_draw.1 h; exact ih c h
  | ask q k ih => obtain ⟨c, h⟩ := path_ask.1 h; exact (List.prefix_append _ _).trans (ih c h)
section Serve
variable {Q' : Type} {R' : Q' → Type} {h : (x : Q') → σ → Prog Q R (R' x × σ)}
theorem path_serve_ret {a : α} {s b τ τ'} : Path ((Prog.ret a : Prog Q' R' α).serve h s) τ b τ' ↔ (a, s) = b ∧ τ = τ' := path_ret
theorem path_serve_draw {γ : Type} {p : PMF γ} {k : γ → Prog Q' R' α} {s b τ τ'} :
    Path ((Prog.draw p k).serve h s) τ b τ' ↔ ∃ c ∈ p.support, Path ((k c).serve h s) τ b τ' := path_draw
theorem path_serve_ask {x : Q'} {k : R' x → Prog Q' R' α} {s b τ τ'} :
    Path ((Prog.ask x k).serve h s) τ b τ' ↔ ∃ r τ₁, Path (h x s) τ r τ₁ ∧ Path ((k r.1).serve h r.2) τ₁ b τ' := path_bind
end Serve

end LargeTables.Peeks
