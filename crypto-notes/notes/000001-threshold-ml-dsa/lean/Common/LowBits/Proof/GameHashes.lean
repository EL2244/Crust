import Common.LowBits.Proof.GameAsks
/-! # The count of calls to the oracles -/
namespace Common.LowBits
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type}

theorem calls_left {p : Prog Q R α} {n : ℕ} (h : p.Calls (fun _ => true) n) :
    (p.via fun y => call (R := Two R R') (Sum.inl y)).Calls Sum.isLeft n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem hashes : Hashes := fun W pre _ N _ _ one h k => by
  refine calls_mono (calls_bind (calls_each (N := N) ?_) fun _ => h _) (by omega)
  unfold probe
  refine calls_bind (m := 0) (n := 1) (by exact fun _ => trivial) fun m =>
    calls_bind (m := 0) (n := 1) (by exact ⟨le_rfl, fun _ => trivial⟩) fun answer => ?_
  cases answer with
  | none => trivial
  | some s => exact calls_bind (m := 1) (n := 0) (calls_left (one s.ct)) fun _ => trivial
end Common.LowBits
