import Common.LowBits.Statement
/-! # The count of requests to the signer, and a solver -/
noncomputable section
namespace Common.LowBits
open Classical
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool}

theorem calls_mono {p : Prog Q R α} {m n : ℕ} (h : p.Calls o m) (e : m ≤ n) : p.Calls o n := by
  induction p generalizing m n with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b) e
  | ask x k ih => exact ⟨h.1.trans e, fun r => ih r (h.2 r) (Nat.sub_le_sub_right e _)⟩
theorem calls_bind {p : Prog Q R α} {f : α → Prog Q R β} {m n : ℕ} (h : p.Calls o m) (h' : ∀ a, (f a).Calls o n) :
    (p >>= f).Calls o (m + n) := by
  induction p generalizing m with
  | ret a => exact calls_mono (h' a) (Nat.le_add_left ..)
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => calls_mono (ih r (h.2 r)) (by have := h.1; omega)⟩
theorem calls_each {N : ℕ} {p : Prog Q R α} (h : p.Calls o 1) : (each N fun _ => p).Calls o N := by
  induction N with
  | zero => trivial
  | succ N ih => exact calls_mono (calls_bind h fun _ => calls_bind (n := 0) ih fun _ => trivial) (by omega)
theorem calls_up (p : Prog Q R α) :
    (p.via fun y => call (R := Two R R') (Sum.inl y)).Calls Sum.isRight 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩

theorem calls_probe (W : World) (pre : Bytes) (k : (Rho × Mat) × Vec 6 Fq) : (probe W pre k).Calls Sum.isRight 1 := by
  unfold probe
  refine calls_bind (m := 0) (n := 1) (by exact fun _ => trivial) fun m =>
    calls_bind (m := 1) (n := 0) (by exact ⟨le_rfl, fun _ => trivial⟩) fun answer => ?_
  cases answer with
  | none => trivial
  | some s => exact calls_bind (m := 0) (n := 0) (calls_up (W.hash s.ct)) fun _ => trivial
theorem asks : Asks := fun W pre _ N _ _ h k =>
  calls_mono (calls_bind (calls_each (N := N) (calls_probe W pre k)) fun _ => h _) (by omega)

/-! ## The probes keep the prefix -/
theorem law_mono {p : Prog Q R α} {m n : ℕ} (h : Law.Calls o p m) (e : m ≤ n) : Law.Calls o p n := by
  induction p generalizing m n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) e
  | ask x k ih => exact ⟨h.1.trans e, fun r => ih r (h.2 r) (Nat.sub_le_sub_right e _)⟩
theorem law_bind {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : Law.Calls o p 0) (h' : ∀ a, Law.Calls o (f a) n) :
    Law.Calls o (p >>= f) n := by
  induction p with
  | ret a => exact h' a
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1.trans (Nat.zero_le _), fun r => by
      rw [Nat.le_zero.1 h.1, Nat.sub_zero]
      exact ih r (by simpa using h.2 r)⟩
theorem law_each {N : ℕ} {p : Prog Q R α} (h : Law.Calls o p 0) : Law.Calls o (each N fun _ => p) 0 := by
  induction N with
  | zero => trivial
  | succ N ih => exact law_bind h fun _ => law_bind ih fun _ => trivial
theorem law_up (o : Q' → Bool) (p : Prog Q R α) :
    Law.Calls (Sum.elim (fun _ => false) o) (p.via fun y => call (R := Two R R') (Sum.inl y)) 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem keeps : Keeps := fun W pre _ N _ _ h k => by
  refine law_bind (law_each fun m hm => ⟨?_, fun answer => ?_⟩) fun _ => h _
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hm
    simp
  · rw [Nat.zero_sub]
    cases answer with
    | none => trivial
    | some s =>
      show Law.Calls _ (_ >>= fun o => pure (some (Row.of k.1.2 k.2 s (sampleInBall o)))) 0
      exact law_bind (p := (W.hash s.ct).via _) (law_up _ (W.hash s.ct)) fun _ => trivial

/-- A solver exists: choose an integer solution when there is one. -/
def someSolver : Solver where
  solve rows := if h : ∃ x : Vec 6 ℤ, Fits rows fun k => (x k : ℝ) then h.choose else 0
  finds rows x _ only := by
    have h : ∃ x : Vec 6 ℤ, Fits rows fun k => (x k : ℝ) := ⟨x, (only _).2 rfl⟩
    rw [dif_pos h]
    exact funext fun k => Int.cast_injective (congrFun ((only _).1 h.choose_spec) k)
end Common.LowBits
