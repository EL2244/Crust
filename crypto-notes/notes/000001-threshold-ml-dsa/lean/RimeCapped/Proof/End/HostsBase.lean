import Common.Tools.Calls
/-! # Counts of calls along supports -/
noncomputable section
namespace RimeCapped.Count
open Classical Function Common
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}

theorem spends_mono {p : Prog Q R α} {n n' : ℕ} {P P' : α → ℕ → Prop} (h : Law.Spends o p n P) (l : n ≤ n')
    (i : ∀ a m m', m ≤ m' → P a m → P' a m') : Law.Spends o p n' P' := by
  induction p generalizing n n' with
  | ret a => exact i a n n' l h
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem spends_bind {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} {P : β → ℕ → Prop}
    (h : Law.Spends o p n fun a m => Law.Spends o (f a) m P) : Law.Spends o (p >>= f) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spends_map {p : Prog Q R α} {f : α → β} {n : ℕ} {P : β → ℕ → Prop} (h : Law.Spends o p n fun a m => P (f a) m) :
    Law.Spends o (f <$> p) n P := spends_bind (f := fun a => pure (f a)) h
theorem spends_sample {p : PMF α} {n : ℕ} {P : α → ℕ → Prop} (h : ∀ a ∈ p.support, P a n) :
    Law.Spends o (sample p : Prog Q R α) n P := h
theorem calls_of_spends {p : Prog Q R α} {n : ℕ} {P : α → ℕ → Prop} (h : Law.Spends o p n P) : Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spends_of_calls {p : Prog Q R α} {k m : ℕ} (h : Law.Calls o p k) : Law.Spends o p (k + m) fun _ left => m ≤ left := by
  induction p generalizing k with
  | ret a => exact Nat.le_add_left _ _
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    have := h.1
    exact ⟨by omega, fun r => spends_mono (ih r (h.2 r)) (by omega) fun _ _ _ l h => h.trans l⟩
theorem calls_mono {p : Prog Q R α} {n n' : ℕ} (h : Law.Calls o p n) (l : n ≤ n') : Law.Calls o p n' :=
  calls_of_spends (spends_mono (spends_of_calls (m := 0) h) l fun _ _ _ _ _ => trivial : Law.Spends o p n' fun _ _ => True)
/-- After a part that leaves m calls, a part with at most m calls may follow. -/
theorem calls_after {p : Prog Q R α} {f : α → Prog Q R β} {n m : ℕ} (h : Law.Spends o p n fun _ left => m ≤ left)
    (hf : ∀ a, Law.Calls o (f a) m) : Law.Calls o (p >>= f) n :=
  calls_of_spends (P := fun _ _ => True) (spends_bind (spends_mono h le_rfl fun a _ _ l l' =>
    spends_mono (spends_of_calls (m := 0) (hf a)) (l'.trans l) fun _ _ _ _ _ => trivial))
theorem calls_bind {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hp : Law.Calls o p a) (hf : ∀ x, Law.Calls o (f x) b) :
    Law.Calls o (p >>= f) (a + b) := calls_after (spends_of_calls hp) hf
theorem calls_map {p : Prog Q R α} {f : α → β} {a : ℕ} (hp : Law.Calls o p a) : Law.Calls o (f <$> p) a :=
  calls_bind (f := fun x => pure (f x)) (b := 0) hp fun _ => trivial
/-- A host that makes k calls for a marked call and k' calls for another. -/
theorem calls_serve_two {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k k' m m' : ℕ}
    (hh : ∀ x s, Law.Calls o' (h x s) (if o x then k else k')) {p : Prog Q R α} (hp : Law.Calls o p m)
    (hp' : Law.Calls (!o ·) p m') (s : σ) : Law.Calls o' (p.serve h s) (k * m + k' * m') := by
  induction p generalizing m m' s with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (hp b hb) (hp' b hb) s
  | ask x f ih =>
    refine calls_mono (calls_bind (hh x s) fun r => ih r.1 (hp.2 r.1) (hp'.2 r.1) r.2) ?_
    have h1 := hp.1; have h2 := hp'.1
    cases hx : o x <;> simp only [hx, Bool.toNat_false, Bool.toNat_true, Bool.not_true, Bool.not_false, Nat.sub_zero,
      Bool.false_eq_true, if_true, if_false] at h1 h2 ⊢
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le h2
      simp only [Nat.add_sub_cancel_left, mul_add, mul_one]; omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h1
      simp only [Nat.add_sub_cancel_left, mul_add, mul_one]; omega
end RimeCapped.Count
