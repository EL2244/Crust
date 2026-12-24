import Common.OracleGames.Statement.Base
/-! # Counts of calls through a host

A host that is pointwise with k calls and makes n0 calls of its own turns a program with n calls of an oracle into one
with k n + n0 calls below. This file has programs with uniform coins, and Common.OracleGames.Proof.CountLaw those that draw from laws. -/
noncomputable section
namespace Common
variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}

theorem bind_assoc (p : Coin.Prog Q R α) (f : α → Coin.Prog Q R β) (g : β → Coin.Prog Q R γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | coin _ k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem map_eq (f : α → β) (p : Coin.Prog Q R α) : f <$> p = p.bind fun a => .ret (f a) := rfl
theorem map_bind (f : α → β) (p : Coin.Prog Q R α) (g : β → Coin.Prog Q R γ) : (f <$> p).bind g = p.bind fun a => g (f a) :=
  bind_assoc p _ g
theorem calls_mono {p : Coin.Prog Q R α} {n m : ℕ} (h : Coin.Prog.Calls o p n) (l : n ≤ m) : Coin.Prog.Calls o p m := by
  induction p generalizing n m with
  | ret a => trivial
  | coin _ k ih => exact fun b => ih b (h b) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem Plain.mono {p : Coin.Prog Q R α} {n m : ℕ} (h : Plain o p n) (l : n ≤ m) : Plain o p m := by
  induction p generalizing n m with
  | ret a => trivial
  | coin _ k ih => exact h
  | ask x k ih => exact ⟨h.1, h.2.1.trans_le l, fun r => ih r (h.2.2 r) (Nat.sub_le_sub_right l _)⟩
theorem Pointwise.mono {k k' : ℕ} {h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)} (a : Pointwise o o' k h) (l : k ≤ k') :
    Pointwise o o' k' h := fun x s hx => let ⟨f, b, e⟩ := a x s hx; ⟨f, b.mono l, e⟩
theorem Spends.imp {p : Coin.Prog Q R α} {n : ℕ} {P P' : α → ℕ → Prop} (h : Spends o p n P) (i : ∀ a m, P a m → P' a m) :
    Spends o p n P' := by
  induction p generalizing n with
  | ret a => exact i _ _ h
  | coin _ k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- A larger count is left over whole. -/
theorem Spends.add {p : Coin.Prog Q R α} {n : ℕ} {P : α → ℕ → Prop} (h : Spends o p n P) (c : ℕ) :
    Spends o p (n + c) fun a m => ∃ j, P a j ∧ m = j + c := by
  induction p generalizing n with
  | ret a => exact ⟨n, h, rfl⟩
  | coin _ k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => by
      rw [Nat.sub_add_comm h.1]; exact ih r (h.2 r)⟩
theorem spends_bind {p : Coin.Prog Q R α} {f : α → Coin.Prog Q R β} {n : ℕ} {P : β → ℕ → Prop} :
    Spends o (p.bind f) n P ↔ Spends o p n fun a m => Spends o (f a) m P := by
  induction p generalizing n with
  | ret a => rfl
  | coin _ k ih => exact forall_congr' fun b => ih b
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun r => ih r
theorem spends_map {p : Coin.Prog Q R α} {f : α → β} {n : ℕ} {P : β → ℕ → Prop} :
    Spends o (f <$> p) n P ↔ Spends o p n fun a m => P (f a) m := spends_bind
theorem calls_bind {p : Coin.Prog Q R α} {f : α → Coin.Prog Q R β} {n : ℕ} :
    Coin.Prog.Calls o (p.bind f) n ↔ Spends o p n fun a m => Coin.Prog.Calls o (f a) m := by
  induction p generalizing n with
  | ret a => rfl
  | coin _ k ih => exact forall_congr' fun b => ih b
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun r => ih r
theorem calls_iff {p : Coin.Prog Q R α} {n : ℕ} : Coin.Prog.Calls o p n ↔ Spends o p n fun _ _ => True := by
  induction p generalizing n with
  | ret a => rfl
  | coin _ k ih => exact forall_congr' fun b => ih b
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun r => ih r
theorem calls_map {p : Coin.Prog Q R α} {f : α → β} {n : ℕ} : Coin.Prog.Calls o (f <$> p) n ↔ Coin.Prog.Calls o p n :=
  calls_bind.trans calls_iff.symm
/-- A count of p leaves at least the rest of a larger count. -/
theorem spends_of_calls {p : Coin.Prog Q R α} {k n : ℕ} {P : α → ℕ → Prop} (h : Coin.Prog.Calls o p k) (l : k ≤ n)
    (i : ∀ a m, n - k ≤ m → P a m) : Spends o p n P := by
  induction p generalizing k n with
  | ret a => exact i _ _ (Nat.sub_le ..)
  | coin _ k ih => exact fun b => ih b (h b) l i
  | ask x f ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _) fun a m hm =>
      i a m (by have := h.1; omega)⟩
theorem Plain.calls {p : Coin.Prog Q R α} {k : ℕ} (h : Plain o p k) : Coin.Prog.Calls o p k := by
  induction p generalizing k with
  | ret a => trivial
  | coin _ k ih => exact h.elim
  | ask x f ih => obtain ⟨a, b, c⟩ := h; refine ⟨?_, fun r => ?_⟩ <;> rw [a]; exacts [b, ih r (c r)]
theorem Own.mono {h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)} {p : Coin.Prog Q R α} {s : σ} {n m : ℕ}
    (a : Own o o' h p s n) (l : n ≤ m) : Own o o' h p s m := by
  induction p generalizing s n m with
  | ret _ => trivial
  | coin _ k ih => exact fun b => ih b (a b) l
  | ask x k ih =>
    unfold Own at a ⊢; split_ifs at a ⊢
    · exact fun r => ih r (a r) l
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le l
      exact (a.add c).imp fun r m ⟨j, b, e⟩ => ih r.1 b (by omega)
/-- A host that is pointwise with k calls, and makes n0 calls of its own, turns n calls into k n + n0 calls below. -/
theorem served_calls {h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)} {k : ℕ} (a : Pointwise o o' k h)
    {p : Coin.Prog Q R α} {s : σ} {n n0 : ℕ} (b : Own o o' h p s n0) (c : Coin.Prog.Calls o p n) :
    Coin.Prog.Calls o' (p.serve h s) (k * n + n0) := by
  induction p generalizing s n n0 with
  | ret _ => trivial
  | coin _ k ih => exact fun i => ih i (b i) (c i)
  | ask x f ih =>
    refine calls_bind.2 ?_
    unfold Own at b; obtain ⟨c1, c2⟩ := c; split_ifs at b with hx
    · obtain ⟨g, pl, e⟩ := a x s hx
      rw [hx] at c1 c2; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' c1
      rw [e, spends_map]
      exact spends_of_calls pl.calls (by simp [Nat.mul_add]; omega) fun y m hm =>
        calls_mono (ih y (b y) (c2 y)) (by simp [Nat.mul_add] at hm ⊢; omega)
    · rw [Bool.not_eq_true] at hx; rw [hx] at c2; rw [Nat.add_comm]
      exact (b.add _).imp fun r m ⟨j, d, e⟩ => by rw [e, Nat.add_comm]; exact ih r.1 d (c2 r.1)
/-- The claim on counts. -/
def Served : Prop := ∀ (Q Q' α σ : Type) (R : Q → Type) (R' : Q' → Type) (o : Q → Bool) (o' : Q' → Bool)
  (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)) (p : Coin.Prog Q R α) s (k n n0 : ℕ),
  Pointwise o o' k h → Own o o' h p s n0 → p.Calls o n → (p.serve h s).Calls o' (k * n + n0)
theorem served : Served := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c => served_calls a b c
end Common
