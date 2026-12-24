import Sylvanite.Proof.Math.Oracle.Split
/-! Costs that depend on the answers. -/
namespace Sylvanite.Comp
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β σ : Type} {w : ∀ q, R q → ℕ}
  {w' : ∀ q, R' q → ℕ}

/-- On every path, `t` plus the weights of the queries with their answers is at most `b` of the
result. -/
def Owed (w : ∀ q, R q → ℕ) : Comp Q R α → ℕ → (α → ℕ) → Prop
  | pure a, t, b => t ≤ b a
  | query q k, t, b => ∀ r, Owed w (k r) (t + w q r) b
  | sample _ k, t, b => ∀ x, Owed w (k x) t b

theorem Owed.mono {c : Comp Q R α} {t t' b b'} (h : Owed w c t b) (ht : t' ≤ t)
    (hb : ∀ a, b a ≤ b' a) : Owed w c t' b' := by
  induction c generalizing t t' with
  | pure a => exact ht.trans (le_trans h (hb a))
  | query q k ih => exact fun r => ih r (h r) (by omega)
  | sample p k ih => exact fun x => ih x (h x) ht

theorem Owed.bind {c : Comp Q R α} {f : α → Comp Q R β} {t b b'} (h : Owed w c t b)
    (hf : ∀ a, Owed w (f a) (b a) b') : Owed w (c >>= f) t b' := by
  induction c generalizing t with
  | pure a => exact (hf a).mono h fun _ => le_rfl
  | query q k ih => exact fun r => ih r (h r)
  | sample p k ih => exact fun x => ih x (h x)

theorem Owed.map {c : Comp Q R α} {f : α → β} {t b} (h : Owed w c t fun a => b (f a)) :
    Owed w (f <$> c) t b := h.bind (f := fun a => pure (f a)) fun _ => le_rfl

theorem Owed.sim {h : ∀ q, σ → Comp Q' R' (R q × σ)}
    (hh : ∀ q s t, Owed w' (h q s) t fun o => t + w q o.1) {c : Comp Q R α} {t b}
    (hc : Owed w c t b) (s) : Owed w' (c.sim h s) t fun o => b o.1 := by
  induction c generalizing t s with
  | pure a => exact hc
  | query q k ih => exact (hh q s t).bind fun o => ih _ (hc _) _
  | sample p k ih => exact fun x => ih x (hc x) s

theorem Owed.subst {h : ∀ q, Comp Q' R' (R q)} (hh : ∀ q t, Owed w' (h q) t fun r => t + w q r)
    {c : Comp Q R α} {t b} (hc : Owed w c t b) : Owed w' (c.subst h) t b := by
  induction c generalizing t with
  | pure a => exact hc
  | query q k ih => exact (hh q t).bind fun r => ih _ (hc _)
  | sample p k ih => exact fun x => ih x (hc x)

theorem Cost.owed {v : Q → ℕ} {c : Comp Q R α} {n} (h : c.Cost v n) (hv : ∀ q r, w q r ≤ v q) (t) :
    Owed w c t fun _ => t + n := by
  induction h generalizing t with
  | pure a n => exact Nat.le_add_right ..
  | query q k n _ ih =>
    exact fun r => (ih r _).mono le_rfl fun _ => by have := hv q r; omega
  | sample p k n _ ih => exact fun x => ih x t

theorem Owed.le (hR : ∀ q, Nonempty (R q)) {c : Comp Q R α} {t n} (h : Owed w c t fun _ => n) :
    t ≤ n := by
  induction c generalizing t with
  | pure a => exact h
  | query q k ih => exact le_of_add_le_left (ih _ (h (hR q).some))
  | sample p k ih => exact ih _ (h p.support_nonempty.some)

/-- At most `n` on every path. -/
def Owes (w : ∀ q, R q → ℕ) (c : Comp Q R α) (n : ℕ) : Prop := ∀ t, Owed w c t fun _ => t + n

variable {c : Comp Q R α} {n m : ℕ}

theorem Cost.owes {v : Q → ℕ} (h : c.Cost v n) (hv : ∀ q r, w q r ≤ v q) : Owes w c n := h.owed hv
theorem Owes.pure (a : α) : Owes w (Pure.pure a : Comp Q R α) n := fun _ => Nat.le_add_right ..
theorem Owes.mono (h : Owes w c n) (e : n ≤ m) : Owes w c m := fun t =>
  (h t).mono le_rfl fun _ => by omega
theorem Owes.bind {f : α → Comp Q R β} (h : Owes w c n) (hf : ∀ a, Owes w (f a) m) :
    Owes w (c >>= f) (n + m) := fun t => (h t).bind fun a => (hf a _).mono le_rfl fun _ => by omega
theorem Owes.map (h : Owes w c n) (f : α → β) : Owes w (f <$> c) n := fun t => Owed.map (h t)
theorem Owes.sim {h : ∀ q, σ → Comp Q' R' (R q × σ)}
    (hh : ∀ q s t, Owed w' (h q s) t fun o => t + w q o.1) (hc : Owes w c n) (s) :
    Owes w' (c.sim h s) n := fun t => (hc t).sim hh s
theorem Owes.subst {h : ∀ q, Comp Q' R' (R q)} (hh : ∀ q t, Owed w' (h q) t fun r => t + w q r)
    (hc : Owes w c n) : Owes w' (c.subst h) n := fun t => (hc t).subst hh
theorem Owes.cost (hR : ∀ q, Nonempty (R q)) {v : Q → ℕ} (h : Owes (fun q _ => v q) c n) :
    c.Cost v n := by
  have : ∀ t b, Owed (fun q _ => v q) c t (fun _ => b) → c.Cost v (b - t) := by
    clear h
    induction c with
    | pure a => exact fun _ _ _ => .pure ..
    | query q k ih =>
      exact fun t b h => .query' (fun r => ih r _ _ (h r)) (by have : t + v q ≤ b := (h (hR q).some).le hR; omega)
    | sample p k ih => exact fun t b h => .sample _ _ _ fun x => ih x _ _ (h x)
  simpa using this 0 _ (h 0)

theorem Owes.smul (a : ℕ) (h : Owes w c n) : Owes (fun q r => a * w q r) c (a * n) := by
  have : ∀ t s b, Owed w c t (fun _ => b) → Owed (fun q r => a * w q r) c (s + a * t)
      fun _ => s + a * b := by
    clear h
    induction c with
    | pure x => exact fun t s b h => Nat.add_le_add_left (Nat.mul_le_mul_left a h) s
    | query q k ih =>
      exact fun t s b h r => (ih r _ s b (h r)).mono (by rw [Nat.mul_add, Nat.add_assoc])
        fun _ => le_rfl
    | sample p k ih => exact fun t s b h x => ih x t s b (h x)
  exact fun t => by simpa using this 0 t _ (h 0)

theorem Owes.add_cost {v : Q → ℕ} (h : Owes w c n) (h' : c.Cost v m) :
    Owes (fun q r => w q r + v q) c (n + m) := by
  have : ∀ t s b, Owed w c t (fun _ => b) → Owed (fun q r => w q r + v q) c (t + s) fun _ => b + s + m := by
    clear h
    induction h' with
    | pure a n => exact fun t s b h => by change t ≤ b at h; change t + s ≤ b + s + n; omega
    | query q k n _ ih =>
      exact fun t s b h r => (ih r _ (s + v q) b (h r)).mono (by dsimp only; omega)
        fun _ => by omega
    | sample p k n _ ih => exact fun t s b h x => ih x t s b (h x)
  exact fun t => (this t 0 _ (h t)).mono le_rfl fun _ => by omega

end Sylvanite.Comp
