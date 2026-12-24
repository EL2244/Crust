import MoulinMajority.Sealed.OnBytes.Proof.Plan
import MoulinMajority.Sessions.Proof.Bound
/-! # Weighted counts of calls, with a condition on the result -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Classical Finset Function Common
variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- On each path the weights of the calls sum to at most n, and the result meets P. -/
def Pay (w : Q → ℕ) : Prog Q R α → ℕ → (α → Prop) → Prop
  | .ret a, _, P => P a
  | .draw p k, n, P => ∀ b ∈ p.support, Pay w (k b) n P
  | .ask x k, n, P => w x ≤ n ∧ ∀ r, Pay w (k r) (n - w x) P
variable {w : Q → ℕ} {w' : Q' → ℕ} {n m : ℕ} {P P' : α → Prop} {T : β → Prop}
theorem Pay.mono {p : Prog Q R α} (h : Pay w p n P) (l : n ≤ m) (u : ∀ a, P a → P' a) : Pay w p m P' := by
  induction p generalizing n m with
  | ret a => exact u a h
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem Pay.up {p : Prog Q R α} (h : Pay w p n P) (l : n ≤ m) : Pay w p m P := h.mono l fun _ => id
theorem Pay.ret {a : α} (h : P a) : Pay w (pure a : Prog Q R α) n P := h
theorem Pay.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Pay w p n P) (h' : ∀ a, P a → Pay w (f a) m T) : Pay w (p >>= f) (n + m) T := by
  show Pay w (p.bind f) _ _
  induction p generalizing n with
  | ret a => exact (h' a h).up (Nat.le_add_left ..)
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => (ih r (h.2 r)).up (by have := h.1; omega)⟩
theorem Pay.map {p : Prog Q R α} (f : α → β) (h : Pay w p n fun a => T (f a)) : Pay w (f <$> p) n T :=
  Pay.bind (m := 0) (f := fun a => pure (f a)) h fun _ => id
theorem Pay.ask (x : Q) (f : R x → α) (h : w x ≤ n) (u : ∀ r, P (f r)) : Pay w (.ask x fun y => .ret (f y)) n P := ⟨h, u⟩
theorem Pay.each {k : ℕ} {f : Fin k → Prog Q R α} (h : ∀ j, Pay w (f j) n fun _ => True) : Pay w (Common.each k f) (k * n) fun _ => True := by
  induction k with
  | zero => trivial
  | succ k ih => exact ((h 0).bind fun _ _ => (ih fun j => h j.succ).bind (m := 0) fun _ _ => .ret trivial).up (by simp [Nat.succ_mul, Nat.add_comm])
theorem Pay.mapM {f : γ → Prog Q R α} (l : List γ) (h : ∀ j ∈ l, Pay w (f j) n fun _ => True) :
    Pay w (l.mapM f) (l.length * n) fun y => y.length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    exact ((h a (.head _)).bind fun _ _ => (ih fun j m => h j (.tail _ m)).bind (m := 0) fun _ e => .ret (congrArg (· + 1) e)).up
      (by simp [Nat.succ_mul, Nat.add_comm])
theorem Pay.mapM' {f : γ → Prog Q R α} (l : List γ) {k} (hk : l.length ≤ k) (h : ∀ j ∈ l, Pay w (f j) n fun _ => True) :
    Pay w (l.mapM f) (k * n) fun y => y.length ≤ k := (Pay.mapM l h).mono (Nat.mul_le_mul_right _ hk) fun _ e => e ▸ hk
theorem Pay.via {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} (h : Pay w p n P) (u : ∀ x, Pay w' (r x) (w x) fun _ => True) :
    Pay w' (p.via r) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact (Pay.bind (p := r x) (u x) fun y _ => ih y (h.2 y)).up (Nat.add_sub_of_le h.1).le
theorem Pay.serve {p : Prog Q R α} {r : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : Pay w p n P) (u : ∀ x s, Pay w' (r x s) (w x) fun _ => True) (s) :
    Pay w' (p.serve r s) n fun y => P y.1 := by
  induction p generalizing n s with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb) s
  | ask x k ih => exact (Pay.bind (p := r x s) (u x s) fun y _ => ih y.1 (h.2 y.1) y.2).up (Nat.add_sub_of_le h.1).le
theorem Pay.free (p : Prog Q R α) : Pay (fun _ => 0) p 0 fun _ => True := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem Pay.ofCalls {c : Q → Bool} {p : Prog Q R α} {k} (h : Law.Calls c p n) (u : ∀ x, w x ≤ (c x).toNat * k) : Pay w p (n * k) fun _ => True := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨(u x).trans (Nat.mul_le_mul_right _ h.1), fun r => (ih r (h.2 r)).up (by have := u x; rw [Nat.sub_mul]; omega)⟩
theorem Pay.spends {c : Q → Bool} {p : Prog Q R α} {U : α → ℕ → Prop} (h : Pay (fun x => (c x).toNat) p n P) (l : n ≤ m)
    (u : ∀ a k, P a → m - n ≤ k → U a k) : Law.Spends c p m U := by
  induction p generalizing n m with
  | ret a => exact u a m h (Nat.sub_le ..)
  | draw q f ih => exact fun b hb => ih b (h b hb) l u
  | ask x f ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _) fun a k y z => u a k y (by have := h.1; dsimp only at *; omega)⟩
theorem Pay.calls {c : Q → Bool} {p : Prog Q R α} (h : Pay (fun x => (c x).toNat) p n P) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

/-- A first step, a host that keeps a condition and pays k for each message and j for each call, and a last step. -/
theorem Pay.play {I : Type} {o : Q → Bool} {first : Prog Q' R' (I × σ)} {host : (x : Q) → σ → Prog Q' R' (R x × σ)} {last : α → σ → Prog Q' R' β}
    {Inv : σ → Prop} {a k j z : ℕ} (h₁ : Pay w' first a fun y => Inv y.2) (h₂ : ∀ x s, Inv s → Pay w' (host x s) (if o x then j else k) fun y => Inv y.2)
    (h₃ : ∀ y s, Inv s → Pay w' (last y s) z fun _ => True) {A : I → Prog Q R α} {M q} (hM : Common.Sends o A M) (hq : j = 0 ∨ ∀ i, Law.Calls o (A i) q) :
    Pay w' (Hop.play first host last A) (a + (k * M + j * q + z)) fun _ => True := by
  refine h₁.bind fun y hy => Pay.bind (P := fun r => Inv r.2) ?_ fun r hr => h₃ _ _ hr
  replace hM := hM y.1; replace hq := hq.imp_right (· y.1)
  generalize A y.1 = p at hM hq; generalize y.2 = s at hy
  induction p generalizing M q s with
  | ret a => exact hy
  | draw d f ih => exact fun b hb => ih b (hM b hb) (hq.imp_right (· b hb)) s hy
  | ask x f ih =>
    refine (Pay.bind (p := host x s) (h₂ x s hy) fun r hr => ih r.1 (hM.2 r.1) (hq.imp_right (·.2 r.1)) r.2 hr).up ?_
    have := hM.1
    cases e : o x <;> simp only [e, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, if_true, if_false] at this ⊢
    · obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      simp [Nat.mul_succ]; omega
    · rcases hq with rfl | hq
      · simp
      · have := hq.1; simp only [e, Bool.toNat_true] at this
        obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        simp [Nat.mul_succ]; omega

/-! ## Values that calls name -/
/-- The set of named values after each path meets U. -/
def Lists (f : Q → Option β) : Prog Q R α → Finset β → (α → Finset β → Prop) → Prop
  | .ret a, S, U => U a S
  | .draw p k, S, U => ∀ b ∈ p.support, Lists f (k b) S U
  | .ask x k, S, U => ∀ r, Lists f (k r) ((f x).elim S (insert · S)) U
variable {f : Q → Option β} {S K : Finset β}
theorem Lists.few {p : Prog Q R α} (h : Lists f p S fun _ S => #S ≤ n) : Few f p S n := by
  induction p generalizing S with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r => ih r (h r)
theorem Lists.bind {p : Prog Q R α} {g : α → Prog Q R γ} {U : α → Finset β → Prop} {U' : γ → Finset β → Prop} (h : Lists f p S U)
    (h' : ∀ a S, U a S → Lists f (g a) S U') : Lists f (p >>= g) S U' := by
  show Lists f (p.bind g) _ _
  induction p generalizing S with
  | ret a => exact h' a S h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r => ih r (h r)
theorem Lists.mono {p : Prog Q R α} {U U' : α → Finset β → Prop} (h : Lists f p S U) (u : ∀ a S, U a S → U' a S) : Lists f p S U' := by
  induction p generalizing S with
  | ret a => exact u a S h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r => ih r (h r)
/-- The weight of a call that names a value outside K. -/
def outside (f : Q → Option β) (K : Finset β) (x : Q) : ℕ := if ∀ y ∈ f x, y ∈ K then 0 else 1
theorem Pay.named {p : Prog Q R α} (h : Pay (outside f K) p 0 P) (l : S ⊆ K) : Lists f p S fun a S => P a ∧ S ⊆ K := by
  induction p generalizing S with
  | ret a => exact ⟨h, l⟩
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih =>
    refine fun r => ih r ((h.2 r).up (Nat.sub_le ..)) ?_
    have : ∀ y ∈ f x, y ∈ K := by_contra fun u => by have := h.1; rw [outside, if_neg u] at this; omega
    cases e : f x with
    | none => exact l
    | some y => exact insert_subset (this y e) l
/-- Each message names at most one new value. -/
theorem Lists.play {I : Type} {o : Q' → Bool} {first : Prog Q R (I × σ)} {host : (x : Q') → σ → Prog Q R (R' x × σ)} {last : α → σ → Prog Q R γ}
    {Inv : σ → Finset β → Prop} (h₁ : Pay (outside f ∅) first 0 fun y => Inv y.2 ∅)
    (h₂ : ∀ x s K S, Inv s K → S ⊆ K → Lists f (host x s) S fun y S => ∃ K', Inv y.2 K' ∧ S ⊆ K' ∧ #K' ≤ #K + (!o x).toNat)
    (h₃ : ∀ y s K, Pay (outside f K) (last y s) 0 fun _ => True) {A : I → Prog Q' R' α} {M} (hM : Common.Sends o A M) :
    Few f (Hop.play first host last A) ∅ M := by
  refine Lists.few ((h₁.named (Subset.refl _)).bind fun y S ⟨hy, hS⟩ => Lists.bind (U := fun r S => ∃ K, S ⊆ K ∧ #K ≤ M) ?_
    fun r S ⟨K, l, c⟩ => ((h₃ _ _ K).named l).mono fun _ _ u => (card_le_card u.2).trans c)
  have (p : Prog Q' R' α) : ∀ m s K S, Law.Calls (!o ·) p m → Inv s K → S ⊆ K → Lists f (p.serve host s) S fun _ S => ∃ K', S ⊆ K' ∧ #K' ≤ #K + m := by
    induction p with
    | ret a => exact fun m s K S _ _ l => ⟨K, l, Nat.le_add_right ..⟩
    | draw d g ih => exact fun m s K S c i l b hb => ih b m s K S (c b hb) i l
    | ask x g ih =>
      exact fun m s K S c i l => Lists.bind (p := host x s) (h₂ x s K S i l) fun r S ⟨K', i', l', k⟩ =>
        (ih r.1 _ r.2 K' S (c.2 r.1) i' l').mono fun _ _ ⟨K'', u, v⟩ => ⟨K'', u, by have := c.1; dsimp only at *; omega⟩
  simpa using this _ M _ ∅ S (hM y.1) hy hS
end MoulinMajority.Sealed.OnBytes
