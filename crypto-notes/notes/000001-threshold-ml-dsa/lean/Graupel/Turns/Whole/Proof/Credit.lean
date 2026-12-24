import Common.Hops.Proof.Basic
/-! # Counts of calls against a credit

A marked call spends one unit of credit, and a marked reply earns one. So a caller can be held to one call for each request
that was granted, and the layer that caps the requests then caps the calls. -/
noncomputable section
namespace Graupel.Proof.Sign.Tokens
open Classical Function Common Common.Hop
variable {I Q α β I' Q' α' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- On each path from the credit n, each call that o marks finds a unit to spend, each reply that g marks earns a unit, and
the result meets P with the credit that is left. -/
def Pays (o : Q → Bool) (g : (x : Q) → R x → Bool) : Prog Q R α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, n, P => P a n
  | .draw p k, n, P => ∀ b ∈ p.support, Pays o g (k b) n P
  | .ask x k, n, P => (o x).toNat ≤ n ∧ ∀ r, Pays o g (k r) (n - (o x).toNat + (g x r).toNat) P
/-- Marks on the replies from below alone. -/
def fromBelow (g : (x : Q) → R x → Bool) : (x : Q ⊕ Z) → Two R V x → Bool | .inl x, r => g x r | .inr _, _ => false
variable {o : Q → Bool} {g : (x : Q) → R x → Bool} {p : Prog Q R α} {n : ℕ} {P P' : α → ℕ → Prop}
theorem Pays.imp (h : Pays o g p n P) (i : ∀ a m, P a m → P' a m) : Pays o g p n P' := by
  induction p generalizing n with
  | ret a => exact i _ _ h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Pays.add (h : Pays o g p n P) (c : ℕ) : Pays o g p (n + c) fun a m => ∃ j, P a j ∧ m = j + c := by
  induction p generalizing n with
  | ret a => exact ⟨n, h, rfl⟩
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => by
      rw [Nat.sub_add_comm h.1, Nat.add_right_comm]; exact ih r (h.2 r)⟩
theorem Pays.bind {f : α → Prog Q R β} {P : β → ℕ → Prop} (h : Pays o g p n fun a m => Pays o g (f a) m P) :
    Pays o g (p >>= f) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- A plain count of calls leaves at least the rest of the credit. -/
theorem pays_of {k : ℕ} {L : α → Prop} (h : Law.Calls o p k) (l : Leaves L p) (le : k ≤ n)
    (i : ∀ a m, L a → n - k ≤ m → P a m) : Pays o g p n P := by
  induction p generalizing k n with
  | ret a => exact i _ _ l (Nat.sub_le ..)
  | draw q f ih => exact fun b hb => ih b (h b hb) (l b) le i
  | ask x f ih =>
    have := h.1
    exact ⟨this.trans le, fun r => ih r (h.2 r) (l r) (by omega) fun a m u v => i a m u (by omega)⟩
/-- If no reply earns anything, the credit bounds the calls. -/
theorem Pays.calls (h : Pays o (fun _ _ => false) p n P) : Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Pays.aside (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α}
    (h : Pays (onBelow o) (fromBelow g) p n P) (T) : Pays o g (p.serve (keeps ν) T) n fun r m => P r.1 m := by
  induction p generalizing n T with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb) T
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨h.1, fun r => ih r (h.2 r) T⟩
    · refine Pays.bind ?_
      rw [keeps]
      cases T z
      swap
      exacts [ih _ (h.2 _) T, fun v _ => ih v (h.2 v) _]
/-- Credit passes through a layer. The layer owes φ s further calls in the state s, and it starts with the credit c. -/
theorem pays_run (L : Layer I R α I' R' α') {o' : Q' → Bool} {g' : (y : Q') → R' y → Bool} (φ : L.σ → ℕ) {c : ℕ}
    (first : ∀ i, Pays (onBelow o') (fromBelow g') (L.first i) c fun y m => φ y.2 ≤ m)
    (step : ∀ x s, Pays (onBelow o') (fromBelow g') (L.host x s) ((o x).toNat + φ s) fun r m => (g x r.1).toNat + φ r.2 ≤ m)
    (last : ∀ a s, Law.Calls (onBelow o') (L.last a s) 0) {B : I → Prog Q R α}
    (h : ∀ i, Pays o g (B i) 0 fun _ _ => True) (i) : Pays o' g' (L.run B i) c fun _ _ => True := by
  have all (p : Prog Q R α) : ∀ s k m, Pays o g p k (fun _ _ => True) → k + φ s ≤ m →
      Pays (onBelow o') (fromBelow g') (p.serve L.host s) m fun _ _ => True := by
    induction p with
    | ret a => exact fun _ _ _ _ _ => trivial
    | draw q f ih => exact fun s k m u l b hb => ih b s k m (u b hb) l
    | ask x f ih =>
      intro s k m u l
      have := u.1
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show (o x).toNat + φ s ≤ m by omega)
      exact Pays.bind (((step x s).add d).imp fun r j ⟨_, v, e⟩ => ih r.1 r.2 _ j (u.2 r.1) (by omega))
  exact Pays.bind (Pays.aside L.ν (P := fun _ _ => True) (Pays.bind ((first i).imp fun y m l => Pays.bind
    ((all _ _ _ _ (h y.1) (by omega)).imp fun r j _ =>
      pays_of (last ..) (leaves_true _) (Nat.zero_le _) fun _ _ _ _ => trivial))) _)
end Graupel.Proof.Sign.Tokens
