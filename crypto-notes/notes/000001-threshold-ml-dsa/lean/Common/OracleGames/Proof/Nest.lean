import Common.OracleGames.Proof.Count
/-! # One host under another

The host nest h h' serves the answers of h by h'. Its calls below for a call of the oracle multiply, and its own calls
are those of h, served by h', with those of h'. Own gives a call of the oracle any answer, while a pointwise host may
give only some. So the count of h' must cover each answer, which OwnBelow says. It follows if h' meets its count on all
programs, or on the served program if h can give each answer. -/
noncomputable section
namespace Common
variable {Q Q' Q'' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {o : Q → Bool} {o' : Q' → Bool} {o'' : Q'' → Bool}

/-! ## Definitions and claims -/
def nest (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)) (h' : (y : Q') → τ → Coin.Prog Q'' R'' (R' y × τ)) (x : Q) (s : σ × τ) :
    Coin.Prog Q'' R'' (R x × σ × τ) := (fun r => (r.1.1, r.1.2, r.2)) <$> (h x s.1).serve h' s.2
/-- Own, where the result, the last state and the count that is left meet P. -/
def OwnThen (o : Q → Bool) (o' : Q' → Bool) (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)) :
    Coin.Prog Q R α → σ → ℕ → (α → σ → ℕ → Prop) → Prop
  | .ret a, s, n, P => P a s n
  | .coin _ k, s, n, P => ∀ b, OwnThen o o' h (k b) s n P
  | .ask x k, s, n, P => if o x then ∀ r, OwnThen o o' h (k r) s n P else
      Spends o' (h x s) n fun r m => OwnThen o o' h (k r.1) r.2 m P
/-- While h' serves the answers of h to messages, it makes at most n calls of its own. Calls that o or o' marks get any
answer. -/
def OwnBelow (o : Q → Bool) (o' : Q' → Bool) (o'' : Q'' → Bool) (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ))
    (h' : (y : Q') → τ → Coin.Prog Q'' R'' (R' y × τ)) : Coin.Prog Q R α → σ → τ → ℕ → Prop
  | .ret _, _, _, _ => True
  | .coin _ k, s, t, n => ∀ b, OwnBelow o o' o'' h h' (k b) s t n
  | .ask x k, s, t, n => if o x then ∀ r, OwnBelow o o' o'' h h' (k r) s t n else
      OwnThen o' o'' h' (h x s) t n fun r t m => OwnBelow o o' o'' h h' (k r.1) r.2 t m
/-- Some answers to its calls, with no draw, lead the program to the result a. -/
def Gives : Coin.Prog Q R α → α → Prop
  | .ret b, a => b = a
  | .coin .., _ => False
  | .ask _ k, a => ∃ r, Gives (k r) a
/-- The claims on nested hosts. -/
def Nested : Prop := ∀ (Q Q' Q'' α σ τ : Type) (R : Q → Type) (R' : Q' → Type) (R'' : Q'' → Type) o o' o''
  (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)) (h' : (y : Q') → τ → Coin.Prog Q'' R'' (R' y × τ)) (p : Coin.Prog Q R α) s t
  (k k' n n' : ℕ),
  p.serve (nest h h') (s, t) = (fun r => (r.1.1, r.1.2, r.2)) <$> (p.serve h s).serve h' t ∧
  (Pointwise o o' k h → Pointwise o' o'' k' h' → Pointwise o o'' (k * k') (nest h h')) ∧
  (Pointwise o' o'' k' h' → Own o o' h p s n → OwnBelow o o' o'' h h' p s t n' →
    Own o o'' (nest h h') p (s, t) (k' * n + n')) ∧
  ((∀ p' : Coin.Prog Q' R' Unit, Own o' o'' h' p' t n') → OwnBelow o o' o'' h h' p s t n') ∧
  (Pointwise o o' k h → (∀ x s r, o x → Gives (h x s) (r, s)) → Own o' o'' h' (p.serve h s) t n' →
    OwnBelow o o' o'' h h' p s t n')

/-! ## Proofs -/
variable {h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)} {h' : (y : Q') → τ → Coin.Prog Q'' R'' (R' y × τ)}
theorem serve_bind (p : Coin.Prog Q R α) (f : α → Coin.Prog Q R β) (s : σ) :
    (p.bind f).serve h s = (p.serve h s).bind fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | coin _ k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (congrArg _ (funext fun r : R x × σ => ih r.1 r.2)).trans (bind_assoc ..).symm
theorem serve_serve (p : Coin.Prog Q R α) (s : σ) (t : τ) :
    p.serve (nest h h') (s, t) = (fun r => (r.1.1, r.1.2, r.2)) <$> (p.serve h s).serve h' t := by
  induction p generalizing s t with
  | ret a => rfl
  | coin _ k ih => exact congrArg _ (funext fun b => ih b s t)
  | ask x k ih =>
    refine (map_bind ..).trans ?_
    rw [map_eq, Coin.Prog.serve, serve_bind, bind_assoc]
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
theorem Plain.bind {p : Coin.Prog Q R α} {f : α → Coin.Prog Q R β} {a b : ℕ} (u : Plain o p a) (v : ∀ y, Plain o (f y) b) :
    Plain o (p.bind f) (a + b) := by
  induction p generalizing a with
  | ret y => exact (v y).mono (Nat.le_add_left ..)
  | coin _ k ih => exact u
  | ask x k ih => exact ⟨u.1, Nat.add_pos_left u.2.1 _, fun r => by
      rw [Nat.sub_add_comm u.2.1]; exact ih r (u.2.2 r)⟩
theorem Plain.serve {k k' : ℕ} (a : Pointwise o' o'' k' h') {f : Coin.Prog Q' R' α} (u : Plain o' f k) (t : τ) :
    ∃ g, Plain o'' g (k * k') ∧ f.serve h' t = (·, t) <$> g := by
  induction f generalizing k with
  | ret y => exact ⟨.ret y, trivial, rfl⟩
  | coin _ c ih => exact u.elim
  | ask y c ih =>
    obtain ⟨g, pl, e⟩ := a y t u.1
    choose g' pl' e' using fun r => ih r (u.2.2 r)
    refine ⟨g.bind g', (pl.bind pl').mono ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' u.2.1
      simp [Nat.add_mul, Nat.add_comm]
    · rw [Coin.Prog.serve, e, map_bind, map_eq, bind_assoc]; exact congrArg _ (funext e')
theorem Pointwise.nest {k k' : ℕ} (a : Pointwise o o' k h) (a' : Pointwise o' o'' k' h') :
    Pointwise o o'' (k * k') (nest h h') := fun x s hx => by
  obtain ⟨f, pl, e⟩ := a x s.1 hx
  obtain ⟨g, pl', e'⟩ := pl.serve a' s.2
  refine ⟨g, pl', ?_⟩
  rw [Common.nest, e, map_eq _ f, serve_bind, e', map_bind, map_eq, bind_assoc]; rfl
theorem spends_serve {k' : ℕ} (a : Pointwise o' o'' k' h') {f : Coin.Prog Q' R' α} {t : τ} {n n' m : ℕ}
    {P : α → ℕ → Prop} {P' : α → τ → ℕ → Prop} (u : Spends o' f n P) (v : OwnThen o' o'' h' f t n' P')
    (l : k' * n + n' ≤ m) :
    Spends o'' (f.serve h' t) m fun r j => ∃ i i', P r.1 i ∧ P' r.1 r.2 i' ∧ k' * i + i' ≤ j := by
  induction f generalizing t n n' m with
  | ret y => exact ⟨n, n', u, v, l⟩
  | coin _ k ih => exact fun b => ih b (u b) (v b) l
  | ask y c ih =>
    refine spends_bind.2 ?_
    rw [OwnThen] at v; obtain ⟨u1, u2⟩ := u; split_ifs at v with hy
    · obtain ⟨g, pl, e⟩ := a y t hy
      rw [hy] at u1 u2; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' u1
      rw [e, spends_map]; simp only [Bool.toNat_true, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel] at l u2
      exact spends_of_calls pl.calls (by omega) fun z j hj => ih z (u2 z) (v z) (by omega)
    · rw [Bool.not_eq_true] at hy; rw [hy] at u2
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show n' ≤ m by omega)
      exact (v.add d).imp fun r j ⟨i, w, e⟩ => ih r.1 (u2 r.1) w (by simp; omega)
theorem Own.nest {k' : ℕ} (a : Pointwise o' o'' k' h') {p : Coin.Prog Q R α} {s : σ} {t : τ} {n n' : ℕ}
    (u : Own o o' h p s n) (v : OwnBelow o o' o'' h h' p s t n') :
    Own o o'' (nest h h') p (s, t) (k' * n + n') := by
  induction p generalizing s t n n' with
  | ret _ => trivial
  | coin _ k ih => exact fun b => ih b (u b) (v b)
  | ask x k ih =>
    rw [Own] at u ⊢; rw [OwnBelow] at v; split_ifs at u v ⊢
    · exact fun r => ih r (u r) (v r)
    · exact spends_map.2 ((spends_serve a u v le_rfl).imp fun r j ⟨i, i', w, w', l⟩ => (ih r.1.1 w w').mono l)
theorem spends_forall {ι : Sort*} (i₀ : ι) {p : Coin.Prog Q R α} {n : ℕ} {P : ι → α → ℕ → Prop}
    (u : ∀ i, Spends o p n (P i)) : Spends o p n fun a m => ∀ i, P i a m := by
  induction p generalizing n with
  | ret a => exact u
  | coin _ k ih => exact fun b => ih b fun i => u i b
  | ask x k ih => exact ⟨(u i₀).1, fun r => ih r fun i => (u i).2 r⟩
theorem ownThen_of_all {f : Coin.Prog Q' R' α} {t : τ} {n : ℕ} {P : α → τ → ℕ → Prop}
    (u : ∀ p' : Coin.Prog Q' R' Unit, Own o' o'' h' p' t n)
    (i : ∀ a t m, (∀ p' : Coin.Prog Q' R' Unit, Own o' o'' h' p' t m) → P a t m) : OwnThen o' o'' h' f t n P := by
  induction f generalizing t n with
  | ret a => exact i _ _ _ u
  | coin _ k ih => exact fun b => ih b u
  | ask y c ih =>
    rw [OwnThen]; split_ifs with hy
    · exact fun r => ih r u
    · refine (spends_forall (.ret ()) fun p' => ?_).imp fun r m w => ih r.1 w
      have := u (.ask y fun _ => p'); rwa [Own, if_neg hy] at this
theorem ownBelow_of_all {p : Coin.Prog Q R α} {s : σ} {t : τ} {n : ℕ} (u : ∀ p' : Coin.Prog Q' R' Unit, Own o' o'' h' p' t n) :
    OwnBelow o o' o'' h h' p s t n := by
  induction p generalizing s t n with
  | ret _ => trivial
  | coin _ k ih => exact fun b => ih b u
  | ask x k ih =>
    rw [OwnBelow]; split_ifs
    · exact fun r => ih r u
    · exact ownThen_of_all u fun r _ _ w => ih r.1 w
theorem OwnThen.imp {f : Coin.Prog Q R α} {s : σ} {n : ℕ} {P P' : α → σ → ℕ → Prop} (u : OwnThen o o' h f s n P)
    (i : ∀ a s m, P a s m → P' a s m) : OwnThen o o' h f s n P' := by
  induction f generalizing s n with
  | ret a => exact i _ _ _ u
  | coin _ k ih => exact fun b => ih b (u b)
  | ask x c ih =>
    rw [OwnThen] at u ⊢; split_ifs at u ⊢
    · exact fun r => ih r (u r)
    · exact u.imp fun r m w => ih r.1 w
theorem ownThen_of_bind {f : Coin.Prog Q R α} {c : α → Coin.Prog Q R β} {s : σ} {n : ℕ} (u : Own o o' h (f.bind c) s n) :
    OwnThen o o' h f s n fun a s m => Own o o' h (c a) s m := by
  induction f generalizing s n with
  | ret a => exact u
  | coin _ k ih => exact fun b => ih b (u b)
  | ask x k ih =>
    rw [Coin.Prog.bind, Own] at u; rw [OwnThen]; split_ifs at u ⊢
    · exact fun r => ih r (u r)
    · exact u.imp fun r m w => ih r.1 w
theorem OwnThen.gives {f : Coin.Prog Q R α} {g : α → β} {b : β} {s : σ} {k n : ℕ} {P : β → σ → ℕ → Prop}
    (u : OwnThen o o' h (g <$> f) s n P) (pl : Plain o f k) (v : Gives (g <$> f) b) : P b s n := by
  induction f generalizing k with
  | ret a => exact v ▸ u
  | coin _ c ih => exact pl.elim
  | ask x c ih =>
    obtain ⟨r, v⟩ := v
    rw [map_eq, Coin.Prog.bind, OwnThen, if_pos pl.1] at u
    exact ih r (u r) (pl.2.2 r) v
theorem ownBelow_of_gives {k : ℕ} (a : Pointwise o o' k h) (g : ∀ x s r, o x → Gives (h x s) (r, s))
    {p : Coin.Prog Q R α} {s : σ} {t : τ} {n : ℕ} (u : Own o' o'' h' (p.serve h s) t n) :
    OwnBelow o o' o'' h h' p s t n := by
  induction p generalizing s t n with
  | ret _ => trivial
  | coin _ k ih => exact fun b => ih b (u b)
  | ask x c ih =>
    have v := ownThen_of_bind u
    rw [OwnBelow]; split_ifs with hx
    · obtain ⟨f, pl, e⟩ := a x s hx
      rw [e] at v
      exact fun r => ih r (v.gives pl (e ▸ g x s r hx))
    · exact v.imp fun r _ _ w => ih r.1 w
theorem nested : Nested := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ p s t _ _ _ _ =>
  ⟨serve_serve p s t, Pointwise.nest, fun a u v => Own.nest a u v, ownBelow_of_all,
    fun a g u => ownBelow_of_gives a g u⟩
end Common
