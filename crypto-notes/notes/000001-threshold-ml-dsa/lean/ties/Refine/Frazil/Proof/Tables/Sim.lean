import Rust.Std.Spec
/-! # Two computations that take the same outside steps -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ControlFlow
variable {α β α' β' σ τ : Type}

/-- x and y go on alike under all continuations that agree on R. -/
def Sim (x : Result α) (y : Result β) (R : α → β → Prop) : Prop :=
  ∀ (γ : Type) (k : α → Result γ) (k' : β → Result γ), (∀ a b, R a b → k a = k' b) → x >>= k = y >>= k'

theorem bind_inv {x : Result α} {f : α → Result β} {r} (h : x >>= f = ok r) : ∃ a, x = ok a ∧ f a = ok r := by
  induction x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

namespace Sim
variable {x : Result α} {y : Result β} {R : α → β → Prop} {S : α' → β' → Prop}
theorem refl (x : Result α) : Sim x x Eq := fun _ k k' h => by rw [show k = k' from funext fun a => h a a rfl]
theorem ret {a : α} {b : β} (h : R a b) : Sim (ok a) (ok b) R := fun _ k k' hk => by simpa using hk a b h
theorem mono {R' : α → β → Prop} (h : Sim x y R) (h' : ∀ a b, R a b → R' a b) : Sim x y R' :=
  fun γ k k' hk => h γ k k' fun a b r => hk a b (h' a b r)
theorem bind {f : α → Result α'} {g : β → Result β'} (h : Sim x y R) (h' : ∀ a b, R a b → Sim (f a) (g b) S) :
    Sim (x >>= f) (y >>= g) S := fun γ k k' hk => by
  rw [bind_assoc, bind_assoc]; exact h γ _ _ fun a b r => h' a b r γ k k' hk
/-- The same with the bind of the translation on the left. -/
theorem bind' {f : α → Result α'} {g : β → Result β'} (h : Sim x y R) (h' : ∀ a b, R a b → Sim (f a) (g b) S) :
    Sim (Std.bind x f) (y >>= g) S := bind h h'
/-- A step of the code that returns and has no counterpart. -/
theorem step {P : α → Prop} {f : α → Result α'} {z : Result β'} (h : x ⦃ P ⦄) (h' : ∀ a, P a → Sim (f a) z S) :
    Sim (Std.bind x f) z S := by
  obtain ⟨a, rfl, p⟩ := spec_imp_exists h
  rw [bind_ok]; exact h' a p
/-- Code that returns, after the last outside step. -/
theorem last {b : β} (h : x ⦃ a => R a b ⦄) : Sim x (ok b) R := by
  obtain ⟨a, rfl, p⟩ := spec_imp_exists h
  exact ret p
/-- More code after the last step of the script. -/
theorem left {f : α → Result α'} {S : α' → β → Prop} (h : Sim x y R) (h' : ∀ a b, R a b → f a ⦃ a' => S a' b ⦄) :
    Sim (Std.bind x f) y S := by
  have := bind' (g := ok) (S := S) h fun a b r => last (h' a b r)
  rwa [show (y >>= ok) = y from bind_pure y] at this
/-- A last step of the script that returns. -/
theorem right {g : β → Result β'} {S : α → β' → Prop} (h : Sim x y R) (h' : ∀ a b, R a b → ∃ b', g b = ok b' ∧ S a b') :
    Sim x (y >>= g) S := by
  have := bind (f := ok) (g := g) (S := S) h fun a b r => by obtain ⟨b', e, s⟩ := h' a b r; rw [e]; exact ret s
  rwa [show (x >>= ok) = x from bind_pure x] at this
theorem eq {f : α → β} (h : Sim x y fun a b => f a = b) : f <$> x = y := by
  have := h β (fun a => ok (f a)) ok fun a b r => by rw [r]
  rwa [show (y >>= ok) = y from bind_pure y] at this
/-- What holds of each related value holds of the value that the code returns. -/
theorem of_ok {P : α → Prop} (h : Sim x y R) (hp : ∀ a b, R a b → P a) {a} (e : x = ok a) : P a := by
  have h1 := h Prop (fun a => ok (P a)) (fun _ => ok True) fun a b r => by rw [eq_true (hp a b r)]
  have h2 := h Prop (fun _ => ok True) (fun _ => ok True) fun _ _ _ => rfl
  rw [← h2, e] at h1
  simpa using h1
/-- A loop on a range against a fold. I k holds before turn k. -/
theorem loop (body : Span × σ → Result (ControlFlow (Span × σ) α)) (f : τ → ℕ → Result τ) (I : ℕ → σ → τ → Prop) (R : α → τ → Prop)
    (b : Usize)
    (hs : ∀ (i : Usize) it it' s t, i.val < b.val → nextOf it = ok (some i, it') → I i.val s t →
      Sim (body (it, s)) (f t i.val) fun r t' => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s' t')
    (hd : ∀ it it' s t, nextOf it = ok (none, it') → I b.val s t → ∃ y, body (it, s) = ok (done y) ∧ R y t) :
    ∀ n (a : Usize) s t, a.val + n = b.val → I a.val s t → Sim (Std.loop body (⟨a, b⟩, s)) ((List.range' a.val n).foldlM f t) R := by
  intro n
  induction n with
  | zero =>
    intro a s t e h
    obtain ⟨⟨o, it'⟩, e1, rfl, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec ⟨a, b⟩ (by simp; omega))
    obtain ⟨y, e2, r⟩ := hd _ _ s t e1 (by rwa [← e])
    rw [loop.eq_def, e2, bind_ok]
    exact ret r
  | succ n ih =>
    intro a s t e h
    obtain ⟨⟨o, ⟨a', b'⟩⟩, e1, rfl, e2, e3⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec ⟨a, b⟩ (by simp; omega))
    dsimp only at e2 e3
    subst e3
    rw [loop.eq_def, List.range'_succ, List.foldlM_cons]
    refine bind' (hs a _ _ s t (by omega) e1 h) ?_
    rintro _ t' ⟨s', rfl, h'⟩
    rw [← e2] at h' ⊢
    exact ih a' s' t' (by omega) h'
end Sim

/-! ## Scripts on a state -/
variable {C : Type}
theorem foldlM_run (l : List ℕ) (f : τ → ℕ → StateT C Result τ) (t : τ) (c : C) :
    l.foldlM f t c = l.foldlM (fun (x : τ × C) i => f x.1 i x.2) (t, c) := by
  induction l generalizing t c with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    exact bind_congr (m := Result) fun (x : τ × C) => ih x.1 x.2
theorem mapM_eq {m : Type → Type} [Monad m] [LawfulMonad m] {ι : Type} (l : List ι) (f : ι → m τ) :
    l.mapM f = l.foldlM (fun out i => (out ++ [·]) <$> f i) [] := by
  suffices h : ∀ acc, (acc ++ ·) <$> l.mapM f = l.foldlM (fun out i => (out ++ [·]) <$> f i) acc by simpa using h []
  induction l with
  | nil => simp
  | cons i l ih => intro acc; simp [← ih]
theorem foldlM_index {m : Type → Type} [Monad m] {ι : Type} [Inhabited ι] (l : List ι) (f : τ → ι → m τ) (t : τ) :
    l.foldlM f t = (List.range' 0 l.length).foldlM (fun t i => f t l[i]!) t := by
  conv_lhs => rw [show l = (List.range' 0 l.length).map (l[·]!) from List.ext_getElem (by simp) fun i h _ => by simp [h]]
  rw [List.foldlM_map]
theorem run_bind (x : StateT C Result α) (f : α → StateT C Result β) (c : C) : (x >>= f) c = x c >>= fun r => f r.1 r.2 := rfl
theorem run_map (x : StateT C Result α) (f : α → β) (c : C) : (f <$> x) c = x c >>= fun r => ok (f r.1, r.2) := rfl
theorem run_pure (a : α) (c : C) : (pure a : StateT C Result α) c = ok (a, c) := rfl

end Refine.Frazil.Tables.Proof
