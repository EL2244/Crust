import Common.Laws
import Moulin.Proof.Engine.BaseLaw
import MoulinUnaided.Whole.Pairwise.Prf
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
variable {Q σ α β ι : Type} {R : Q → Type} {H : Bytes → Out} {S : (x : Q) → σ → M (R x × σ)}

variable (H S) in
def Post (p : Coin.Prog Q R α) (s : σ) (P : α → σ → Prop) : Prop := ∀ o ∈ (distM H (p.serve S s)).support, P o.1 o.2
theorem Post.pure {a : α} {s : σ} {P : α → σ → Prop} (h : P a s) : Post H S (Pure.pure a) s P := fun o ho => by
  obtain rfl : o = (a, s) := (PMF.mem_support_pure_iff _ _).1 ho
  exact h
theorem Post.mono {p : Coin.Prog Q R α} {s : σ} {P P' : α → σ → Prop} (h : Post H S p s P) (h' : ∀ a s, P a s → P' a s) :
    Post H S p s P' := fun o ho => h' _ _ (h o ho)
theorem Post.bind {p : Coin.Prog Q R α} {k : α → Coin.Prog Q R β} {s : σ} {P : α → σ → Prop} {P' : β → σ → Prop}
    (h : Post H S p s P) (h' : ∀ a s, P a s → Post H S (k a) s P') : Post H S (p >>= k) s P' := fun o ho => by
  rw [serve_bind, lawM_bind] at ho
  obtain ⟨r, hr, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
  exact h' _ _ (h r hr) o ho
theorem Post.map {p : Coin.Prog Q R α} {k : α → β} {s : σ} {P : β → σ → Prop} (h : Post H S p s fun a => P (k a)) :
    Post H S (k <$> p) s P := h.bind fun _ _ => Post.pure
theorem Post.call {x : Q} {s : σ} {P : R x → σ → Prop} (h : ∀ o ∈ (distM H (S x s)).support, P o.1 o.2) :
    Post H S (Coin.call x) s P := fun o ho => by
  have e : (Coin.call x : Coin.Prog Q R _).serve S s = S x s := bind_pure (S x s)
  exact h o (e ▸ ho)
theorem Post.each {T : σ → σ → Prop} (refl : ∀ s, T s s) (trans : ∀ s s' s'', T s s' → T s' s'' → T s s'') :
    ∀ {n : ℕ} {p : Fin n → Coin.Prog Q R α} {P : Fin n → α → σ → Prop} (s₀ : σ), (∀ i a s s', P i a s → T s s' → P i a s') →
    (∀ i s, T s₀ s → Post H S (p i) s fun a s' => T s s' ∧ P i a s') →
    Post H S (Common.each n p) s₀ fun v s => T s₀ s ∧ ∀ i, P i (v i) s
  | 0, _, _, s₀, _, _ => .pure ⟨refl s₀, fun i => i.elim0⟩
  | _ + 1, _, P, s₀, hP, hp => (hp 0 s₀ (refl s₀)).bind fun a s h =>
    (Post.each refl trans (P := fun i => P i.succ) s (fun i => hP i.succ) fun i s' h' => hp i.succ s' (trans _ _ _ h.1 h')).bind
      fun _ s' h' => .pure ⟨trans _ _ _ h.1 h'.1, Fin.cases (hP 0 a s s' h.2 h'.1) h'.2⟩
theorem Post.family [Fintype ι] {T : σ → σ → Prop} (refl : ∀ s, T s s) (trans : ∀ s s' s'', T s s' → T s' s'' → T s s'')
    {p : ι → Coin.Prog Q R α} {P : ι → α → σ → Prop} (s₀ : σ) (hP : ∀ i a s s', P i a s → T s s' → P i a s')
    (hp : ∀ i s, T s₀ s → Post H S (p i) s fun a s' => T s s' ∧ P i a s') :
    Post H S (Moulin.Engine.family p) s₀ fun v s => T s₀ s ∧ ∀ i, P i (v i) s :=
  .map ((Post.each refl trans (P := fun i => P ((Fintype.equivFin ι).symm i)) s₀ (fun i => hP _) fun i => hp _).mono
    fun v s h => ⟨h.1, fun i => by simpa using h.2 (Fintype.equivFin ι i)⟩)
theorem Post.allM {T : σ → σ → Prop} (refl : ∀ s, T s s) (trans : ∀ s s' s'', T s s' → T s' s'' → T s s'')
    {p : ι → Coin.Prog Q R Bool} {P : ι → Prop} : ∀ (l : List ι) (s₀ : σ),
    (∀ i ∈ l, ∀ s, T s₀ s → Post H S (p i) s fun a s' => T s s' ∧ (a → P i)) →
    Post H S (l.allM p) s₀ fun a s => T s₀ s ∧ (a → ∀ i ∈ l, P i)
  | [], s₀, _ => .pure ⟨refl s₀, by simp⟩
  | i :: l, s₀, hp => (hp i (.head _) s₀ (refl s₀)).bind fun a s h => by
    cases a
    · exact .pure ⟨h.1, by simp⟩
    · exact (Post.allM refl trans l s fun j hj s' h' => hp j (.tail _ hj) s' (trans _ _ _ h.1 h')).mono fun a s' h' =>
        ⟨trans _ _ _ h.1 h'.1, fun ha j hj => (List.mem_cons.1 hj).elim (· ▸ h.2 rfl) (h'.2 ha j)⟩
theorem Post.keeps {I : σ → Prop} (h : ∀ x s, I s → ∀ o ∈ (distM H (S x s)).support, I o.2) (p : Coin.Prog Q R α) :
    ∀ s, I s → Post H S p s fun _ => I := by
  induction p with
  | ret a => exact fun s hs => .pure hs
  | coin n k ih =>
    intro s hs o ho
    obtain ⟨i, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih i s hs o ho
  | ask x k ih => exact fun s hs => (Post.call (P := fun _ => I) (h x s hs)).bind ih

end MoulinUnaided.Whole.Pairwise.OnHosts
