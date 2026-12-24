import Gyre.Records.Quantum.Proof.Lazy
import Gyre.Records.Proof.Walk
/-! # Couplings that hold until a bad event on the left

Two runs stay coupled, with equal answers and related states, until the left one reaches a bad state, which its host never
leaves. From then on the runs may part: a bad state on the left loses in the end. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Redraw
open Common Classical Function
open scoped ENNReal
variable {Q α β γ δ σ τ : Type} {R : Q → Type}

/-- Every value that `p` can give is related to every value. -/
theorem Coupled.of_left {Rel : α → β → Prop} {p : PMF α} (p' : PMF β) (h : ∀ a ∈ p.support, ∀ b, Rel a b) :
    Coupled Rel 1 0 p p' := fun F F' _ hF => by
  rw [one_mul, add_zero]
  calc mean p F ≤ mean p fun _ => mean p' F' := mean_mono p fun a ha =>
        calc F a = mean p' fun _ => F a := (mean_const _ _).symm
          _ ≤ mean p' F' := mean_mono p' fun b _ => hF a b (h a ha b)
    _ = mean p' F' := mean_const _ _
theorem Coupled.then' {Rel : α → β → Prop} {Rel₂ : γ → δ → Prop} {a : PMF α} {b : PMF β} {f : α → PMF γ} {g : β → PMF δ}
    (c : Coupled Rel 1 0 a b) (c₂ : ∀ x y, Rel x y → Coupled Rel₂ 1 0 (f x) (g y)) : Coupled Rel₂ 1 0 (a.bind f) (b.bind g) := by
  simpa using c.bind c₂
/-- A coupling may add that both values can occur. -/
theorem Coupled.supp {Rel : α → β → Prop} {a : PMF α} {b : PMF β} (c : Coupled Rel 1 0 a b) :
    Coupled (fun x y => Rel x y ∧ x ∈ a.support ∧ y ∈ b.support) 1 0 a b := fun F F' h1 h => by
  have := c (fun x => if x ∈ a.support then F x else 0) (fun y => if y ∈ b.support then F' y else 1)
    (fun x => by split <;> simp [h1]) fun x y r => by
      by_cases hx : x ∈ a.support
      · by_cases hy : y ∈ b.support
        · simp only [if_pos hx, if_pos hy]; exact h x y ⟨r, hx, hy⟩
        · simp only [if_pos hx, if_neg hy]; exact h1 x
      · simp only [if_neg hx]; exact bot_le
  have e1 : mean a (fun x => if x ∈ a.support then F x else 0) = mean a F :=
    le_antisymm (mean_mono _ fun x hx => by simp [hx]) (mean_mono _ fun x hx => by simp [hx])
  have e2 : mean b (fun y => if y ∈ b.support then F' y else 1) = mean b F' :=
    le_antisymm (mean_mono _ fun y hy => by simp [hy]) (mean_mono _ fun y hy => by simp [hy])
  rwa [e1, e2] at this
theorem Coupled.map_left {α' : Type} {f : α → α'} {Rel : α' → β → Prop} {p : PMF α} {p' : PMF β}
    (c : Coupled (fun a b => Rel (f a) b) 1 0 p p') : Coupled Rel 1 0 (p.map f) p' := by
  have := c.map (g := id); rwa [PMF.map_id] at this
theorem path_ite {ok : Q → Prop} {ans : (x : Q) → R x → Prop} {post : α → Prop} {c : Prop} {_ : Decidable c} {a b : Prog Q R α}
    (ha : c → Path ok ans post a) (hb : ¬ c → Path ok ans post b) : Path ok ans post (if c then a else b) := by
  split
  exacts [ha ‹_›, hb ‹_›]
theorem path_all {ans : (x : Q) → R x → Prop} (c : Prog Q R α) : Path (fun _ => True) ans (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, fun r _ => ih r⟩
variable {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop} {Bad : σ → Prop}
theorem coupled_bad (stay : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2) (c : Prog Q R α) {s : σ} (t : τ) (hs : Bad s)
    (c' : Prog Q R α) {P : α × σ → α × τ → Prop} :
    Coupled (fun r r' => P r r' ∨ Bad r.2) 1 0 (lawWith h c s) (lawWith h' c' t) :=
  Coupled.of_left _ fun a ha _ => .inr (lawWith_inv stay c hs a ha)
/-- Two hosts that stay coupled until a bad event on the left, which the left host keeps. -/
theorem coupled_till_bad
    (hh : ∀ x s t, Rel s t → Coupled (fun r r' => (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ Bad r.2) 1 0 (h x s) (h' x t))
    (stay : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2) (c : Prog Q R α) {s : σ} {t : τ} (hs : Rel s t ∨ Bad s) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ Bad r.2) 1 0 (lawWith h c s) (lawWith h' c t) := by
  induction c generalizing s t with
  | ret a =>
    rcases hs with hs | hs
    · exact Coupled.pure (.inl ⟨rfl, hs⟩)
    · exact Coupled.pure (.inr hs)
  | draw l k ih =>
    rcases hs with hs | hs
    · have := (Coupled.refl l).bind (Rel₂ := fun r r' => (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ Bad r.2)
        (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b b' e => by subst e; exact ih b (.inl hs)
      simpa [lawWith] using this
    · exact coupled_bad stay _ t hs _
  | ask x k ih =>
    rcases hs with hs | hs
    · have := (hh x s t hs).bind (Rel₂ := fun r r' => (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ Bad r.2)
        (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
          rcases e with ⟨e1, e2⟩ | e
          · rw [← e1]; exact ih r.1 (.inl e2)
          · exact coupled_bad stay _ _ e _
      simpa [lawWith] using this
    · exact coupled_bad stay _ t hs _
/-- A run on drawn tables fills only places that it calls. -/
theorem Path.fills {V : Q → Type} (ν : (x : Q) → PMF (V x)) {P : Q → Prop} {post : α → Prop} {c : Prog Q V α}
    (hc : Path P (fun _ _ => True) post c) (U : Tab V) : ∀ r ∈ (lawWith (ro ν) c U).support, ∀ a, r.2 a ≠ none → U a ≠ none ∨ P a := fun r hr =>
  (Path.holds (Inv := fun W : Tab V => ∀ a, W a ≠ none → U a ≠ none ∨ P a) (fun x W hx hW r hr => ⟨trivial, fun a h => by
    by_cases e : a = x
    · exact .inr (e ▸ hx)
    · rw [(mem_ro _ hr).1, update_of_ne e] at h; exact hW a h⟩) hc (fun _ => .inl) r hr).2
theorem leaves_of_path {ok : Q → Prop} {post : α → Prop} {c : Prog Q R α} (h : Path ok (fun _ _ => True) post c) : Leaves post c := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h.2 r trivial)
end Gyre.Records.Typed.Lifted.Redraw
