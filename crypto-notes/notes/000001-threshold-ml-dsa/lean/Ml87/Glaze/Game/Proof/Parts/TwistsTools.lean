import Ml87.Glaze.Common.Tools.Prog
import Common.Threshold
-- A copy of `Glaze.Game.Proof.Parts.TwistsTools` at the constants of ML-DSA-87.
/-! # Two programs with the same draws and calls -/
noncomputable section
namespace Glaze.Game.OnParts
open Common hiding Vec
variable {Q Q' α β γ δ σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-- The same tree, with related results. -/
inductive Twin (r : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : r a b → Twin r (.ret a) (.ret b)
  | draw {ι : Type} (μ : PMF ι) {k k'} : (∀ v, Twin r (k v) (k' v)) → Twin r (.draw μ k) (.draw μ k')
  | ask (x : Q) {k k'} : (∀ v, Twin r (k v) (k' v)) → Twin r (.ask x k) (.ask x k')
/-- Each call on each path meets the test. -/
inductive Within (G : Q → Prop) : Prog Q R α → Prop
  | ret {a} : Within G (.ret a)
  | draw {ι : Type} {μ : PMF ι} {k} : (∀ b, Within G (k b)) → Within G (.draw μ k)
  | ask {x k} : G x → (∀ v, Within G (k v)) → Within G (.ask x k)
namespace Twin
variable {r : α → β → Prop} {s : γ → δ → Prop}
theorem pure {a b} (h : r a b) : Twin (R := R) r (pure a) (pure b) := .ret h
theorem bind {p : Prog Q R α} {q : Prog Q R β} (h : Twin r p q) {f : α → Prog Q R γ} {g : β → Prog Q R δ}
    (e : ∀ a b, r a b → Twin s (f a) (g b)) : Twin s (p >>= f) (q >>= g) := by
  induction h with
  | ret h => exact e _ _ h
  | draw μ _ ih => exact .draw μ ih
  | ask x _ ih => exact .ask x ih
theorem refl (p : Prog Q R α) : Twin Eq p p := by
  induction p with
  | ret a => exact .ret rfl
  | draw μ k ih => exact .draw μ ih
  | ask x k ih => exact .ask x ih
theorem of_eq {p q : Prog Q R α} (e : p = q) : Twin Eq p q := e ▸ refl p
theorem after (p : Prog Q R α) {f : α → Prog Q R γ} {g : α → Prog Q R δ} (e : ∀ a, Twin s (f a) (g a)) : Twin s (p >>= f) (p >>= g) :=
  (refl p).bind fun a _ h => h ▸ e a
theorem map {p : Prog Q R α} {q : Prog Q R β} (h : Twin r p q) {f : α → γ} {g : β → δ} (e : ∀ a b, r a b → s (f a) (g b)) :
    Twin s (f <$> p) (g <$> q) := h.bind fun a b h => .ret (e a b h)
theorem both (p : Prog Q R α) {f : α → γ} {g : α → δ} (e : ∀ a, s (f a) (g a)) : Twin s (f <$> p) (g <$> p) :=
  (refl p).map fun a _ h => h ▸ e a
theorem eq {p : Prog Q R α} {q : Prog Q R β} {f : α → γ} {g : β → γ} (h : Twin (fun a b => f a = g b) p q) : f <$> p = g <$> q := by
  induction h with
  | ret h => exact congrArg Prog.ret h
  | draw μ _ ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x _ ih => exact congrArg (Prog.ask x) (funext ih)
theorem same {p q : Prog Q R α} (h : Twin Eq p q) : p = q := (id_map p).symm.trans ((eq (f := id) (g := id) h).trans (id_map q))
theorem serve {G : Q → Prop} {t : σ → τ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x u v, G x → t u v → Twin (fun a b => a.1 = b.1 ∧ t a.2 b.2) (h x u) (h' x v)) {p : Prog Q R α} (hp : Within G p) {u v} (i : t u v) :
    Twin (fun a b => a.1 = b.1 ∧ t a.2 b.2) (p.serve h u) (p.serve h' v) := by
  induction hp generalizing u v with
  | ret => exact .ret ⟨rfl, i⟩
  | draw _ ih => exact .draw _ fun b => ih b i
  | ask hx _ ih => exact (e _ u v hx i).bind fun ⟨a, _⟩ ⟨_, _⟩ ⟨c, j⟩ => by cases c; exact ih a j
theorem mono {r' : α → β → Prop} {p : Prog Q R α} {q : Prog Q R β} (h : Twin r p q) (e : ∀ a b, r a b → r' a b) : Twin r' p q := by
  induction h with
  | ret h => exact .ret (e _ _ h)
  | draw μ _ ih => exact .draw μ ih
  | ask x _ ih => exact .ask x ih
theorem leaves {P : α → Prop} {p q : Prog Q R α} (h : Twin (fun a a' => a = a' ∧ P a) p q) : Leaves P p := by
  induction h with
  | ret h => exact h.2
  | draw μ _ ih => exact ih
  | ask x _ ih => exact ih
theorem left {P : α → Prop} {p : Prog Q R α} {q : Prog Q R β} (h : Twin r p q) (h' : Twin (fun a a' => a = a' ∧ P a) p p) :
    Twin (fun a b => r a b ∧ P a) p q := by
  have l := h'.leaves
  clear h'
  induction h with
  | ret h => exact .ret ⟨h, l⟩
  | draw μ _ ih => exact .draw μ fun v => ih v (l v)
  | ask x _ ih => exact .ask x fun v => ih v (l v)
theorem served {P : α → Prop} {p : Prog Q R α} (h : Twin (fun a a' => a = a' ∧ P a) p p) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (u : σ) :
    Twin (fun a a' => a = a' ∧ P a.1) (p.serve k u) (p.serve k u) := by
  have l := h.leaves
  clear h
  induction p generalizing u with
  | ret a => exact .ret ⟨rfl, l⟩
  | draw μ f ih => exact .draw μ fun v => ih v u (l v)
  | ask x f ih => exact .after _ fun r => ih r.1 r.2 (l r.1)
end Twin
namespace Within
variable {G : Q → Prop}
theorem done {a : α} : Within G (pure a : Prog Q R α) := .ret
theorem all (p : Prog Q R α) : Within (fun _ => True) p := by
  induction p with
  | ret a => exact .ret
  | draw μ k ih => exact .draw ih
  | ask x k ih => exact .ask trivial ih
theorem bind {p : Prog Q R α} (h : Within G p) {f : α → Prog Q R β} (e : ∀ a, Within G (f a)) : Within G (p >>= f) := by
  induction h with
  | ret => exact e _
  | draw _ ih => exact .draw ih
  | ask hx _ ih => exact .ask hx ih
theorem map {p : Prog Q R α} (h : Within G p) (f : α → β) : Within G (f <$> p) := h.bind fun _ => .ret
theorem call {x : Q} (h : G x) : Within G (call x : Prog Q R _) := .ask h fun _ => .ret
theorem sample (μ : PMF α) : Within G (sample μ : Prog Q R _) := .draw fun _ => .ret
theorem ite {c : Prop} [Decidable c] {p q : Prog Q R α} (a : Within G p) (b : Within G q) : Within G (if c then p else q) := by
  split <;> assumption
theorem each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Within G (f i)) : Within G (each n f) := by
  induction n with
  | zero => exact .ret
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .ret
theorem via {G' : Q' → Prop} {k : (x : Q) → Prog Q' R' (R x)} (e : ∀ x, G x → Within G' (k x)) {p : Prog Q R α} (h : Within G p) :
    Within G' (p.via k) := by
  induction h with
  | ret => exact .ret
  | draw _ ih => exact .draw ih
  | ask hx _ ih => exact (e _ hx).bind ih
end Within

end Glaze.Game.OnParts
