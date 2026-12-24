import Ogive.Proof.Pairs.BareBase
/-! # Two pieces of code side by side -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
/-- A relation between code in two monads that follows pure, bind and map. -/
structure Pairing (M M' : Type → Type 1) [Monad M] [Monad M'] where
  T : {α : Type} → M α → M' α → Prop
  pure : ∀ {α : Type} (a : α), T (pure a) (pure a)
  bind : ∀ {α β : Type} {x : M α} {y : M' α} {f : α → M β} {g : α → M' β}, T x y → (∀ a, T (f a) (g a)) → T (x >>= f) (y >>= g)
  map : ∀ {α β : Type} {x : M α} {y : M' α} (j : α → β), T x y → T (j <$> x) (j <$> y)
namespace Pairing
variable {M M' : Type → Type 1} [Monad M] [Monad M'] (L : Pairing M M') {σ α β : Type}
def state (σ : Type) : Pairing (StateT σ M) (StateT σ M') where
  T x y := ∀ s, L.T (x s) (y s)
  pure _ _ := L.pure _
  bind h k s := L.bind (h s) fun r => k r.1 r.2
  map _ h s := L.bind (h s) fun _ => L.pure _
def option : Pairing (OptionT M) (OptionT M') where
  T x y := L.T x.run y.run
  pure _ := L.pure _
  bind h k := L.bind h fun | some a => k a | none => L.pure _
  map _ h := L.bind h fun | some _ => L.pure _ | none => L.pure _
variable {L}
theorem ite {c : Prop} {i j : Decidable c} {x x' : M α} {y y' : M' α} (h : L.T x y) (h' : L.T x' y') : L.T (@_root_.ite _ c i x x') (@_root_.ite _ c j y y') := by
  by_cases e : c
  · rwa [if_pos e, if_pos e]
  · rwa [if_neg e, if_neg e]
theorem elim (o : Option β) {x : M α} {y : M' α} {f : β → M α} {g : β → M' α} (h : L.T x y) (h' : ∀ b, L.T (f b) (g b)) : L.T (o.elim x f) (o.elim y g) := by
  cases o; exacts [h, h' _]
theorem each {n : ℕ} {f : Fin n → M α} {g : Fin n → M' α} (h : ∀ i, L.T (f i) (g i)) : L.T (each n f) (each n g) := by
  induction n with
  | zero => exact L.pure _
  | succ n ih => exact L.bind (h 0) fun _ => L.bind (ih fun i => h i.succ) fun _ => L.pure _
theorem discard {x : M α} {y : M' α} [LawfulFunctor M] [LawfulFunctor M'] (h : L.T x y) : L.T (discard x) (discard y) := by
  simpa only [Functor.discard, LawfulFunctor.map_const, comp] using L.map (const α ()) h
theorem get : (L.state σ).T get get := fun _ => L.pure _
theorem modify (f : σ → σ) : (L.state σ).T (modify f) (modify f) := fun _ => L.pure _
theorem need (o : Option α) : L.option.T (need o) (need o) := L.pure _
theorem test (p : Prop) : L.option.T (test p) (test p) := L.pure _
theorem lift {x : M α} {y : M' α} (h : L.T x y) : L.option.T (OptionT.lift x) (OptionT.lift y) := L.bind h fun _ => L.pure _
theorem mk' {x : M (Option α)} {y : M' (Option α)} (h : L.T x y) : L.option.T (OptionT.mk x) (OptionT.mk y) := h
theorem orElse (s : σ) {x : OptionT M (α × σ)} {y : OptionT M' (α × σ)} (h : L.option.T x y) : L.T (orElse s x) (orElse s y) := L.map _ h
end Pairing
/-- The left code calls only what ok allows, and under the route r it is the right code. -/
def routed {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (ok : Q → Prop) (r : (x : Q) → Prog Q' R' (R x)) : Pairing (Prog Q R) (Prog Q' R') where
  T p q := Tame ok p ∧ p.via r = q
  pure _ := ⟨trivial, rfl⟩
  bind h k := ⟨h.1.bind fun a => (k a).1, by rw [Common.via_bind, h.2]; exact congrArg _ (funext fun a => (k a).2)⟩
  map j h := ⟨h.1.map j, by rw [Common.via_map, h.2]⟩
theorem routed_serve {Q Q' Q₀ σ α : Type} {R : Q → Type} {R' : Q' → Type} {R₀ : Q₀ → Type} {ok : Q → Prop} {r : (x : Q) → Prog Q' R' (R x)}
    {h : (x : Q₀) → σ → Prog Q R (R₀ x × σ)} {h' : (x : Q₀) → σ → Prog Q' R' (R₀ x × σ)} (e : ∀ x s, (routed ok r).T (h x s) (h' x s))
    (p : Prog Q₀ R₀ α) (s : σ) : (routed ok r).T (p.serve h s) (p.serve h' s) :=
  ⟨Tame.serve (fun x s => (e x s).1) p s, by rw [Common.via_serve]; exact congrArg (p.serve · s) (funext fun x => funext fun s => (e x s).2)⟩
end Ogive.Pairs.Sym
