import Ml87.Glaze.Moulin.Proof.Engine.FormAskVia
-- A copy of `Moulin.Proof.Engine.FormAskNat`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β ι : Type} (D : Scene G) (j : Party G)

structure Morph (M : Type → Type) [Monad M] (φ : ∀ {β : Type}, M β → Steps G β) : Prop where
  bind : ∀ {α β : Type} (p : M α) (f : α → M β), φ (p >>= f) = φ p >>= fun a => φ (f a)
  pure : ∀ {α : Type} (a : α), φ (pure a) = pure a
theorem Morph.map {M : Type → Type} [Monad M] [LawfulMonad M] {φ : ∀ {β : Type}, M β → Steps G β} (hφ : Morph M φ)
    (f : α → β) (p : M α) : φ (f <$> p) = f <$> φ p := by
  rw [map_eq_pure_bind, map_eq_pure_bind, hφ.bind]; exact bind_congr fun a => hφ.pure _
theorem Reads.morph {φ : ∀ {β : Type}, AskM G ι β → Steps G β} {h : Hint (Steps G) ι} (hφ : Reads φ h) : Morph _ φ :=
  ⟨hφ.bind, hφ.pure⟩
theorem ints_map {M : Type → Type} [Monad M] [LawfulMonad M] {φ : ∀ {β : Type}, M β → Steps G β} (hφ : Morph M φ)
    {κ : Type} {h : Hint M κ} {h' : Hint (Steps G) κ} (hh : ∀ j l k d' f, φ (h j l k d' f) = h' j l k d' f) (i : ℕ) (l : Dist)
    (k : ℕ) (f : (κ → O) → Fin k → ℤ) : φ (ints h i l k f) = ints h' i l k f := by
  unfold ints; rw [hφ.map, hh]
attribute [local irreducible] Scene.exchange Scene.products Scene.middle toss covers Hidden.times closing Scene.first
theorem whole_map {M : Type → Type} [Monad M] [LawfulMonad M] {φ : ∀ {β : Type}, M β → Steps G β} (hφ : Morph M φ)
    (o : Ops G M) (o' : Ops G (Steps G)) (hup : ∀ {β : Type} (p : Steps G β), φ (o.up p) = o'.up p)
    (hn : ∀ i l k d' f, φ (o.n i l k d' f) = o'.n i l k d' f) (hb : ∀ i l k d' f, φ (o.b i l k d' f) = o'.b i l k d' f)
    (hc : ∀ i l k d' f, φ (o.c i l k d' f) = o'.c i l k d' f) (n : Fin 176 → O) (b : Fin 4 → O) (c : Fin 44 → O) :
    φ (o.whole D j n b c) = o'.whole D j n b c := by
  unfold Ops.whole Ops.run
  simp only [hφ.bind, hup]
  refine bind_congr fun loose => bind_congr fun k => bind_congr fun cuL => bind_congr fun cu => bind_congr fun _ => ?_
  refine bind_congr fun u => bind_congr fun r => ?_
  cases r.1.rest with
  | none => exact hup _
  | some keys =>
    simp only [hφ.bind, hup, hb, hn, hc, ints_map hφ hn, ints_map hφ hb, ints_map hφ hc]
theorem coverRun_map {M : Type → Type} [Monad M] [LawfulMonad M] {φ : ∀ {β : Type}, M β → Steps G β} (hφ : Morph M φ)
    (up : ∀ {β : Type}, Steps G β → M β) (hup : ∀ {β : Type} (p : Steps G β), φ (up p) = p) (h : Hint M (Fin 86))
    (h' : Hint (Steps G) (Fin 86)) (hh : ∀ i l k d' f, φ (h i l k d' f) = h' i l k d' f) (X : Fin 86 → O) :
    φ (coverRun up h D j X) = coverRun id h' D j X := by
  unfold coverRun
  simp only [hφ.bind, hup, hh]
  rfl
end Moulin.Engine.Hiding
