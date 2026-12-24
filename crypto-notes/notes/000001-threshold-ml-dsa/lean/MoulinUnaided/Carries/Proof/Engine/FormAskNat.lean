import Moulin.Proof.Engine.FormAskNat
import MoulinUnaided.Carries.Proof.Engine.FormDef
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β ι : Type} (D : Scene G) (j : Party G)

attribute [local irreducible] Scene.exchange Scene.productsC Scene.middle toss covers Hidden.times closing Scene.first
theorem whole_mapC {M : Type → Type} [Monad M] [LawfulMonad M] {φ : ∀ {β : Type}, M β → Steps G β} (hφ : Morph M φ)
    (o : Ops G M) (o' : Ops G (Steps G)) (hup : ∀ {β : Type} (p : Steps G β), φ (o.up p) = o'.up p)
    (hn : ∀ i l k d' f, φ (o.n i l k d' f) = o'.n i l k d' f) (hb : ∀ i l k d' f, φ (o.b i l k d' f) = o'.b i l k d' f)
    (hc : ∀ i l k d' f, φ (o.c i l k d' f) = o'.c i l k d' f) (n : Fin 176 → O) (b : Fin 4 → O) (c : Fin 44 → O) :
    φ (o.wholeC D j n b c) = o'.wholeC D j n b c := by
  unfold Ops.wholeC Ops.runC
  simp only [hφ.bind, hup]
  refine bind_congr fun loose => bind_congr fun k => bind_congr fun cuL => bind_congr fun cu => bind_congr fun _ => ?_
  refine bind_congr fun u => bind_congr fun r => ?_
  cases r.1.rest with
  | none => exact hup _
  | some keys =>
    simp only [hφ.bind, hup, hb, hn, hc, ints_map hφ hn, ints_map hφ hb, ints_map hφ hc]
theorem coverRun_mapC {M : Type → Type} [Monad M] [LawfulMonad M] {φ : ∀ {β : Type}, M β → Steps G β} (hφ : Morph M φ)
    (up : ∀ {β : Type}, Steps G β → M β) (hup : ∀ {β : Type} (p : Steps G β), φ (up p) = p) (h : Hint M (Fin 86))
    (h' : Hint (Steps G) (Fin 86)) (hh : ∀ i l k d' f, φ (h i l k d' f) = h' i l k d' f) (X : Fin 86 → O) :
    φ (coverRunC up h D j X) = coverRunC id h' D j X := by
  unfold coverRunC
  simp only [hφ.bind, hup, hh]
  rfl
end Moulin.Engine.Hiding
