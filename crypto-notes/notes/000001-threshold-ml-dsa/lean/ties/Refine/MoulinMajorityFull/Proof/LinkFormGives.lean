import Refine.MoulinMajorityFull.Proof.LinkSend
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
variable {α β γ : Type} (X : Tables)

theorem gives_pure (a : α) : Yields X (pure a : Prg α) a := fun l => endsP_pure (X := X) a l
theorem gives_bind {p : Prg α} {f : α → Prg β} {a : α} {b : β} (hp : Yields X p a) (hf : Yields X (f a) b) :
    Yields X (p >>= f) b := fun l => endsP_bind_ok (hp l) (hf l)
theorem gives_map {p : Prg α} {a : α} (hp : Yields X p a) (g : α → β) : Yields X (g <$> p) (g a) :=
  fun l => endsP_map (hp l) g
theorem gives_fn (f : MoulinMajority.Fun) : Yields X (query (.fn f)) (X.call f) := fun l => endsP_query (ends_fn (X := X) f l)
theorem gives_mapM {f : γ → Prg β} {g : γ → β} (xs : List γ) (h : ∀ x ∈ xs, Yields X (f x) (g x)) :
    Yields X (xs.mapM f) (xs.map g) := fun l => endsP_mapM_quiet (X := X) f g xs l fun x hx l => h x hx l
theorem Yields.unique {p : Prg α} {a b : α} (l : Line) (ha : Yields X p a) (hb : Yields X p b) : a = b := by
  have e := (ha l).1.symm.trans (hb l).1
  simp only [Prod.mk.injEq, Exit.ok.injEq, Except.ok.injEq] at e
  exact e.1
end Refine.MoulinMajorityFull
