import Refine.SeedEngine.Statement.Terms
/-! # Forms, lane by lane -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit

/-- Lane i of a form on the points x, where a star has p polynomials on the right. -/
def formAt {R : Type} [CommRing R] (x : ℕ → ℕ → R) (p : Wire × Wire → ℕ) (f : Form) (i : ℕ) : R :=
  f.star.elim 0 (fun a => starAt (p a) (x a.1.val) (x a.2.val) (i / 256) (i % 256)) +
    (f.products.val.map fun a => x a.1.val i * x a.2.val i).sum + f.linear.elim 0 fun a => x a.val i
/-- Lane i of the form of a place, less its mask. -/
def maskedAt {R : Type} [CommRing R] (x : ℕ → ℕ → R) (p : Wire × Wire → ℕ) (s : Step) (i : ℕ) : R :=
  s.form.elim 0 (formAt x p · i) - s.mask.elim 0 fun a => x a.val i

end Refine.SeedEngine.Batch.Words
