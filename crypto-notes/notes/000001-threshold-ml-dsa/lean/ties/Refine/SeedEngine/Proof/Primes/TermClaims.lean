import Refine.SeedEngine.Proof.Rings.TermClaims
import Refine.SeedEngine.Statement.Prime
/-! # Terms modulo P

The paragraph on places modulo P in section 1 of specs/serac.md. The claim reads residues from the words of the store. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit

/-- Vector w holds count residues. -/
def HasP (l : List store.Data) (w count : ℕ) : Prop := HasWords l w count ∧ RedP (words l w)
/-- Lane i of vector w, or zero past its end. -/
def wordAt (R : Type) [CommRing R] (l : List store.Data) (w i : ℕ) : R := ((nats (words l w))[i]! : ℕ)

/-- **Terms.** A place modulo P sends (form - mask) times the weight, and a place of the check ring the coefficients of (x - mask)
times the weight for the points x that were handed in. A mask that is not there counts as zero. -/
def TermsP : Prop := Words64 → ∀ (s : store.Store) (t : Step) (handed mask : store.Data) (w : U64), t.count.val < cap → w.val < wideP →
  (∀ f ∈ t.form, (∀ a ∈ formWires f, HasP s.points.val a t.count.val) →
    (∀ a ∈ f.star, t.count.val ≤ 256 ∧ ∃ p ≤ 32, HasP s.points.val a.1.val (256 * p) ∧ HasP s.points.val a.2.val (256 * p)) →
    (mask = .None ∨ HasP [mask] 0 t.count.val) → terms.primes s t handed mask w ⦃ r => RedP r.val ∧ r.val.map resP =
      (List.range t.count.val).map fun i => (formAt (wordAt Fp s.points.val) (polys 1 s.points.val) f i - wordAt Fp [mask] 0 i) * resP w ⦄) ∧
  (t.form = none → ∀ x y : alloc.vec.Vec prime.Six, handed = .Six x → x.val.length < cap → RedSix x.val → RedSix y.val →
    (mask = .None ∧ y.val = [] ∨ mask = .Six y ∧ y.val.length = x.val.length) → terms.primes s t handed mask w ⦃ r => nats r.val =
      (List.range x.val.length).flatMap fun i => sixCoeffs (((elsSix x.val).getD i 0 - (elsSix y.val).getD i 0) * inSix (resP w)) ⦄)

end Refine.SeedEngine.Batch.Words
